import QuiverMutation.SimpleDesc.EvictCostSel

/-!
# LEVICT costs: a call with the event and admission budgets

`evLoopC` runs LEVICT3's budgeted selection loop `evLoopL` with the call data (`selC` per step); `callC` initializes
the data (`β = p(0)`, empty arrays, `h(Y) = H`: `3n + 2` steps).
* `evLoopC_val`, `callC_val`: the values are `evLoopL c F k Ne Na s` and `evLoopL c F F.adm Ne Na St.init`.
* `callC_cost`: a call with `e` counted events and `a` counted admissions costs at most
  `(2n + 5)(n + a + 1) + 8200(n + 1)(e + a + 1) + (a + 1)K + Xend + 3n + 2`. Block snapshots are amortized with the
  potential `Pot k = (k % n + n − 1) % n` (`pot_step`: `n·[k ≡ 0] + Pot(k+1) ≤ 1 + Pot k`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- **The budgeted selection loop, costed.** -/
def evLoopC (c : Ctx n) (F : EvFuel) : ℕ → ℕ → ℕ → St n → Dat n → ℤ → Costed (Ctx.CO n × (ℕ × ℕ))
  | 0, _, _, _, _, _ => pure (.oof, (0, 0))
  | k + 1, Ne, Na, s, D, hY => do
    let r ← selC c F Ne Na s D hY
    match r.1 with
    | none => pure (.rej, (0, 0))
    | some (.next s') => do
      let q ← evLoopC c F k (Ne - r.2.1.1) (Na - r.2.1.2) s' r.2.2.1 r.2.2.2
      pure (q.1, r.2.1 + q.2)
    | some (.stop W ε) => pure (.ok W ε, r.2.1)
    | some .rej => pure (.rej, r.2.1)
    | some .oof => pure (.oof, r.2.1)

/-- The initial call data. -/
def Dat.init (c : Ctx n) : Dat n := ⟨fun j => c.p 0 j, 0, fun _ => 0, fun j _ => j, fun _ _ => 0⟩

/-- **A call, costed**: the initial data (`3n + 2`), then the loop. -/
def callC (c : Ctx n) (F : EvFuel) (Ne Na : ℕ) : Costed (Ctx.CO n × (ℕ × ℕ)) := do
  tick (3 * n + 2)
  evLoopC c F F.adm Ne Na St.init (Dat.init c) (c.ht 0)

lemma di_init (c : Ctx n) : DI c (St.init : St n).W (St.init : St n).A (Dat.init c) :=
  ⟨fun j => ⟨fun k hk => by simp [Dat.init] at hk, fun i hi => by simp [St.init] at hi⟩,
    fun j => by simp [Dat.init, St.init], fun l _ => by simp [Dat.init]⟩

lemma sel_eq_admit (c : Ctx n) (F : EvFuel) (s : St n) (hex : ¬ ∀ j, c.inS j → c.p s.W j ≤ 0) :
    sel c F s = admitStep c F s (snapOf c s) (srvOf s) (entOf c s) := by
  unfold sel; rw [if_neg hex]; rfl

lemma sel_next_k (c : Ctx n) (F : EvFuel) (s s' : St n) (h : sel c F s = .next s') : s'.k = s.k + 1 := by
  by_cases hex : ∀ j, c.inS j → c.p s.W j ≤ 0
  · unfold sel at h; rw [if_pos hex] at h; cases h
  · rw [sel_eq_admit c F s hex] at h
    unfold admitStep at h
    rcases hp : prune c F (entOf c s) F.prune s.A with ⟨A, b, evs⟩ | _ <;> rw [hp] at h
    · simp only at h
      split at h
      · simp only [SR.next.injEq] at h; subst h; rfl
      all_goals cases h
    · cases h

section Val

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **The budgeted selection loop, value.** -/
theorem evLoopC_val {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) : ∀ (k Ne Na : ℕ) (s : St n) (D : Dat n) (hY : ℤ),
    CI U Mt c s → DI c s.W s.A D → D.R = s.R → hY = c.ht s.W →
    (evLoopC c F k Ne Na s D hY).val = evLoopL c F k Ne Na s
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, Ne, Na, s, D, hY, hI, hD, hR, hhY => by
    obtain ⟨v1, v2, v3⟩ := selC_val hU hFr hcp hF hrep Ne Na hI hD hR hhY
    simp only [evLoopC, val_bind, evLoopL]
    rcases hr : (selC c F Ne Na s D hY).val with ⟨o, cnt, D', hY'⟩
    rw [hr] at v1 v2 v3
    simp only at v1 v2 v3 ⊢
    rcases o with _ | r
    · rw [if_pos (v1.1 rfl)]; rfl
    · have hlim : ¬ (Ne < evN c F s ∨ Na < admN c F s) := fun h => by have := v1.2 h; cases this
      rw [if_neg hlim]
      obtain ⟨hr1, hcnt⟩ := v2 r rfl
      subst hr1 hcnt
      rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only [val_pure]
      · obtain ⟨d1, d2, d3⟩ := v3 s' (by rw [hs])
        have hI' := sel_spec hU hFr hcp F hI
        rw [hs] at hI'
        simp only [val_bind, val_pure]
        rw [evLoopC_val hF hrep k _ _ s' D' hY' hI'.1 d1 d2 d3]
        rfl

/-- **A call, value.** -/
theorem callC_val {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) (Ne Na : ℕ) :
    (callC c F Ne Na).val = evLoopL c F F.adm Ne Na St.init := by
  simp only [callC, val_bind, val_tick]
  exact evLoopC_val hU hFr hcp hF hrep F.adm Ne Na St.init (Dat.init c) (c.ht 0) (ci_init hU hFr hcp hcall)
    (di_init c) rfl rfl

end Val

/-! ### Costs -/

/-- Potential for the block snapshots. -/
def Pot (n k : ℕ) : ℕ := (k % n + n - 1) % n

lemma pot_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : Pot n k < n := Nat.mod_lt _ (by omega)

lemma pot_step {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (if k % n = 0 then n else 0) + Pot n (k + 1) ≤ 1 + Pot n k := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have : n = 1 := by omega
    subst this; simp only [Pot, Nat.mod_one, Nat.zero_mod, add_zero]; split_ifs <;> omega
  · have hk := Nat.mod_lt k (by omega : 0 < n)
    unfold Pot
    rcases Nat.lt_or_ge (k % n + 1) n with h | h
    · have hk1 : (k + 1) % n = k % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]; exact Nat.mod_eq_of_lt h
      rw [hk1]
      by_cases h0 : k % n = 0
      · rw [if_pos h0, h0, show 0 + 1 + n - 1 = n by omega, Nat.mod_self, show 0 + n - 1 = n - 1 by omega,
          Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        omega
      · rw [if_neg h0, show k % n + 1 + n - 1 = k % n + n by omega, Nat.add_mod_right, Nat.mod_mod,
          show k % n + n - 1 = (k % n - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k % n - 1 < n)]
        omega
    · have hkn : k % n = n - 1 := by omega
      have hk1 : (k + 1) % n = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hkn, show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [hk1, if_neg (by omega), hkn, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + n - 1 = (n - 2) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - 2 < n)]
      omega

/-- The per-call cost bound. -/
def callBound (n : ℕ) (F : EvFuel) (K pot e a : ℕ) : ℕ :=
  (2 * n + 5) * (pot + a + 1) + 8200 * (n + 1) * (e + a + 1) + (a + 1) * K + Xend n F

lemma callBound_step (n : ℕ) (F : EvFuel) {K p p' e a e' a' Bk cs qc : ℕ}
    (hblk : Bk + (2 * n + 5) * p' ≤ (2 * n + 5) * (1 + p)) (ha : a = 1)
    (hcs : cs ≤ Bk + 8200 * (n + 1) * (e + 1) + K) (hq : qc ≤ callBound n F K p' e' a') :
    cs + qc ≤ callBound n F K p (e + e') (a + a') := by
  subst ha; unfold callBound at *; nlinarith

lemma callBound_last (n : ℕ) (F : EvFuel) {K p e a Bk cs : ℕ}
    (hblk : Bk ≤ (2 * n + 5) * (1 + p)) (hcs : cs ≤ Bk + 8200 * (n + 1) * (e + 1) + K + Xend n F) :
    cs ≤ callBound n F K p e a := by
  unfold callBound; nlinarith

lemma selC_none_cnt (c : Ctx n) (F : EvFuel) (Ne Na : ℕ) (s : St n) (D : Dat n) (hY : ℤ)
    (h : (selC c F Ne Na s D hY).val.1 = none) : (selC c F Ne Na s D hY).val.2.1 = (0, 0) := by
  revert h
  simp only [selC, val_bind]
  rcases (entC c s D).val.1 with _ | x
  · simp
  · simp only [val_bind]
    rcases (pruneC c x F.prune s.A D).val with ⟨⟨A, b, evs⟩ | _, g, D'⟩
    · simp only [val_bind, val_tick]
      split_ifs <;> simp
    · simp

lemma sel_next_adm (c : Ctx n) (F : EvFuel) (s s' : St n) (h : sel c F s = .next s') : admN c F s = 1 := by
  by_cases hex : ∀ j, c.inS j → c.p s.W j ≤ 0
  · unfold sel at h; rw [if_pos hex] at h; cases h
  · rw [sel_eq_admit c F s hex] at h
    unfold admN
    rw [if_neg hex]
    unfold admitStep at h
    rcases hp : prune c F (entOf c s) F.prune s.A with ⟨A, b, evs⟩ | _
    · rfl
    · rw [hp] at h; cases h

section Cost

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **The budgeted selection loop, cost.** -/
theorem evLoopC_cost (hn : 1 ≤ n) (hid : IdAll c) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) :
    ∀ (k Ne Na : ℕ) (s : St n) (D : Dat n) (hY : ℤ),
    CI U Mt c s → DI c s.W s.A D → D.R = s.R → hY = c.ht s.W →
    (evLoopC c F k Ne Na s D hY).cost ≤ callBound n F (EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1))
      (Pot n s.k) (evLoopC c F k Ne Na s D hY).val.2.1 (evLoopC c F k Ne Na s D hY).val.2.2
  | 0, _, _, _, _, _, _, _, _, _ => by simp [evLoopC]
  | k + 1, Ne, Na, s, D, hY, hI, hD, hR, hhY => by
    obtain ⟨v1, v2, v3⟩ := selC_val hU hFr hcp hF hrep Ne Na hI hD hR hhY
    have hc := selC_cost hU hFr hcp hid hF Ne Na hI hD hR hhY
    have hnone := selC_none_cnt c F Ne Na s D hY
    have hpot := pot_step hn s.k
    have hblk : (if s.k % n = 0 then n * (2 * n + 5) else 0) + (2 * n + 5) * Pot n (s.k + 1) ≤
        (2 * n + 5) * (1 + Pot n s.k) := by
      have := Nat.mul_le_mul_left (2 * n + 5) hpot
      rw [mul_add] at this
      split_ifs with h
      · rw [if_pos h] at this; nlinarith
      · rw [if_neg h] at this; nlinarith
    have hblk0 : (if s.k % n = 0 then n * (2 * n + 5) else 0) ≤ (2 * n + 5) * (1 + Pot n s.k) := by
      have := Nat.zero_le ((2 * n + 5) * Pot n (s.k + 1)); omega
    generalize hK : EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1) = K at hc ⊢
    generalize hBk : (if s.k % n = 0 then n * (2 * n + 5) else 0) = Bk at hc hblk hblk0
    simp only [evLoopC, cost_bind, val_bind]
    rcases hr : (selC c F Ne Na s D hY) with ⟨⟨o, cnt, D', hY'⟩, cs⟩
    rw [hr] at v1 v2 v3 hc hnone
    simp only at v1 v2 v3 hc hnone ⊢
    rcases o with _ | r
    · have h0 := hnone rfl
      subst h0
      simp only [selNext, tailCost, Bool.false_eq_true, if_false] at hc
      simp only [cost_pure, val_pure, add_zero]
      exact callBound_last n F hblk0 hc
    · obtain ⟨hr1, hcnt⟩ := v2 r rfl
      rcases r with s' | ⟨W, ε⟩ | _ | _
      · simp only [selNext, tailCost, if_true, add_zero] at hc
        obtain ⟨d1, d2, d3⟩ := v3 s' rfl
        have hI' := sel_spec hU hFr hcp F hI
        rw [← hr1] at hI'
        have hk' := sel_next_k c F s s' hr1.symm
        have ha := sel_next_adm c F s s' hr1.symm
        have ih := evLoopC_cost hn hid hF hrep k (Ne - cnt.1) (Na - cnt.2) s' D' hY' hI'.1 d1 d2 d3
        rw [hK, hk'] at ih
        simp only [cost_bind, cost_pure, val_bind, val_pure, add_zero, Prod.fst_add, Prod.snd_add]
        have hcnt2 : cnt.2 = 1 := by rw [hcnt]; exact ha
        exact callBound_step n F hblk hcnt2 hc ih
      all_goals
        simp only [selNext, tailCost, Bool.false_eq_true, if_false] at hc
        simp only [cost_pure, val_pure, add_zero]
        exact callBound_last n F hblk0 hc

/-- **A call, cost.** -/
theorem callC_cost (hn : 1 ≤ n) (hid : IdAll c) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least)
    (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) (Ne Na : ℕ) :
    (callC c F Ne Na).cost ≤ callBound n F (EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1)) n
      (callC c F Ne Na).val.2.1 (callC c F Ne Na).val.2.2 + (3 * n + 2) := by
  have h := evLoopC_cost hU hFr hcp hn hid hF hrep F.adm Ne Na St.init (Dat.init c) (c.ht 0)
    (ci_init hU hFr hcp hcall) (di_init c) rfl rfl
  have hp : Pot n (St.init : St n).k ≤ n := (pot_lt hn _).le
  simp only [callC, cost_bind, cost_tick, val_bind, val_tick]
  unfold callBound at h ⊢
  have : (2 * n + 5) * (Pot n (St.init : St n).k + (evLoopC c F F.adm Ne Na St.init (Dat.init c) (c.ht 0)).val.2.2 + 1)
      ≤ (2 * n + 5) * (n + (evLoopC c F F.adm Ne Na St.init (Dat.init c) (c.ht 0)).val.2.2 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end Cost

end QuiverMutation.SimpleDesc.Evict
