import QuiverMutation.SimpleDesc.EvictCostWSel
import QuiverMutation.SimpleDesc.EvictCostCall

/-!
# LEVB3 costs: a call with the three budgets

`evLoopCW O` runs LEVICT4b's three-budget selection loop `evLoopL3` with the call data (`selCW` per step); `callCW`
initializes the data (`β = p(0)`, empty arrays, `h(Y) = H`: `3n + 2` steps).
* `evLoopCW_val`, `callCW_val`: the values are `evLoopL3 c F k Ne Na Ni s` and `evLoopL3 c F F.adm Ne Na Ni St.init`
  (for `F.rep = Rep.work`).
* `callCW_cost`: a call with `e` counted events, `a` counted admissions and `i` counted incidences costs at most
  `callBoundW = (2n + 5)(n + a + 1) + 8300(n + 1)(e + a + 1) + 3(a + 1)K(n + 1) + K(⌊log₂ n⌋ + 1)·i + XendW + 3n + 2`
  (block snapshots amortized by LEVICT4d's potential `Pot`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- **The three-budget selection loop, costed** (oracle `O`). -/
def evLoopCW (O : Orc) (c : Ctx n) (F : EvFuel) :
    ℕ → ℕ → ℕ → ℕ → St n → Dat n → ℤ → Costed (Ctx.CO n × (ℕ × ℕ × ℕ))
  | 0, _, _, _, _, _, _ => pure (.oof, (0, 0, 0))
  | k + 1, Ne, Na, Ni, s, D, hY => do
    let r ← selCW O c F Ne Na Ni s D hY
    match r.1 with
    | none => pure (.rej, (0, 0, 0))
    | some (.next s') => do
      let q ← evLoopCW O c F k (Ne - r.2.1.1) (Na - r.2.1.2.1) (Ni - r.2.1.2.2) s' r.2.2.1 r.2.2.2
      pure (q.1, r.2.1 + q.2)
    | some (.stop W ε) => pure (.ok W ε, r.2.1)
    | some .rej => pure (.rej, r.2.1)
    | some .oof => pure (.oof, r.2.1)

/-- **A call, costed**: the initial data (`3n + 2`), then the loop. -/
def callCW (O : Orc) (c : Ctx n) (F : EvFuel) (Ne Na Ni : ℕ) : Costed (Ctx.CO n × (ℕ × ℕ × ℕ)) := do
  tick (3 * n + 2)
  evLoopCW O c F F.adm Ne Na Ni St.init (Dat.init c) (c.ht 0)

section Val

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **The three-budget selection loop, value.** -/
theorem evLoopCW_val (O : Orc) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work) :
    ∀ (k Ne Na Ni : ℕ) (s : St n) (D : Dat n) (hY : ℤ),
    CI U Mt c s → DI c s.W s.A D → D.R = s.R → hY = c.ht s.W →
    (evLoopCW O c F k Ne Na Ni s D hY).val = evLoopL3 c F k Ne Na Ni s
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, Ne, Na, Ni, s, D, hY, hI, hD, hR, hhY => by
    obtain ⟨v1, v2, v3⟩ := selCW_val hU hFr hcp O hF hrep Ne Na Ni hI hD hR hhY
    simp only [evLoopCW, val_bind, evLoopL3]
    rcases hr : (selCW O c F Ne Na Ni s D hY).val with ⟨o, cnt, D', hY'⟩
    rw [hr] at v1 v2 v3
    simp only at v1 v2 v3 ⊢
    rcases o with _ | r
    · rw [if_neg (v1.1 rfl)]; rfl
    · have hlim : Fits3 (selCnt3 c F s) Ne Na Ni := by
        by_contra h; have := v1.2 h; cases this
      rw [if_pos hlim]
      obtain ⟨hr1, hcnt⟩ := v2 r rfl
      subst hr1 hcnt
      rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> simp only [val_pure]
      · obtain ⟨d1, d2, d3⟩ := v3 s' (by rw [hs])
        have hI' := sel_spec hU hFr hcp F hI
        rw [hs] at hI'
        simp only [val_bind, val_pure]
        rw [evLoopCW_val O hF hrep k _ _ _ s' D' hY' hI'.1 d1 d2 d3]
        rfl

/-- **A call, value.** -/
theorem callCW_val (O : Orc) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work)
    (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) (Ne Na Ni : ℕ) :
    (callCW O c F Ne Na Ni).val = evLoopL3 c F F.adm Ne Na Ni St.init := by
  simp only [callCW, val_bind, val_tick]
  exact evLoopCW_val hU hFr hcp O hF hrep F.adm Ne Na Ni St.init (Dat.init c) (c.ht 0)
    (ci_init hU hFr hcp hcall) (di_init c) rfl rfl

end Val

/-! ### Costs -/

/-- The per-call cost bound. -/
def callBoundW (O : Orc) (n : ℕ) (F : EvFuel) (pot e a i : ℕ) : ℕ :=
  (2 * n + 5) * (pot + a + 1) + 8300 * (n + 1) * (e + a + 1) + (a + 1) * (3 * (O.K * (n + 1))) +
    O.K * (Nat.log 2 n + 1) * i + XendW O n F

lemma callBoundW_step (O : Orc) (n : ℕ) (F : EvFuel) {p p' e a i e' a' i' Bk cs qc : ℕ}
    (hblk : Bk + (2 * n + 5) * p' ≤ (2 * n + 5) * (1 + p)) (ha : a = 1)
    (hcs : cs ≤ Bk + 8300 * (n + 1) * (e + 1) + 3 * (O.K * (n + 1)) + O.K * (Nat.log 2 n + 1) * i)
    (hq : qc ≤ callBoundW O n F p' e' a' i') :
    cs + qc ≤ callBoundW O n F p (e + e') (a + a') (i + i') := by
  subst ha
  unfold callBoundW at *
  have e1 : (2 * n + 5) * (p + (1 + a') + 1) + 8300 * (n + 1) * (e + e' + (1 + a') + 1) +
      (1 + a' + 1) * (3 * (O.K * (n + 1))) + O.K * (Nat.log 2 n + 1) * (i + i') + XendW O n F =
      (2 * n + 5) * (1 + p) + (2 * n + 5) * (a' + 1) + 8300 * (n + 1) * (e + 1) +
      8300 * (n + 1) * (e' + a' + 1) + 3 * (O.K * (n + 1)) + (a' + 1) * (3 * (O.K * (n + 1))) +
      O.K * (Nat.log 2 n + 1) * i + O.K * (Nat.log 2 n + 1) * i' + XendW O n F := by ring
  have e2 : (2 * n + 5) * (p' + a' + 1) = (2 * n + 5) * p' + (2 * n + 5) * (a' + 1) := by ring
  rw [e1]; rw [e2] at hq; omega

lemma aux5 {X1 Y1 X2 Y2 X3 Y3 Bk cs L X : ℕ} (h1 : X1 ≤ Y1) (h2 : X2 ≤ Y2) (h3 : X3 ≤ Y3) (hb : Bk ≤ X1)
    (hc : cs ≤ Bk + X2 + X3 + L + X) : cs ≤ Y1 + Y2 + Y3 + L + X := by omega

lemma callBoundW_last (O : Orc) (n : ℕ) (F : EvFuel) {p e a i Bk cs : ℕ}
    (hblk : Bk ≤ (2 * n + 5) * (1 + p))
    (hcs : cs ≤ Bk + 8300 * (n + 1) * (e + 1) + 3 * (O.K * (n + 1)) + O.K * (Nat.log 2 n + 1) * i + XendW O n F) :
    cs ≤ callBoundW O n F p e a i := by
  unfold callBoundW
  have h1 : (2 * n + 5) * (1 + p) ≤ (2 * n + 5) * (p + a + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 8300 * (n + 1) * (e + 1) ≤ 8300 * (n + 1) * (e + a + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 3 * (O.K * (n + 1)) ≤ (a + 1) * (3 * (O.K * (n + 1))) := Nat.le_mul_of_pos_left _ (by omega)
  exact aux5 h1 h2 h3 hblk hcs

lemma selCW_none_cnt (O : Orc) (c : Ctx n) (F : EvFuel) (Ne Na Ni : ℕ) (s : St n) (D : Dat n) (hY : ℤ)
    (h : (selCW O c F Ne Na Ni s D hY).val.1 = none) : (selCW O c F Ne Na Ni s D hY).val.2.1 = (0, 0, 0) := by
  revert h
  simp only [selCW, val_bind]
  rcases (entC c s D).val.1 with _ | x
  · simp
  · simp only [val_bind]
    rcases (pruneC c x F.prune s.A D).val with ⟨⟨A, b, evs⟩ | _, g, D'⟩
    · simp only [val_bind, val_tick]
      split_ifs
      · simp
      · simp only [val_bind, val_tick]
        split_ifs <;> simp
    · simp

section Cost

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **The three-budget selection loop, cost.** -/
theorem evLoopCW_cost (O : Orc) (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work) :
    ∀ (k Ne Na Ni : ℕ) (s : St n) (D : Dat n) (hY : ℤ),
    CI U Mt c s → DI c s.W s.A D → D.R = s.R → hY = c.ht s.W →
    (evLoopCW O c F k Ne Na Ni s D hY).cost ≤ callBoundW O n F (Pot n s.k) (evLoopCW O c F k Ne Na Ni s D hY).val.2.1
      (evLoopCW O c F k Ne Na Ni s D hY).val.2.2.1 (evLoopCW O c F k Ne Na Ni s D hY).val.2.2.2
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [evLoopCW]
  | k + 1, Ne, Na, Ni, s, D, hY, hI, hD, hR, hhY => by
    obtain ⟨v1, v2, v3⟩ := selCW_val hU hFr hcp O hF hrep Ne Na Ni hI hD hR hhY
    have hc := selCW_cost hU hFr hcp O hF hrep Ne Na Ni hI hD hR hhY
    have hnone := selCW_none_cnt O c F Ne Na Ni s D hY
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
    generalize hBk : (if s.k % n = 0 then n * (2 * n + 5) else 0) = Bk at hc hblk hblk0
    simp only [evLoopCW, cost_bind, val_bind]
    rcases hr : (selCW O c F Ne Na Ni s D hY) with ⟨⟨o, cnt, D', hY'⟩, cs⟩
    rw [hr] at v1 v2 v3 hc hnone
    simp only at v1 v2 v3 hc hnone ⊢
    rcases o with _ | r
    · have h0 := hnone rfl
      subst h0
      simp only [selNext, tailCost, Bool.false_eq_true, if_false, mul_zero, add_zero] at hc
      simp only [cost_pure, val_pure, add_zero]
      exact callBoundW_last O n F hblk0 (by simpa using hc)
    · obtain ⟨hr1, hcnt⟩ := v2 r rfl
      rcases r with s' | ⟨W, ε⟩ | _ | _
      · simp only [selNext, tailCost, if_true, add_zero] at hc
        obtain ⟨d1, d2, d3⟩ := v3 s' rfl
        have hI' := sel_spec hU hFr hcp F hI
        rw [← hr1] at hI'
        have hk' := sel_next_k c F s s' hr1.symm
        have ha := sel_next_adm c F s s' hr1.symm
        have ih := evLoopCW_cost O hn hF hrep k (Ne - cnt.1) (Na - cnt.2.1) (Ni - cnt.2.2) s' D' hY' hI'.1 d1 d2 d3
        rw [hk'] at ih
        simp only [cost_bind, cost_pure, val_bind, val_pure, add_zero, Prod.fst_add, Prod.snd_add]
        have hcnt2 : cnt.2.1 = 1 := by rw [hcnt]; exact ha
        exact callBoundW_step O n F hblk hcnt2 hc ih
      all_goals
        simp only [selNext, tailCost, Bool.false_eq_true, if_false] at hc
        simp only [cost_pure, val_pure, add_zero]
        exact callBoundW_last O n F hblk0 hc

/-- **A call, cost.** -/
theorem callCW_cost (O : Orc) (hn : 1 ≤ n) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work)
    (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) (Ne Na Ni : ℕ) :
    (callCW O c F Ne Na Ni).cost ≤ callBoundW O n F n (callCW O c F Ne Na Ni).val.2.1
      (callCW O c F Ne Na Ni).val.2.2.1 (callCW O c F Ne Na Ni).val.2.2.2 + (3 * n + 2) := by
  have h := evLoopCW_cost hU hFr hcp O hn hF hrep F.adm Ne Na Ni St.init (Dat.init c) (c.ht 0)
    (ci_init hU hFr hcp hcall) (di_init c) rfl rfl
  have hp : Pot n (St.init : St n).k ≤ n := (pot_lt hn _).le
  simp only [callCW, cost_bind, cost_tick, val_bind, val_tick]
  unfold callBoundW at h ⊢
  have : (2 * n + 5) * (Pot n (St.init : St n).k +
      (evLoopCW O c F F.adm Ne Na Ni St.init (Dat.init c) (c.ht 0)).val.2.2.1 + 1)
      ≤ (2 * n + 5) * (n + (evLoopCW O c F F.adm Ne Na Ni St.init (Dat.init c) (c.ht 0)).val.2.2.1 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end Cost

end QuiverMutation.SimpleDesc.Evict
