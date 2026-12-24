import QuiverMutation.SimpleDesc.EvictIncDefs
import QuiverMutation.SimpleDesc.EvictRun

/-!
# LEVICT §7: the large continuing folds of a run as items

* `IsFold c F s A b W'`: the selection step from `s` makes a large continuing fold (pruning ends with residents
  `A`, growth vector `b`; component `fC c s A` of the entrant; pairings `fW1 c s` after the entrant's firing; the
  fold ends at `W'`). `incN_pos`: a positive incidence is such a fold, with `incN = |C|`; `IsFold.sel`: the step
  is then a completed admission ending at `W'`.
* `FIs F s B`: the **fold items** `(τ, α)` (alive call at `τ < B`, selection time `α < F.adm`, positive incidence);
  `loopEvCnt3_le_FIs`: the incidence sum of the run is `Σ_{R ∈ FIs} incN(R)` (bounded by it), `B = Phi + 1`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-! ### One fold -/

/-- The pairings after the entrant's firing. -/
def fW1 (c : Ctx n) (s : St n) : Vec n := c.fire s.W (entOf c s)

/-- The component of the entrant after pruning to `A`. -/
def fC (c : Ctx n) (s : St n) (A : Finset (Fin n)) : Finset (Fin n) :=
  Phase.comp c.G (insert (entOf c s) A) (entOf c s)

/-- **The selection step from `s` makes a large continuing fold.** -/
structure IsFold (c : Ctx n) (F : EvFuel) (s : St n) (A : Finset (Fin n)) (b W' : Vec n) : Prop where
  ex : ¬ ∀ j, c.inS j → c.p s.W j ≤ 0
  pr : ∃ evs, prune c F (entOf c s) F.prune s.A = .ok A b evs
  ck : hcheck c.H (c.ht (fW1 c s)) = .cont
  aff : ∀ l ∈ fC c s A, gb c.G b l = 0
  pos : ¬ ∀ l ∈ fC c s A, c.p (fW1 c s) l ≤ 0
  lev : 0 < c.lev (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s)
  large : IsLarge c (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s)
  corr : c.corrLoop (fC c s A) F.corr (fW1 c s + c.foldT (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s)) = some W'
  ck' : hcheck c.H (c.ht W') = .cont

lemma isContB_iff (h : HC) : isContB h = true ↔ h = .cont := by
  cases h <;> simp [isContB]

/-- A positive incidence is a large continuing fold. -/
theorem incN_pos {c : Ctx n} {F : EvFuel} {s : St n} (h : 0 < incN c F s) :
    ∃ A b W', IsFold c F s A b W' ∧ incN c F s = (fC c s A).card := by
  unfold incN at h ⊢
  by_cases hex : ∀ j, c.inS j → c.p s.W j ≤ 0
  · rw [if_pos hex] at h; omega
  rw [if_neg hex] at h ⊢
  rcases hp : prune c F (entOf c s) F.prune s.A with ⟨A, b, evs⟩ | _ <;> rw [hp] at h
  · simp only at h ⊢
    by_cases hck : isContB (hcheck c.H (c.ht (c.fire s.W (entOf c s)))) = true
    · rw [if_pos hck] at h ⊢
      unfold foldInc at h ⊢
      by_cases hcond : (∀ l ∈ Phase.comp c.G (insert (entOf c s) A) (entOf c s), gb c.G b l = 0) ∧
          ¬ (∀ l ∈ Phase.comp c.G (insert (entOf c s) A) (entOf c s), c.p (c.fire s.W (entOf c s)) l ≤ 0) ∧
          0 < c.lev (Phase.comp c.G (insert (entOf c s) A) (entOf c s))
            (Ctx.marks (Phase.comp c.G (insert (entOf c s) A) (entOf c s)) b) (c.fire s.W (entOf c s)) ∧
          IsLarge c (Phase.comp c.G (insert (entOf c s) A) (entOf c s))
            (Ctx.marks (Phase.comp c.G (insert (entOf c s) A) (entOf c s)) b) (c.fire s.W (entOf c s))
      · rw [if_pos hcond] at h ⊢
        rcases hcr : c.corrLoop (Phase.comp c.G (insert (entOf c s) A) (entOf c s)) F.corr
          (c.fire s.W (entOf c s) + c.foldT (Phase.comp c.G (insert (entOf c s) A) (entOf c s))
            (Ctx.marks (Phase.comp c.G (insert (entOf c s) A) (entOf c s)) b) (c.fire s.W (entOf c s))) with
          _ | W' <;> rw [hcr] at h
        · simp at h
        · simp only at h ⊢
          by_cases hck' : isContB (hcheck c.H (c.ht W')) = true
          · rw [if_pos hck']
            exact ⟨A, b, W', ⟨hex, ⟨evs, hp⟩, (isContB_iff _).1 hck, hcond.1, hcond.2.1, hcond.2.2.1,
              hcond.2.2.2, hcr, (isContB_iff _).1 hck'⟩, rfl⟩
          · rw [if_neg hck'] at h; omega
      · rw [if_neg hcond] at h; omega
    · rw [if_neg hck] at h; omega
  · simp at h

/-- The fold step is a completed admission ending at `W'`. -/
theorem IsFold.sel {c : Ctx n} {F : EvFuel} {s : St n} {A : Finset (Fin n)} {b W' : Vec n}
    (h : IsFold c F s A b W') :
    sel c F s = .next ⟨W', insert (entOf c s) A, newR (insert (entOf c s) A) (entOf c s) s.R s.W W', s.k + 1,
      snapOf c s, insert (entOf c s) (srvOf s)⟩ := by
  obtain ⟨evs, hp⟩ := h.pr
  rw [sel_eq, if_neg h.ex]
  unfold admitStep
  rw [hp]
  simp only
  have hchk : c.chk (c.fire s.W (entOf c s)) = .cont (fW1 c s) := by
    unfold Ctx.chk; rw [show c.ht (c.fire s.W (entOf c s)) = c.ht (fW1 c s) from rfl, h.ck]; rfl
  rw [hchk]
  simp only [PO.bind]
  have hsort : sortJ c F (fC c s A) b (fW1 c s) = .cont W' := by
    unfold sortJ
    rw [if_pos h.aff]
    unfold Ctx.affOp
    rw [if_neg h.pos, if_pos h.lev, h.corr]
    simp only [Ctx.chk, h.ck']
  rw [show Phase.comp c.G (insert (entOf c s) A) (entOf c s) = fC c s A from rfl, hsort]

/-- A completed step before `F.adm` is before `nadm`. -/
lemma lt_admCnt (c : Ctx n) (F : EvFuel) : ∀ (k : ℕ) (s : St n) (α : ℕ), α < k →
    (∃ s', sel c F (esqFrom c F s α) = .next s') → α < admCnt c F k s
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, s, α, hα, ⟨s', hs'⟩ => by
    unfold admCnt
    rcases hs : sel c F s with s1 | _ | _ | _
    · simp only
      rcases α with _ | α
      · omega
      · rw [esqFrom_succ' c F hs] at hs'
        have := lt_admCnt c F k s1 α (by omega) ⟨s', hs'⟩
        omega
    all_goals
      exfalso
      have hst : ∀ β, esqFrom c F s β = s := by
        intro β; induction β with
        | zero => rfl
        | succ β ih => rw [esqFrom, ih, hs]
      rw [hst] at hs'; rw [hs] at hs'; simp at hs'

/-- A fold at a selection time `α < F.adm` is a completed admission: `α < nadm`. -/
lemma IsFold.lt_nadm {c : Ctx n} {F : EvFuel} {α : ℕ} {A : Finset (Fin n)} {b W' : Vec n}
    (h : IsFold c F (c.esq F α) A b W') (hα : α < F.adm) : α < c.nadm F :=
  lt_admCnt c F F.adm St.init α hα ⟨_, h.sel⟩

/-- The selection state after a fold. -/
lemma IsFold.esq_succ {c : Ctx n} {F : EvFuel} {α : ℕ} {A : Finset (Fin n)} {b W' : Vec n}
    (h : IsFold c F (c.esq F α) A b W') : (c.esq F (α + 1)).W = W' := by
  show (esqFrom c F St.init (α + 1)).W = W'
  rw [esqFrom]; rw [show esqFrom c F St.init α = c.esq F α from rfl, h.sel]

/-! ### The incidence sum of the run -/

open Classical in
/-- **The incidence sum of the loop** is the sum of the step counts over the alive times. -/
theorem loopEvCnt3_eq_sum (F : EvFuel) : ∀ (fuel : ℕ) (s : OSt n),
    loopEvCnt3 F fuel s.E s.h =
      ∑ τ ∈ range fuel, if EAlive F s τ then stepEvCnt3 F (etraj F s τ).E (etraj F s τ).h else 0
  | 0, s => by simp [loopEvCnt3]
  | f + 1, s => by
    rw [sum_range_succ', if_pos (ealive_zero F s)]
    simp only [loopEvCnt3]
    rw [show etraj F s 0 = s from rfl]
    rcases hs : stepEv F s.E s.h with _ | _ | M | _
    all_goals simp only
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (ealive_succ.1 h).1; rw [hs] at hM; simp at hM
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (ealive_succ.1 h).1; rw [hs] at hM; simp at hM
    · have hN : EIsNext F s := ⟨M, hs⟩
      have ho : eostep F s = ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ := by simp [eostep, hs]
      rw [add_comm]; congr 1
      have ih := loopEvCnt3_eq_sum F f (eostep F s)
      rw [ho] at ih; simp only at ih
      rw [ih]
      refine sum_congr rfl fun τ _ => ?_
      rw [etraj_succ', ho]
      by_cases ha : EAlive F ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ τ
      · rw [if_pos ha, if_pos (ealive_succ.2 ⟨hN, by rw [ho]; exact ha⟩)]
      · rw [if_neg ha, if_neg (fun h => ha (by have := (ealive_succ.1 h).2; rwa [ho] at this))]
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (ealive_succ.1 h).1; rw [hs] at hM; simp at hM

section Items

variable {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} [NeZero n]

/-- The step counts at alive times: those of the call at a call, `0` otherwise. -/
lemma stepEvCnt3_eq {τ : ℕ} (ha : EAlive F s τ) :
    stepEvCnt3 F (etraj F s τ).E (etraj F s τ).h =
      (open Classical in if ECallAt F s τ then evCnt3 (ectxAt F s τ) F F.adm St.init else 0) := by
  unfold stepEvCnt3
  rcases hc : choosePair (etraj F s τ).E (etraj F s τ).h with _ | ⟨x, y⟩
  · rw [if_neg]; · rfl
    rintro ⟨-, x', hc', -⟩
    have : (ectxAt F s τ).E = (etraj F s τ).E := rfl
    have : (ectxAt F s τ).h = (etraj F s τ).h := rfl
    simp_all
  have hcx : (ectxAt F s τ) = ⟨(etraj F s τ).E, (etraj F s τ).h, y⟩ := by
    simp only [ectxAt, hc]; rfl
  simp only
  by_cases h1 : (etraj F s τ).h x = (etraj F s τ).h y
  · rw [if_pos h1, if_neg]; · rfl
    rintro ⟨-, x', hc', hne, -⟩
    rw [hcx] at hc' hne; rw [hc] at hc'; simp only [Option.some.injEq, Prod.mk.injEq] at hc'
    obtain ⟨rfl, -⟩ := hc'; exact hne h1
  rw [if_neg h1]
  by_cases h2 : ∀ j, (⟨(etraj F s τ).E, (etraj F s τ).h, y⟩ : Ctx n).inS j → symA (etraj F s τ).E y j ≤ 0
  · rw [if_pos h2, if_neg]; · rfl
    rintro ⟨-, -, -, -, j, hj, hp⟩
    rw [hcx] at hj hp
    have := h2 j hj; simp [Ctx.p, Ctx.G] at hp; omega
  rw [if_neg h2]
  have hC : ECallAt F s τ := by
    refine ⟨ha, x, by rw [hcx]; exact hc, by rw [hcx]; exact h1, ?_⟩
    push Not at h2
    obtain ⟨j, hj, hp⟩ := h2
    exact ⟨j, by rw [hcx]; exact hj, by rw [hcx]; simpa [Ctx.p, Ctx.G] using hp⟩
  rw [if_pos hC, hcx]

/-- The incidence of the fold item `R = (τ, α)`. -/
def finc (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : ℕ := incN (ectxAt F s R.1) F ((ectxAt F s R.1).esq F R.2)

open Classical in
/-- **The fold items of the run** before `B`. -/
noncomputable def FIs (F : EvFuel) (s : OSt n) (B : ℕ) : Finset (ℕ × ℕ) :=
  ((range B) ×ˢ (range F.adm)).filter (fun R => ECallAt F s R.1 ∧ 0 < finc F s R)

lemma mem_FIs {B : ℕ} {R : ℕ × ℕ} : R ∈ FIs F s B ↔
    (R.1 < B ∧ R.2 < F.adm) ∧ ECallAt F s R.1 ∧ 0 < finc F s R := by
  classical
  simp [FIs, mem_filter, mem_product]

/-- The incidences of a call are the incidences of its selection steps before `F.adm`. -/
lemma evCnt3_inc (c : Ctx n) (F : EvFuel) :
    (evCnt3 c F F.adm St.init).2.2 = ∑ α ∈ range F.adm, incN c F (c.esq F α) := by
  rw [evCnt3_eq]
  simp only [Prod.snd_sum, selCnt3]
  have hz : ∀ α ∈ range F.adm, α ∉ range (min (admCnt c F F.adm St.init + 1) F.adm) →
      incN c F (c.esq F α) = 0 := by
    intro α hα hα'
    simp only [mem_range] at hα hα'
    by_contra hne
    obtain ⟨A, b, W', hf, -⟩ := incN_pos (Nat.pos_of_ne_zero hne)
    have := hf.lt_nadm hα
    unfold Ctx.nadm at this; omega
  exact sum_subset (fun α hα => by simp only [mem_range] at hα ⊢; omega) hz

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **The incidence sum of the run** is at most the sum over the fold items before `B = Phi + 1`. -/
theorem loopEvCnt3_le_FIs (fuel : ℕ) :
    (loopEvCnt3 F fuel s.E s.h).2.2 ≤ ∑ R ∈ FIs F s (Phi s.E s.h + 1), finc F s R := by
  classical
  set B := Phi s.E s.h + 1
  have hsum : ∑ R ∈ FIs F s B, finc F s R = ∑ τ ∈ range B, if ECallAt F s τ then
      (evCnt3 (ectxAt F s τ) F F.adm St.init).2.2 else 0 := by
    unfold FIs
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun τ _ => ?_
    by_cases hC : ECallAt F s τ
    · simp only [hC, true_and, if_true]
      rw [evCnt3_inc]
      refine sum_congr rfl fun α _ => ?_
      split_ifs with h
      · rfl
      · simp only [finc] at h; omega
    · simp [hC]
  rw [hsum, loopEvCnt3_eq_sum, Prod.snd_sum, Prod.snd_sum]
  set g : ℕ → ℕ := fun τ => if ECallAt F s τ then (evCnt3 (ectxAt F s τ) F F.adm St.init).2.2 else 0 with hg
  have h1 : ∀ τ, (if EAlive F s τ then stepEvCnt3 F (etraj F s τ).E (etraj F s τ).h else 0).2.2 ≤ g τ := by
    intro τ
    by_cases ha : EAlive F s τ
    · rw [if_pos ha, stepEvCnt3_eq ha]; simp only [hg]; split_ifs <;> simp
    · rw [if_neg ha]; simp
  have h2 : ∀ τ, B ≤ τ → g τ = 0 := fun τ hτ => by
    simp only [hg]; rw [if_neg]; intro hC; have := hr.alive_le hC.1; omega
  calc ∑ τ ∈ range fuel, (if EAlive F s τ then stepEvCnt3 F (etraj F s τ).E (etraj F s τ).h else 0).2.2
      ≤ ∑ τ ∈ range fuel, g τ := sum_le_sum fun τ _ => h1 τ
    _ ≤ ∑ τ ∈ range B, g τ := by
        rw [← sum_filter_add_sum_filter_not (range fuel) (· < B)]
        have e : ∑ τ ∈ (range fuel).filter (fun τ => ¬ τ < B), g τ = 0 :=
          sum_eq_zero fun τ hτ => h2 τ (by simp at hτ; omega)
        rw [e, add_zero]
        exact sum_le_sum_of_subset (fun τ hτ => by simp at hτ ⊢; omega)

end Items

end QuiverMutation.SimpleDesc.Evict
