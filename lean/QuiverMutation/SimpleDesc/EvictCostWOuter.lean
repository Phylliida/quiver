import QuiverMutation.SimpleDesc.EvictCostWCall
import QuiverMutation.SimpleDesc.EvictCostOuter
import QuiverMutation.SimpleDesc.EvictRepInc

/-!
# LEVB3 costs: the budgeted worklist rule `descendEvWK` and its costed run

* `descendEvWK F U h₀ fuel Ne Na Ni` (`LEVICT-PROOF.md` §8.3 with the worklist PD replay): reject a non-unit diagonal,
  then LEVICT4b's three-budget rule `descendEvL3` (events `Ne`, admissions `Na`, incidences of large continuing folds
  `Ni`) with the worklist replay (`F.work`, LEVB1's `descendEvWL3`).
* **`descendEvWK_valid`**: on valid inputs, at the budgets `2²⁵n³Z`, `2²⁸n³Z`, `4096 b² n³ Z`, `descendEvWK = descendEvW`
  (LEVB1's `descendEvWL3_valid`).
* Costed run (oracle `O`): `stepEvL3C` (pair choice `9n² + 1`, close step `n + 10`, the call `callCW`, its column
  `2n`), `loopEvL3C` (frame write `16n² + 2n` by LEVICT4d's `conjM`/`vecM`), `descendEvWKRunCO`, `descendEvWKCO`.
* **`descendEvWKC_valO`**: `(descendEvWKCO O F U h₀ fuel Ne Na Ni).val = descendEvWK F U h₀ fuel Ne Na Ni` on every input
  (`AdmGood F n`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-! ### The rule -/

/-- **The budgeted worklist rule, run with counts**: the unit-diagonal check, then the three-budget rule with the
worklist replay. -/
def descendEvWKRun (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : Res n × (ℕ × ℕ × ℕ) :=
  if unitDiag U then descendEvL3Run F.work U h₀ fuel Ne Na Ni else (.rejected, (0, 0, 0))

/-- **The budgeted worklist rule** (`LEVICT-PROOF.md` §8.3, Corollary 8.2, with the worklist PD replay): reject a
non-unit diagonal, then LEVICT with global event, admission and incidence budgets. -/
def descendEvWK (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : Res n :=
  (descendEvWKRun F U h₀ fuel Ne Na Ni).1

theorem descendEvWK_eq {U : Mat n} (hU : ∀ i, U i i = 1) (F : EvFuel) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    descendEvWK F U h₀ fuel Ne Na Ni = descendEvWL3 F U h₀ fuel Ne Na Ni := by
  simp [descendEvWK, descendEvWKRun, (unitDiag_iff U).2 hU, descendEvWL3, descendEvL3]

/-- **On valid inputs the budgets never fire** (`LEVICT-PROOF.md` Corollary 8.2): with the budgets `2²⁵n³Z` events,
`2²⁸n³Z` admissions and `4096 b² n³ Z` incidences (`b = incB n = ⌈log₂ 2n⌉`), `descendEvWK = descendEvW`. -/
theorem descendEvWK_valid {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvWK F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) (4096 * incB n ^ 2 * n ^ 3 * Z) =
      descendEvW F U h₀ fuel := by
  rw [descendEvWK_eq hU]; exact (descendEvWL3_valid hU hV hZ hZ1 hF fuel).2

/-! ### The costed run -/

/-- **One outer iteration with three budgets, costed** (oracle `O`): the pair choice (`9n² + 1`), the close test and
close-pair arithmetic (`n + 10`), the call (`callCW`) and its column (`2n`). Also returns the set `T = {x, y}` of
changed frame columns. -/
def stepEvL3C (O : Orc) (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ) :
    Costed (SO n × (ℕ × ℕ × ℕ) × Finset (Fin n)) := do
  tick (9 * n * n + 1)
  match choosePair E h with
  | none => pure (.done, (0, 0, 0), ∅)
  | some (x, y) =>
    if h x = h y then pure (.reject, (0, 0, 0), ∅)
    else do
      tick (n + 10)
      if ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then pure (.next (colOp y (ev y - ev x)), (0, 0, 0), {x, y})
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then pure (.reject, (0, 0, 0), ∅)
          else pure (.next (pdivMat x y (h x / (h y - h x))), (0, 0, 0), {x, y})
        else pure (.reject, (0, 0, 0), ∅)
      else do
        let r ← callCW O ⟨E, h, y⟩ F Ne Na Ni
        tick (2 * n)
        pure (callSO y r.1, r.2, {x, y})

/-- **The outer loop with three budgets, costed**: each frame write `16n² + 2n`. -/
def loopEvL3C (O : Orc) (F : EvFuel) : ℕ → Mat n → Vec n → ℕ → ℕ → ℕ → Costed (Res n × (ℕ × ℕ × ℕ))
  | 0, _, _, _, _, _ => pure (.outOfFuel, (0, 0, 0))
  | f + 1, E, h, Ne, Na, Ni => do
    let r ← stepEvL3C O F E h Ne Na Ni
    match r.1 with
    | .done => pure (.ok E h, r.2.1)
    | .reject => pure (.rejected, r.2.1)
    | .next M => do
      tick (16 * n * n + 2 * n)
      let q ← loopEvL3C O F f (conjM E M r.2.2) (vecM h M r.2.2) (Ne - r.2.1.1) (Na - r.2.1.2.1) (Ni - r.2.1.2.2)
      pure (q.1, r.2.1 + q.2)
    | .oof => pure (.outOfFuel, r.2.1)

/-- **The budgeted worklist rule, costed run** (fuel record `F` with the worklist replay): the unit-diagonal check
(`n + 1`), the zero test (`n + 1`), the sign normalization (`4n³ + 2n²`), the loop. -/
def descendEvWKRunCO (O : Orc) (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    Costed (Res n × (ℕ × ℕ × ℕ)) := do
  tick (n + 1)
  if unitDiag U then do
    tick (n + 1)
    if (List.finRange n).any fun j => decide (h₀ j = 0) then pure (.rejected, (0, 0, 0))
    else do
      tick (4 * n ^ 3 + 2 * n ^ 2)
      loopEvL3C O F.work fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) Ne Na Ni
  else pure (.rejected, (0, 0, 0))

/-- **The budgeted worklist rule, costed** (result only). -/
def descendEvWKCO (O : Orc) (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) : Costed (Res n) := do
  let r ← descendEvWKRunCO O F U h₀ fuel Ne Na Ni
  pure r.1

/-! ### Values -/

lemma evLoopL3_ok (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na Ni : ℕ) (s : St n) (W : Vec n) (ε : ℤ),
    (evLoopL3 c F k Ne Na Ni s).1 = .ok W ε → evLoop c F k s = .ok W ε
  | 0, _, _, _, _, _, _, h => by simp [evLoopL3] at h
  | k + 1, Ne, Na, Ni, s, W, ε, h => by
    simp only [evLoopL3] at h
    by_cases hlim : Fits3 (selCnt3 c F s) Ne Na Ni
    · rw [if_pos hlim] at h
      simp only [evLoop]
      rcases hs : sel c F s with s' | ⟨W', ε'⟩ | _ | _ <;> rw [hs] at h <;> simp only at h
      · exact evLoopL3_ok c F k _ _ _ s' W ε h
      · exact h
      all_goals cases h
    · rw [if_neg hlim] at h; simp at h

lemma stepEvL3_next {F : EvFuel} {E : Mat n} {h : Vec n} {Ne Na Ni : ℕ} {M : Mat n}
    (hs : (stepEvL3 F E h Ne Na Ni).1 = .next M) : stepEv F E h = .next M := by
  unfold stepEvL3 at hs
  unfold stepEv
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs <;> simp only at hs ⊢
  · cases hs
  · by_cases h1 : h x = h y
    · rw [if_pos h1] at hs; cases hs
    · rw [if_neg h1] at hs ⊢
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · rw [if_pos h2] at hs ⊢
        by_cases h3 : symA E x y = 1
        · rw [if_pos h3] at hs ⊢; exact hs
        · rw [if_neg h3] at hs ⊢
          by_cases h4 : symA E x y = 2
          · rw [if_pos h4] at hs ⊢
            by_cases h5 : h x - h x / (h y - h x) * (h y - h x) = 0
            · rw [if_pos h5] at hs; cases hs
            · rw [if_neg h5] at hs ⊢; exact hs
          · rw [if_neg h4] at hs; cases hs
      · rw [if_neg h2] at hs ⊢
        unfold callSO at hs ⊢
        rcases hl : (evLoopL3 ⟨E, h, y⟩ F F.adm Ne Na Ni St.init).1 with ⟨W, ε⟩ | _ | _ <;> rw [hl] at hs
        · unfold evCall; rw [evLoopL3_ok _ F _ _ _ _ _ _ _ hl]; exact hs
        all_goals cases hs

section Val

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **One outer iteration, value** (frame invariant at the iteration). -/
theorem stepEvL3C_val (O : Orc) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work) {E : Mat n} {h : Vec n}
    {Mt : Mat n} (hFr : FInv U h₀ E h Mt) (Ne Na Ni : ℕ) :
    ((stepEvL3C O F E h Ne Na Ni).val.1, (stepEvL3C O F E h Ne Na Ni).val.2.1) = stepEvL3 F E h Ne Na Ni ∧
      ∀ M, (stepEvL3C O F E h Ne Na Ni).val.1 = .next M → UnitOff M (stepEvL3C O F E h Ne Na Ni).val.2.2 := by
  unfold stepEvL3C stepEvL3
  simp only [val_bind, val_tick]
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · simp
  · simp only
    split_ifs with h1 h2 h3 h4 h5
    · simp
    · simp only [val_bind, val_tick, val_pure]
      exact ⟨by first | trivial | rfl, fun M hM => by
        simp only [SO.next.injEq] at hM; subst hM; exact unitOff_colOp y _ (by simp)⟩
    · simp
    · simp only [val_bind, val_tick, val_pure]
      exact ⟨by first | trivial | rfl, fun M hM => by
        simp only [SO.next.injEq] at hM; subst hM; exact unitOff_pdivMat x y _⟩
    · simp
    · simp only [val_bind, val_tick, val_pure]
      have hcall := call_pos h2
      rw [callCW_val hU hFr hc O hF hrep hcall Ne Na Ni]
      refine ⟨by first | trivial | rfl, fun M hM => ?_⟩
      unfold callSO at hM
      split at hM <;> simp only [SO.next.injEq, reduceCtorEq] at hM
      subst hM; exact unitOff_colOp y _ (by simp)

/-- **The outer loop, value** (frame invariant at the start). -/
theorem loopEvL3C_val (O : Orc) {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.work) :
    ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n),
    FInv U h₀ E h Mt → ∀ Ne Na Ni, (loopEvL3C O F f E h Ne Na Ni).val = loopEvL3 F f E h Ne Na Ni
  | 0, _, _, _, _, _, _, _ => rfl
  | f + 1, E, h, Mt, hFr, Ne, Na, Ni => by
    obtain ⟨v1, v2⟩ := stepEvL3C_val hU O hF hrep hFr Ne Na Ni
    simp only [loopEvL3C, loopEvL3, val_bind]
    rcases hr : (stepEvL3C O F E h Ne Na Ni).val with ⟨o, m, T⟩
    rw [hr] at v1 v2
    simp only at v1 v2
    rw [← v1]
    rcases o with _ | _ | M | _
    · rfl
    · rfl
    · simp only [val_bind, val_tick, val_pure]
      have hT := v2 M rfl
      have hst : stepEv F E h = .next M := stepEvL3_next (by rw [← v1])
      have hFr' := stepEv_frame hU hFr hst
      rw [conjM_eq E M T hT, vecM_eq h M T hT, loopEvL3C_val O hF hrep f _ _ _ hFr' _ _ _]
    · rfl

theorem descendEvWKRunCO_val' (O : Orc) {F : EvFuel} (hF : AdmGood F n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKRunCO O F U h₀ fuel Ne Na Ni).val = descendEvWKRun F U h₀ fuel Ne Na Ni := by
  simp only [descendEvWKRunCO, descendEvWKRun, descendEvL3Run, val_bind, val_tick, (unitDiag_iff U).2 hU, if_true]
  split_ifs with h0
  · rfl
  · simp only [val_bind, val_tick]
    have h0' : ∀ j, h₀ j ≠ 0 := fun j hj => h0 (by simp only [List.any_eq_true]; exact ⟨j, by simp, by simp [hj]⟩)
    exact loopEvL3C_val hU O (admGood_withRep Rep.work hF) rfl fuel _ _ _ (finv_init hU h0') Ne Na Ni

end Val

theorem descendEvWKRunCO_val (O : Orc) {F : EvFuel} (hF : AdmGood F n) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKRunCO O F U h₀ fuel Ne Na Ni).val = descendEvWKRun F U h₀ fuel Ne Na Ni := by
  by_cases hU : unitDiag U = true
  · exact descendEvWKRunCO_val' ((unitDiag_iff U).1 hU) O hF fuel Ne Na Ni
  · simp [descendEvWKRunCO, descendEvWKRun, hU]

/-- **Value equality on every input** (any oracle `O`): the costed run computes `descendEvWK`. -/
theorem descendEvWKC_valO (O : Orc) {F : EvFuel} (hF : AdmGood F n) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKCO O F U h₀ fuel Ne Na Ni).val = descendEvWK F U h₀ fuel Ne Na Ni := by
  simp only [descendEvWKCO, val_bind, val_pure, descendEvWK, descendEvWKRunCO_val O hF]

end QuiverMutation.SimpleDesc.Evict
