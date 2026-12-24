import QuiverMutation.SimpleDesc.EvictCountTotal

/-!
# LEVICT with cut-offs for every-input costs: the rule `descendEvK` (`LEVICT-PROOF.md` §8.3)

`descendEvK F U h₀ fuel Ne Na` is LEVICT3's counter-limited rule `descendEvL` (global event budget `Ne`, admission
budget `Na`; a selection step that would exceed a budget is not made and the call rejects) preceded by one
**unit-diagonal check** of the input (`O(n)` comparisons): if some `U i i ≠ 1` the run rejects at once.

Why the check: on unit-diagonal inputs the frame invariant `FInv` holds at every call of the run (`finv_init`,
`stepEv_frame`), hence `CtxOK` and LEVICT2's call invariant `CI` hold at every selection time (`ci_init`, `sel_spec`);
the every-input cost analysis (`EvictCost*.lean`) uses exactly these facts (bounded resident degrees, exact
PSD tests, Lemma 3.3, …). On valid inputs (which have unit diagonal) the check passes, so
`descendEvK = descendEvL = descendEv` there (`descendEvK_valid`, via `descendEvL_valid`).

Following the coordinator's decision (2026-12-23) there is **no incidence limit**: every affine fold is sorted by
comparison sorting (`LEVICT-PROOF.md` §8.2, `O(n⁴Z log(2n))` accounting).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- The unit-diagonal check (`n` comparisons). -/
def unitDiag (U : Mat n) : Bool := (List.finRange n).all fun i => decide (U i i = 1)

lemma unitDiag_iff (U : Mat n) : unitDiag U = true ↔ ∀ i, U i i = 1 := by
  simp [unitDiag]

/-- **LEVICT with cut-offs, run with counts**: the unit-diagonal check, then `descendEvLRun`. -/
def descendEvKRun (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) : Res n × (ℕ × ℕ) :=
  if unitDiag U then descendEvLRun F U h₀ fuel Ne Na else (.rejected, (0, 0))

/-- **LEVICT with cut-offs** (`LEVICT-PROOF.md` §8.3): reject a non-unit diagonal, then LEVICT with global event and
admission budgets. -/
def descendEvK (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) : Res n := (descendEvKRun F U h₀ fuel Ne Na).1

/-- On unit-diagonal inputs the check passes. -/
theorem descendEvKRun_eq {U : Mat n} (hU : ∀ i, U i i = 1) (F : EvFuel) (h₀ : Vec n) (fuel Ne Na : ℕ) :
    descendEvKRun F U h₀ fuel Ne Na = descendEvLRun F U h₀ fuel Ne Na := by
  simp [descendEvKRun, (unitDiag_iff U).2 hU]

theorem descendEvK_eq {U : Mat n} (hU : ∀ i, U i i = 1) (F : EvFuel) (h₀ : Vec n) (fuel Ne Na : ℕ) :
    descendEvK F U h₀ fuel Ne Na = descendEvL F U h₀ fuel Ne Na := by
  simp [descendEvK, descendEvL, descendEvKRun_eq hU]

/-- **On valid inputs the cut-offs never fire**: `descendEvK = descendEv` with the budgets `2²⁵n³Z` events and
`2²⁸n³Z` admissions (`LEVICT-PROOF.md` Corollary 8.2; LEVICT3's `descendEvL_valid`). -/
theorem descendEvK_valid {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvK F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) = descendEv F U h₀ fuel := by
  rw [descendEvK_eq hU]; exact (descendEvL_valid hU hV hZ hZ1 hF fuel).2

end QuiverMutation.SimpleDesc.Evict
