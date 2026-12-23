import QuiverMutation.SimpleDesc.PhaseCostKRun2
import QuiverMutation.SimpleDesc.PhaseCostKBound2

/-!
# PHASE with per-phase budgets: summary

`descendPhK` (`PhaseCostKRule.lean`) is PHASE with two per-phase budgets (K1: `≤ 4n²` simple firings per phase
outside the fold corrections; K2: folded component sizes sum to `≤ n` per phase), rejecting when a budget would be
exceeded; `descendPhKL` adds the global phase budget `N` of `descendPhL`.

* Correctness: on inputs with unit diagonal the budgets never fire (`descendPhK_phaseFuel_eq`); with the phase
  budget `N = 2^25 n³ Z` the rule returns PHASE's result on valid inputs (`descendPhKL_phaseFuel_valid`).
* Cost (every input, `1 ≤ n`, `1 ≤ Z`, unit-cost RAM of `DecideCost.lean`): one phase `≤ 800 n³`
  (`Ctx.cost_phaseKC_le`); the run `≤ 420000000 · n⁶ · Z²` (`descendPhKC_cost_le`), resp. with the phase budget
  `≤ 27000000000 · n⁶ · Z` (`descendPhKLC_cost_le`); the costed runs compute the rules (`descendPhKC_val`,
  `descendPhKLC_val`).
-/

namespace QuiverMutation.SimpleDesc.Phase

variable {n : ℕ}

/-- **The per-phase budgets never fire on inputs with unit diagonal**: with the fuels `phaseFuel n Z`,
`descendPhK` is `descendPh`. -/
theorem descendPhK_phaseFuel_eq {U : Mat n} (hU : ∀ i, U i i = 1) (Z : ℕ) (h₀ : Vec n) (fuel : ℕ) :
    descendPhK (phaseFuel n Z) U h₀ fuel = descendPh (phaseFuel n Z) U h₀ fuel :=
  descendPhK_eq hU (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr h₀ fuel

/-- **Valid inputs**: with the fuels `phaseFuel n Z` and the phase budget `2^25 n³ Z`, `descendPhKL` returns the
result of PHASE. -/
theorem descendPhKL_phaseFuel_valid {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1)
    (hV : Valid U h₀ P) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) (fuel : ℕ) :
    descendPhKL (phaseFuel n Z) U h₀ fuel (2 ^ 25 * n ^ 3 * Z) = descendPh (phaseFuel n Z) U h₀ fuel :=
  descendPhKL_valid hU hV hZ hZ1 (phaseFuel_ok n Z).fuel (phaseFuel_ok n Z).corr fuel

end QuiverMutation.SimpleDesc.Phase
