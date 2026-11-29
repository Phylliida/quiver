import QuiverMutation.RootTest

/-!
# The certificate checker with the fast root test

`checkC' c B` is `checkC c B` (`DecideCost.lean`) with `RootTest.rootTestC` in place of `isRealRootC`.

* `val_checkC'`: `(checkC' c B).val = (checkC c B).val` (so `= c.check B`). When `c.B0` is skew the root tests
  agree (`val_rootTestC`); otherwise both conjunctions are `false`.
* `cost_checkC'_le`: with the rows in the box `X`, `(checkC' c B).cost ≤ checkBase n + n · RP n (size X)`:
  polynomial in `n` and the bit size of the rows, independent of the entries of `c.B0`.
-/

namespace QuiverMutation

open Matrix Costed

variable {n : ℕ}

/-- `checkC` with the fast root test. -/
def checkC' (c : Certificate n) (B : Mat n) : Costed Bool := do
  tick (checkBase n)
  let roots ← allC (List.finRange n) fun a => RootTest.rootTestC c.B0 (c.r a)
  pure (decide (IsSkew c.B0) && decide (UpperLabelled c.B0) && roots &&
    decide (∀ a b, a ≠ b → SameSign (c.r a) (c.r b) → bil (cartan c.B0) (c.r a) (c.r b) ≤ 0) &&
    decide (∀ a b, a < b → ¬ (Nonpos (c.r a) ∧ Nonneg (c.r b))) &&
    decide (reflProd (cartan c.B0) c.r = coxeter c.B0) &&
    decide (∀ a b, B (c.σ a) (c.σ b) = c.r a ⬝ᵥ (c.B0 *ᵥ c.r b)))

/-- **`checkC'` answers like `checkC`.** -/
theorem val_checkC' (c : Certificate n) (B : Mat n) : (checkC' c B).val = (checkC c B).val := by
  simp only [checkC', checkC, val_bind, val_pure, val_allC, val_isRealRootC]
  by_cases hs : IsSkew c.B0
  · simp only [RootTest.val_rootTestC hs]
  · simp [hs]

theorem val_checkC'_eq_check (c : Certificate n) (B : Mat n) : (checkC' c B).val = c.check B := by
  rw [val_checkC', val_checkC]

/-- **The cost of `checkC'`**: polynomial in `n` and the bit size of the rows' entry bound `X`. -/
theorem cost_checkC'_le {X : ℕ} (c : Certificate n) (B : Mat n) (hr : c.r ∈ matBox n X) :
    (checkC' c B).cost ≤ checkBase n + n * RootTest.RP n (Nat.size X) := by
  simp only [checkC', cost_bind, cost_tick, cost_pure]
  have := cost_allC_le (List.finRange n) (fun a => RootTest.rootTestC c.B0 (c.r a)) _
    fun a _ => RootTest.cost_rootTestC_le c.B0 (c.r a) fun i => mem_matBox.1 hr a i
  simp only [List.length_finRange] at this
  omega

end QuiverMutation
