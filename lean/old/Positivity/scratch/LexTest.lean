import Mathlib
example : AddCommGroup (ℝ ×ₗ ℤ) := inferInstance
example : LinearOrder (ℝ ×ₗ ℤ) := inferInstance
example : IsOrderedAddMonoid (ℝ ×ₗ ℤ) := inferInstance
example {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] : IsOrderedAddMonoid (Γ ×ₗ Γ') := inferInstance
example (a b : ℝ) (c d : ℤ) : toLex (a, c) < toLex (b, d) ↔ a < b ∨ a = b ∧ c < d := Prod.Lex.toLex_lt_toLex
example (a b : ℝ) (c d : ℤ) : toLex (a, c) + toLex (b, d) = toLex (a + b, c + d) := rfl
