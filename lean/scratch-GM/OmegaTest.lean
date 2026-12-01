import Mathlib
example (x y : ℤ) (h : |x| < |y|) (hy : y ≥ 0) : x < y := by omega
example (x y : ℤ) : max x 0 - max (-x) 0 = x := by omega
example (x : ℤ) (h : (if x > 0 then x else -x) = 3) : x = 3 ∨ x = -3 := by omega
example (a b c : ℤ) (h1 : a = 0 ∧ b < 0 ∧ c > 0 ∨ b = 0) : a = 0 ∨ b = 0 := by omega
