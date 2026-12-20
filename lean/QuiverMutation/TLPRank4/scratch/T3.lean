import Mathlib
example (x0 x1 x2 x3 x4 x5 : ℤ) (h2 : x2 = max x1 0 - x0) (h3 : x3 = max x2 0 - x1) (h4 : x4 = max x3 0 - x2)
  (h5 : x5 = max x4 0 - x3) (hne : x0 ≠ 0 ∨ x1 ≠ 0) :
  (if x1 < 0 ∧ 0 ≤ x0 then 1 else 0) + (if x2 < 0 ∧ 0 ≤ x1 then 1 else 0) + (if x3 < 0 ∧ 0 ≤ x2 then 1 else 0)
  + (if x4 < 0 ∧ 0 ≤ x3 then 1 else 0) + (if x5 < 0 ∧ 0 ≤ x4 then 1 else 0) = (1:ℕ) := by
  split_ifs <;> omega
