import Mathlib
example (x y : ℤ) (h : y = max x 0 - 3) (h2 : x < 0) : y = -3 := by omega
example (x0 x1 x2 x3 x4 x5 : ℤ) (h2 : x2 = max x1 0 - x0) (h3 : x3 = max x2 0 - x1) (h4 : x4 = max x3 0 - x2)
  (h5 : x5 = max x4 0 - x3) (h6 : x6 = max x5 0 - x4) : x5 = x0 ∧ x6 = x1 := by omega
