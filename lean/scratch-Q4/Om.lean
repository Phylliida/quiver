import Mathlib
example (b : ℤ) (h8 : 8 ∣ b) (hb : b < 0) : (b + 8).natAbs < b.natAbs := by omega
example (b : ℤ) (h8 : 8 ∣ b) (hb : 0 < b) : (-b + 8).natAbs < (-b).natAbs := by omega
