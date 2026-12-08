import Mathlib
example (K x : ℕ) (b : Bool) (h : 2 ≤ x) (h2 : x < K + 2 + b.toNat) :
    2*K + b.toNat + 2 - 3 - (2*K + b.toNat + 2 + 1 - 2*x) = 2*(x-2) := by omega
example (K x o : ℕ) (ho : o ≤ 1) (h : 2 ≤ x) (h2 : x < K + 2 + o) :
    2*K + o + 2 - 3 - (2*K + o + 2 + 1 - 2*x) = 2*(x-2) := by omega
