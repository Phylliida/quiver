import QuiverMutation.GadgetMin.Height
open QuiverMutation Tang GadgetMin

namespace GMTest
/-- Markov row mutation; `σ = true` means `e = (2,2,2)`. -/
def qmut (σ : Bool) (k : Fin 3) (q : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun j => if j = k then -q k
    else if j = k + 1 then (if σ then q j + 2 * max (q k) 0 else q j - 2 * max (-q k) 0)
    else (if σ then q j - 2 * max (-q k) 0 else q j + 2 * max (q k) 0)

def psiP (q : Fin 3 → ℤ) : ℤ :=
  if (q 0 = 0 ∧ q 1 < 0 ∧ 0 < q 2) ∨ (q 1 = 0 ∧ q 2 < 0 ∧ 0 < q 0) ∨ (q 2 = 0 ∧ q 0 < 0 ∧ 0 < q 1)
  then 1 else 0

def Phi (σ : Bool) (q : Fin 3 → ℤ) : ℤ :=
  2 * (max (q 0) (-q 0) + max (q 1) (-q 1) + max (q 2) (-q 2)) + (if σ then psiP q else psiP (-q))

set_option maxHeartbeats 4000000 in
theorem M1 (σ : Bool) (q : Fin 3 → ℤ) (hq : ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0)) (k k' : Fin 3)
    (h : Phi (!σ) (qmut σ k q) < Phi σ q) (hk : k' ≠ k) : Phi σ q < Phi (!σ) (qmut σ k' q) := by
  revert h hk
  cases σ <;> fin_cases k <;> fin_cases k' <;>
    simp [Phi, psiP, qmut] <;> omega
end GMTest
