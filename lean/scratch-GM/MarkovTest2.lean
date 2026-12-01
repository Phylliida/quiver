import QuiverMutation.GadgetMin.Height
open QuiverMutation Tang GadgetMin

namespace GMTest
def qm (k : Fin 3) (q : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun j => if j = k then -q k else if j = k + 1 then q j + 2 * max (q k) 0
    else q j - 2 * max (-q k) 0

def psiP (q : Fin 3 → ℤ) : ℤ :=
  if (q 0 = 0 ∧ q 1 < 0 ∧ 0 < q 2) ∨ (q 1 = 0 ∧ q 2 < 0 ∧ 0 < q 0) ∨ (q 2 = 0 ∧ q 0 < 0 ∧ 0 < q 1)
  then 1 else 0

def hq (q : Fin 3 → ℤ) : ℤ := max (q 0) (-q 0) + max (q 1) (-q 1) + max (q 2) (-q 2)
def PhiP (q : Fin 3 → ℤ) : ℤ := 2 * hq q + psiP q
def PhiN (q : Fin 3 → ℤ) : ℤ := 2 * hq q + psiP (-q)

set_option maxHeartbeats 20000000 in
theorem M1 (q : Fin 3 → ℤ) (hq0 : ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0)) (k' : Fin 3)
    (h : PhiN (qm 0 q) < PhiP q) (hk : k' ≠ 0) : PhiP q < PhiN (qm k' q) := by
  revert h hk hq0
  rcases lt_trichotomy (q 0) 0 with h0 | h0 | h0 <;>
  rcases lt_trichotomy (q 1) 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy (q 2) 0 with h2 | h2 | h2 <;>
  fin_cases k' <;>
  simp only [PhiP, PhiN, psiP, hq, qm, Fin.isValue, Pi.neg_apply, Fin.reduceAdd, Fin.reduceEq,
    if_true, if_false, ne_eq, not_true, not_false_eq_true, imp_false, reduceCtorEq] <;>
  simp (disch := omega) only [max_eq_left, max_eq_right, if_pos, if_neg] <;> omega
end GMTest
