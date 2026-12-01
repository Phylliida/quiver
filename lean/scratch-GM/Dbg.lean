import QuiverMutation.GadgetMin.Height
open QuiverMutation Tang GadgetMin
namespace GadgetMin
def psiP (a b c : ℤ) : ℤ :=
  if (a = 0 ∧ b < 0 ∧ 0 < c) ∨ (b = 0 ∧ c < 0 ∧ 0 < a) ∨ (c = 0 ∧ a < 0 ∧ 0 < b) then 1 else 0
def hq (a b c : ℤ) : ℤ := max a (-a) + max b (-b) + max c (-c)
def PhiP (a b c : ℤ) : ℤ := 2 * hq a b c + psiP a b c
def PhiN (a b c : ℤ) : ℤ := 2 * hq a b c + psiP (-a) (-b) (-c)
def avoidP (a b c : ℤ) : ℤ :=
  if b = 0 ∧ c = 0 then 0 else if a = 0 ∧ c = 0 then 1 else if a = 0 ∧ b = 0 then 2
  else if a = 0 then (if (0 < b ∧ 0 < c) ∨ (b < 0 ∧ c < 0) then 1 else 0)
  else if b = 0 then (if (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0) then 2 else 1)
  else if c = 0 then (if (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) then 0 else 2)
  else if 0 < a ∧ b < 0 then 2 else if 0 < b ∧ c < 0 then 0 else if 0 < c ∧ a < 0 then 1 else 0
def qmP (k : Fin 3) (q : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun j => if j = k then -q k else if j = k + 1 then q j + 2 * max (q k) 0
    else q j - 2 * max (-q k) 0
def PhiPv (q : Fin 3 → ℤ) : ℤ := PhiP (q 0) (q 1) (q 2)
def PhiNv (q : Fin 3 → ℤ) : ℤ := PhiN (q 0) (q 1) (q 2)
def avoidPv (q : Fin 3 → ℤ) : ℤ := avoidP (q 0) (q 1) (q 2)
example (q : Fin 3 → ℤ) : PhiNv (qmP 0 q) = PhiPv q → avoidPv (-qmP 0 q) = avoidPv q := by
  simp only [PhiPv, PhiNv, avoidPv, qmP, Fin.isValue, Fin.reduceAdd, Fin.reduceEq, if_true,
    if_false, Pi.neg_apply, neg_neg]
  generalize q 0 = a; generalize q 1 = b; generalize q 2 = c
  rcases lt_trichotomy a 0 with h0 | h0 | h0 <;>
  rcases lt_trichotomy b 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy c 0 with h2 | h2 | h2
  case inr.inl.inl.inl =>
    simp only [PhiP, PhiN, psiP, hq, avoidP]
    simp (disch := omega) only [max_eq_left, max_eq_right, if_pos, if_neg]
    trace_state
    sorry
  all_goals sorry
end GadgetMin
