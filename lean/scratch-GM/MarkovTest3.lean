import QuiverMutation.GadgetMin.Height
open QuiverMutation Tang GadgetMin

namespace GMTest
/-- Markov row mutations for `e = (2,2,2)` at `0, 1, 2` (coordinates `a b c`). -/
def psiP (a b c : ℤ) : ℤ :=
  if (a = 0 ∧ b < 0 ∧ 0 < c) ∨ (b = 0 ∧ c < 0 ∧ 0 < a) ∨ (c = 0 ∧ a < 0 ∧ 0 < b) then 1 else 0
def hq (a b c : ℤ) : ℤ := max a (-a) + max b (-b) + max c (-c)
def PhiP (a b c : ℤ) : ℤ := 2 * hq a b c + psiP a b c
def PhiN (a b c : ℤ) : ℤ := 2 * hq a b c + psiP (-a) (-b) (-c)

set_option maxHeartbeats 2000000 in
theorem M1_01 (a b c : ℤ) (hq0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (h : PhiN (-a) (b + 2 * max a 0) (c - 2 * max (-a) 0) < PhiP a b c) :
    PhiP a b c < PhiN (a - 2 * max (-b) 0) (-b) (c + 2 * max b 0) := by
  revert h hq0
  rcases lt_trichotomy a 0 with h0 | h0 | h0 <;>
  rcases lt_trichotomy b 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy c 0 with h2 | h2 | h2 <;>
  simp only [PhiP, PhiN, psiP, hq] <;>
  simp (disch := omega) only [max_eq_left, max_eq_right, if_pos, if_neg] <;> omega
end GMTest
