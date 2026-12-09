import Mathlib
def bipO (e : ℕ) : ℤ := if e % 2 = 1 then 1 else -1
def Ofam (m j e : ℕ) : ℤ := if e < j then 1 else if e = j then -1 else if e ≤ 2 * m then 1 else bipO e
example (p m : ℕ) : ∀ e, 1 ≤ e → e + 1 ≤ p → Ofam (m + 1) (2 * (m + 1)) e = Ofam m 0 e := by
  intro e h1 _
  unfold Ofam bipO
  split_ifs <;> first | omega | (trace_state; sorry)
