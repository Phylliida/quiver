import QuiverMutation.DyadicDescent.Ghost
namespace QuiverMutation.DyadicDescent
variable {n : ℕ}
example (st : FState n) (i j : Fin n) (b : Bool) (st2 : FState n) (h : crossD st i j = .ok (b, st2)) : True := by
  unfold crossD at h
  cases hs : shorterD st i j with
  | error e => simp [hs] at h; cases h
  | ok xy =>
    obtain ⟨x, y⟩ := xy
    simp only [hs] at h
    trace_state
    trivial
end QuiverMutation.DyadicDescent
