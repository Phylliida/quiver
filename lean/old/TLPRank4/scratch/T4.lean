import QuiverMutation.TLPRank4.Frozen
namespace QuiverMutation.TLP
open Matrix QuiverMutation QuiverMutation.COQ
variable {n : ℕ}
example (B : Mat n) (o : Equiv.Perm (Fin n)) (x a y b : Fin n) :
    wind B o ![x, a, y, b] = eta B o x a + eta B o a y + eta B o y b + eta B o b x := by
  rw [wind_eq_sum_eta, Fin.sum_univ_four]
  rfl
example (B : Mat n) (x a y b : Fin n) (h : IsFwd B ![x, a, y, b]) : 0 < B x a := by
  have := h 0
  simpa using this
end QuiverMutation.TLP
