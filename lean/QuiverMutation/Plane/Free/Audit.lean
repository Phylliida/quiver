import QuiverMutation.Plane.Free.Polynomial
/-! Audit the *same* program that occurs in the time bound. In particular,
the execution checks use `meter`, not the unit charges of `Free.Check`. -/
namespace QuiverMutation.Plane.Free.Audit
open Matrix
#print axioms Free.realGeometry
#print axioms Free.components_iff
#print axioms Free.Fees.cost
#print axioms Free.trial_cost
#print axioms FreeGame.game_iff
#print axioms FreeGame.game_cost
#print axioms Free.projectedC_iff
#print axioms Free.projectedC_cost
#print axioms Free.projected_in_P

private def accepts {n : ℕ} (B : Mat n) := (projectedC B).val
private def tri (a b c : ℤ) : Mat 3 := !![0,a,-c; -a,0,b; c,-b,0]
#guard accepts (0 : Mat 0)
#guard accepts (tri 1 1 1)
#guard !(accepts (tri 2 2 2))
#guard accepts (tri 12 2 10)
#guard accepts (tri 202 2 200)
#guard !(accepts (!![0,0,0,0;0,0,3,-3;0,-3,0,3;0,3,-3,0] : Mat 4))
#guard 0 < (projectedC (tri 12 2 10)).cost
end QuiverMutation.Plane.Free.Audit
