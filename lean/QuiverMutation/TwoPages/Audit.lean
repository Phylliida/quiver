import QuiverMutation.TwoPages.Polynomial
import QuiverMutation.TwoPages.Paper

/-! Dependency audit and executable regression tests. No examples are
used by the proof. The decision tests run the exact charged solver. -/
namespace QuiverMutation.TwoPages.Audit
open Matrix
#print axioms grid_gap
#print axioms shared_cut
#print axioms mixed_floor
#print axioms strict_slice
#print axioms good_trial
#print axioms paper_window
#print axioms paper_trial
#print axioms grid_complete
#print axioms magnitude_exact
#print axioms shortDiv_ok
#print axioms recover_sim
#print axioms recover_sound
#print axioms device_cost
#print axioms recover_cost
#print axioms decideC_iff
#print axioms grid_cost
#print axioms two_pages_in_P

private def accepts {n : ℕ} (B : Mat n) := (TwoPages.decideC B).val
private def tri (a b c : ℤ) : Mat 3 := !![0,a,-c; -a,0,b; c,-b,0]
#guard accepts (0 : Mat 0)
#guard accepts (0 : Mat 4)
#guard accepts (tri 1 1 1)
#guard !(accepts (tri 2 2 2))
#guard accepts (tri 3 3 10)
#guard accepts (tri 12 2 10)
#guard accepts (tri 202 2 200)
#guard !(accepts (!![0,0,0,0;0,0,3,-3;0,-3,0,3;0,3,-3,0] : Mat 4))
#guard 0 < (TwoPages.decideC (tri 1 1 1)).cost
end QuiverMutation.TwoPages.Audit
