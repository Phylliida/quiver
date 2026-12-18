import QuiverMutation.Plane.Laurent.Main
import QuiverMutation.Plane.Laurent.SplitSize
/-! Checks for the executable direct selector. None is a proof hypothesis. -/
open QuiverMutation QuiverMutation.Plane QuiverMutation.Plane.Laurent
#print axioms counted_spec
#print axioms coeff_bound
#print axioms coeff_spec
#print axioms detP_eval
#print axioms adjP_eval
#print axioms gauge_eq
#print axioms characteristic
#print axioms switches_spec
#print axioms column_support
#print axioms switchS_eq
#print axioms order_complete
#print axioms indefinite_sound
#print axioms indefinite_complete
#print axioms classify_spec
#print axioms reserved
#print axioms connected_iff
#print axioms direct_iff
#print axioms direct_false_iff
#print axioms direct_eq_staged

namespace QuiverMutation.Plane.Laurent.Regression

def triangle (a b c : ℤ) : Mat 3 := !![0,a,-c; -a,0,b; c,-b,0]
def q5 := triangle 12 2 10
#guard coeff q5 1 2 = 1
#guard List.ofFn (fun i => List.ofFn (fun j => sym q5 i j)) =
  [[2,-12,-10],[-12,2,2],[-10,2,2]]
#guard branch (sym q5) = Mode.wild
#guard List.ofFn (fun i => E2E.A.sgnOf (switches q5 0 i)) = [1,1,-1]
#guard (orderP q5 0).map (fun o : Equiv.Perm (Fin 3) => List.ofFn (fun i => o i)) = some [0,1,2]
#guard matchesP (Laurent.char q5) [1,-5,-5,1]
-- The first adjugate column, after removal of the common t^6 factor.
#guard matchesP ((adjP (cleared q5) 0 0).drop 6) [1,-2,1]
#guard matchesP ((adjP (cleared q5) 1 0).drop 6) [0,-8,12]
#guard matchesP ((adjP (cleared q5) 2 0).drop 6) [10,-14]
#guard branch (sym (triangle 1 1 1)) = Mode.regular none
#guard branch (sym (triangle 2 1 1)) = Mode.regular (some 1)
#guard branch (sym (triangle 2 2 2)) = Mode.excess
#guard direct (triangle 1 1 1)
#guard direct (triangle 2 1 1)
#guard !(direct (triangle 2 2 2))
#guard direct (0 : Mat 0)
#guard direct (0 : Mat 2)
end QuiverMutation.Plane.Laurent.Regression
