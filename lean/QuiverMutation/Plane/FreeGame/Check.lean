import QuiverMutation.Plane.FreeGame.Main
open QuiverMutation QuiverMutation.Plane.FreeGame
#print axioms definite
#print axioms clear_eq
#print axioms Trace.fired
#print axioms play_eq
#print axioms checked_rel
#print axioms game_sound
#print axioms game_complete
#print axioms game_iff
#print axioms game_cost
namespace QuiverMutation.Plane.FreeGame.Regression
private def pivot : Mat 4 := !![0,0,1,1; 0,0,-1,1; -1,1,0,-1; -1,-1,1,0]
private def triangle (b : ℤ) : Mat 3 := !![0,b,-1; -b,0,1; 1,-1,0]
#guard (oneGameC pivot 3).val
#guard (oneGameC (triangle 1) 0).val
#guard (oneGameC (triangle 2) 1).val
#guard !(oneGameC (triangle 3) 0).val
#guard !(oneGameC !![0,2,-2; -2,0,2; 2,-2,0] 0).val
#guard !(pre {0,1,2} 3 (!![0,1,-1,0; -1,0,1,0; 1,-1,0,0; 0,0,0,0] : Mat 4)).val
#guard !(pre {0,1} 2 (triangle 2)).val
#guard (oneGameC pivot 3).cost > 0
end QuiverMutation.Plane.FreeGame.Regression
