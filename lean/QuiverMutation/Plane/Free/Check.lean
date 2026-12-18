import QuiverMutation.Plane.Free.Driver
/-! Leaf build and execution tests. `unitMeter` is for value testing only. -/
namespace QuiverMutation.Plane.Free.Regression
open Matrix
#print axioms Free.divideC_spec
#print axioms Free.root_exists
#print axioms Free.Root.exact
#print axioms Free.Root.agrees
#print axioms Free.verify_cost
#print axioms Free.classify_spec
#print axioms Free.touched
#print axioms Free.completed
#print axioms Free.transition
#print axioms Free.terminates
#print axioms Free.reduce_sound
#print axioms Free.reduce_cost
#print axioms Free.Start.model
#print axioms Free.trial_sound
#print axioms Free.sound

private def unitMeter : Tariff := fun _ _ => ⟨1,1,1⟩
private def yes {n : ℕ} (B : Mat n) := (components unitMeter n B).val
private def triangle (a b c : ℤ) : Mat 3 := !![0,a,-c; -a,0,b; c,-b,0]
#guard yes (0 : Mat 0)
#guard yes (0 : Mat 2)
#guard yes (triangle 1 1 1)
#guard yes (triangle 2 1 1)
#guard !(yes (triangle 2 2 2))
#guard yes (triangle 3 1 3)
#guard !(yes (triangle 3 3 3))
#guard yes (triangle 12 2 10)
#guard yes (triangle 202 2 200)
#guard yes (!![0,0,1,1;0,0,-1,1;-1,1,0,-1;-1,-1,1,0] : Mat 4)
#guard !(yes (!![0,2,2,-2;-2,0,1,2;-2,-1,0,0;2,-2,0,0] : Mat 4))
#guard !(yes (!![0,0,0,0;0,0,3,-3;0,-3,0,3;0,3,-3,0] : Mat 4))
end QuiverMutation.Plane.Free.Regression
