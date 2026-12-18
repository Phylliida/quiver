import QuiverMutation.Plane.QueryCost
import QuiverMutation.Plane.Complete

/-! Axiom audit and a compressed trace regression from example 6.3. -/
open QuiverMutation QuiverMutation.Plane
#print axioms Basis.Inv.perform
#print axioms endpoint_sound
#print axioms check_sound
#print axioms reduce_sound
#print axioms trial_sound
#print axioms oracle_spec
#print axioms SweepCount.bound
#print axioms algebraic_window
#print axioms divide_sound
#print axioms divide_complete
#print axioms initialized_fuel
#print axioms staged_sound
#print axioms sweepLimit_poly
#print axioms costedSign_poly
#print axioms stored_sign_poly
#print axioms epoch_ok
#print axioms cert_connected
#print axioms Atlas.laws
#print axioms axis_exists
#print axioms supporting
#print axioms anchored_atlas
#print axioms transported_laws
#print axioms reduce_complete
#print axioms transport_laws
#print axioms component_iff
#print axioms staged_complete
#print axioms staged_iff
#print axioms staged_false_iff

namespace QuiverMutation.Plane.Examples

def B : Mat 3 := !![0,12,-10; -12,0,2; 10,-2,0]
def log5 : List (Move 3) := [⟨0,1,.sub⟩, ⟨0,2,.sub⟩, ⟨2,1,.jump 5⟩]
def neg5 : Fin 3 → Bool := fun i => decide (i = 1)

-- Validated as executable regressions, not premises of any proof.
#guard check B 1 0 neg5 log5
#guard !(check B 1 0 neg5 (log5.take 2))
#guard !(check B 1 0 neg5 [⟨0,2,.sub⟩])
def height5 (v : Vec 3) : SignType :=
  if 5 * v 2 < 6 * v 1 then -1 else if 5 * v 2 = 6 * v 1 then 0 else 1
#guard (Plane.reduce (companionAt B 1) height5 64 32).isSome
#guard (Plane.reduce (companionAt B 1) height5 2 32).isNone

-- The positive unit tie produces a zero by ordinary subtraction. It is
-- not an obstruction. The same heights at contact two must be rejected.
def tied (v : Vec 2) : SignType :=
  if v 0 + v 1 < 0 then -1 else if v 0 + v 1 = 0 then 0 else 1
#guard (Plane.reduce !![1,1; 0,1] tied 1 1).isSome
#guard (Plane.reduce !![1,2; 0,1] tied 1 1).isNone
#guard Plane.staged (0 : Mat 0)
#guard Plane.staged (0 : Mat 2)
end QuiverMutation.Plane.Examples
