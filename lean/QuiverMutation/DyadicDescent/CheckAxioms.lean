import QuiverMutation.DyadicDescent.Sound
import QuiverMutation.DyadicDescent.Fuel
import QuiverMutation.DyadicDescent.Complete

/-! Axiom check of the headline theorems of `DyadicDescent/` (`docs/dyadic-descent/DESCENT-PROOF.md`). -/

open QuiverMutation.DyadicDescent

-- Theorem 3.1: soundness on every input
#print axioms reduceD_sound
-- Theorem 4.2: termination with the explicit fuel
#print axioms reduceD_terminates
-- Theorems 5.7/5.8: completeness in the chamber setting
#print axioms reduceD_complete
-- the ingredients
#print axioms route_lemma
#print axioms strict_gap
#print axioms sweepD_valid
#print axioms guard_valid
#print axioms twoinv_step
#print axioms endpoint_perm
