import QuiverMutation.KLR.BusyBeaver
open KDesc Undecidability.Explicit QuiverMutation
#print axioms not_computable_length_bound
#print axioms not_computable_weight_bound
#print axioms computablePred_within
#print axioms within_of_bounded
#print axioms klr_mutation_distance_not_computably_bounded
#print axioms klr_mutation_weight_not_computably_bounded
#print axioms klr_strictPos_distance_not_computably_bounded
#print axioms klr_strictPos_weight_not_computably_bounded
#print axioms strictSource_264_not_computably_bounded
-- smoke: the bounded test on a small example (A2 quiver)
def A2 : Mat 2 := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -1 else 0
#eval (withinTest A2 (mutate 0 A2, 0), withinTest A2 (mutate 0 A2, 1), withinTest A2 (A2, 0), matSize A2)
