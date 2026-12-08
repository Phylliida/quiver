import QuiverMutation.PolyArea.Theorems

/-! Axiom audit for the polygon-area invariant (agent POLY). Expected: `propext`, `Classical.choice`,
`Quot.sound` only. -/

open QuiverMutation.PolyArea

-- realization (rank ≤ 2 ⟺ realizable) and how `z` / the angular order transform
#print axioms exists_rat_realization
#print axioms exists_realization
#print axioms rank_le_two_iff_realizable
#print axioms realizes_gmutate
#print axioms zmut_arg_lt_iff_ne
#print axioms zmut_arg_self
#print axioms arg_lt_iff_sec
-- Theorem 1: invariance
#print axioms polyQ_zmut
#print axioms polyQ_gmutate
#print axioms polyQ_gmutateSeq
#print axioms isKerR_rtransport
#print axioms rtransport_intCast
#print axioms polyQ_rot
#print axioms polyQ_eq_of_realizes
-- Theorem 2: positive definite on codimension ≤ 1
#print axioms negSD_all
#print axioms polyQ_posDef_codim_one
#print axioms polyQ_posDef_subspace
-- Theorem 3: at most one expanding eigenvalue for loops
#print axioms card_roots_norm_gt_one_le_one
#print axioms polyQ_loopL
#print axioms loop_card_expanding_le_one
#print axioms loop_card_expanding_le_one_of_rank
