import QuiverMutation
import QuiverMutation.UserImpl.No
import QuiverMutation.AdjDescent.Correct
import QuiverMutation.AdjDescent.AnyClass
import QuiverMutation.AdjDescent.Wiggles
import QuiverMutation.FK.Main

/-!
# Axioms used by the reported theorems, part 1 of 3

Split of `Tests/Axioms.lean` (kept unchanged) into parts that each run in well under 90 s;
run all parts with `scripts/check_axioms.sh` from `lean/`. Every line below should print
`[propext, Classical.choice, Quot.sound]` (or a subset, or no axioms at all).
This part: the `#print axioms` lines of the main list.
-/

open QuiverMutation

#print axioms exchange_eq_cT_mul_mul_c
#print axioms Certificate.Valid.mutationAcyclic
#print axioms Certificate.check_sound
#print axioms Certificate.check_complete
#print axioms cert33_check
#print axioms B33_mutationAcyclic
#print axioms B33_mutationAcyclic'
#print axioms mutationAcyclic_of_decideMA
#print axioms decideMA_iff
#print axioms mul_reflProd_simple
#print axioms companion_mul_coxeter
#print axioms sum_sq_le_trace
#print axioms theoremA
#print axioms QuiverMutation.DerivedModel.theoremM
#print axioms QuiverMutation.DerivedModel.kronecker_lemma
#print axioms QuiverMutation.tits
#print axioms QuiverMutation.DerivedModel.theoremB
#print axioms QuiverMutation.cor_class
#print axioms QuiverMutation.DerivedModel.intermediate_section
#print axioms QuiverMutation.DerivedModel.intermediate_cross
#print axioms QuiverMutation.standard_axis
#print axioms QuiverMutation.TF.theoremBp
#print axioms QuiverMutation.lorentz
#print axioms QuiverMutation.nostuck
#print axioms QuiverMutation.DerivedModel.prop_descent
#print axioms QuiverMutation.wild_small
#print axioms QuiverMutation.smallSeed
#print axioms QuiverMutation.smallSeed_finite
#print axioms QuiverMutation.gstar
#print axioms QuiverMutation.gset
#print axioms QuiverMutation.Depth.depth_bound
#print axioms QuiverMutation.Depth.rays
#print axioms QuiverMutation.TF.theoremBp_reject
#print axioms QuiverMutation.DerivedModel.anyclass
#print axioms QuiverMutation.DerivedModel.depth_order
#print axioms QuiverMutation.weights_le_two_of_psd
#print axioms QuiverMutation.decideME_iff
#print axioms QuiverMutation.thmP
#print axioms QuiverMutation.lambda_nonempty
#print axioms QuiverMutation.InLambda.swap
#print axioms QuiverMutation.anyclass_lambda
#print axioms QuiverMutation.isTransport_of_inLambda'
#print axioms QuiverMutation.corR2
#print axioms QuiverMutation.triK_mutationAcyclic
#print axioms QuiverMutation.triK_descent_long
#print axioms QuiverMutation.lowerbound
#print axioms QuiverMutation.lowerbound_solver
#print axioms QuiverMutation.fn_wiggle
#print axioms QuiverMutation.IsPerronVec.rotO
#print axioms QuiverMutation.perron_rule
#print axioms QuiverMutation.perron_unique
#print axioms QuiverMutation.windingorder_sound
#print axioms QuiverMutation.windingorder_complete
#print axioms QuiverMutation.DerivedModel.generic_of_obtuse
#print axioms QuiverMutation.DerivedModel.lemR1
#print axioms QuiverMutation.triK_inLambda
#print axioms QuiverMutation.triK_transport
#print axioms QuiverMutation.gmat_transpose_mul_cmat
#print axioms QuiverMutation.dualBasis_spec
#print axioms QuiverMutation.seed_of_frame
#print axioms QuiverMutation.select_pass_cls
#print axioms QuiverMutation.perron_line
#print axioms QuiverMutation.select_unique_cls
#print axioms QuiverMutation.tauShift
#print axioms QuiverMutation.select_exists_cls
#print axioms QuiverMutation.signstable_plus_cls
#print axioms QuiverMutation.perronNO_cls
#print axioms QuiverMutation.select_exists'
#print axioms QuiverMutation.perronNO'
#print axioms QuiverMutation.perron_line_minus
#print axioms QuiverMutation.select_pass_minus_cls
#print axioms QuiverMutation.select_exists_minus_cls
#print axioms QuiverMutation.select_unique_minus_cls
#print axioms QuiverMutation.perronNO_minus_cls
#print axioms QuiverMutation.select_exists_minus'
#print axioms QuiverMutation.perronNO_minus'
#print axioms QuiverMutation.isWild_of_not_psd
#print axioms QuiverMutation.leftEnd
#print axioms QuiverMutation.dual_at_prefix
#print axioms QuiverMutation.chain_sub_cls
#print axioms QuiverMutation.chain_sup_cls
#print axioms QuiverMutation.deep_ratio_cls
#print axioms QuiverMutation.chain_minus_cls
#print axioms QuiverMutation.initSeg_card_le
#print axioms QuiverMutation.slopeRef_exists
#print axioms QuiverMutation.DerivedModel.gnon_iff_gnonI
#print axioms QuiverMutation.chain
#print axioms QuiverMutation.exists_normPair'
#print axioms QuiverMutation.neville_fn
#print axioms QuiverMutation.cntA_chordless
#print axioms QuiverMutation.igusaSchiffler_nondeg
#print axioms QuiverMutation.seedGram
#print axioms QuiverMutation.seedOrder
#print axioms QuiverMutation.thmP
#print axioms QuiverMutation.decideMA'_iff
#print axioms QuiverMutation.arrow_ineq
#print axioms QuiverMutation.secFrame_exists
#print axioms QuiverMutation.SecFrame.sliceChamber
#print axioms QuiverMutation.axis_chamber
#print axioms QuiverMutation.slice_pset'
#print axioms QuiverMutation.posSys_phiU'
#print axioms QuiverMutation.pq_ne_zero
#print axioms QuiverMutation.perron_regular'
#print axioms QuiverMutation.TF.prop_descent
#print axioms QuiverMutation.TF.walk_inc_reaches
#print axioms QuiverMutation.TF.standard_axis
#print axioms QuiverMutation.relSeed
#print axioms QuiverMutation.slopeRef_within
#print axioms QuiverMutation.wild_small_at
#print axioms QuiverMutation.tu_arrow
#print axioms QuiverMutation.theoremB'
#print axioms QuiverMutation.select_pass'
#print axioms QuiverMutation.select_unique'
#print axioms QuiverMutation.select_pass_minus'
#print axioms QuiverMutation.select_unique_minus'
#print axioms QuiverMutation.TF.anyclass
#print axioms QuiverMutation.TF.depth_order
#print axioms QuiverMutation.TF.lemR1
#print axioms QuiverMutation.TF.generic_of_obtuse
#print axioms QuiverMutation.hasGVecAt_init_unique
#print axioms QuiverMutation.hasGVecAt_init_gmat
#print axioms QuiverMutation.coherent_neg_round
#print axioms QuiverMutation.dvec_sign
#print axioms QuiverMutation.dvec_isRealRoot
#print axioms QuiverMutation.axisFacts
#print axioms QuiverMutation.perron_regClass
#print axioms QuiverMutation.TF.theoremB
#print axioms QuiverMutation.DerivedModel.T_cls_inj_of_classes
#print axioms QuiverMutation.DerivedModel.T_ne_sh_of_classes
