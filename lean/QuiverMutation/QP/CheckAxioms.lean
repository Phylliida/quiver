import QuiverMutation.QP.Casals
import QuiverMutation.QP.SplitThm
import QuiverMutation.QP.Calc
import QuiverMutation.QP.SplitUnique
import QuiverMutation.QP.DWZ
import QuiverMutation.QP.MutWellDef
import QuiverMutation.QP.InvolFinal
import QuiverMutation.QP.DWZ5
import QuiverMutation.QP.Canonical

/-! Axiom check for the headline theorems of `QuiverMutation.QP`. -/

open QuiverMutation.QP

#print axioms CPA.eq_of_cont
#print axioms SubstData.eq_hom
#print axioms SubstData.bijective_iff
#print axioms CPA.cycEquiv_iff_osum
#print axioms CPA.cder_eq_of_cycEquiv
#print axioms CPA.CycEquiv.map
#print axioms GRightEquiv.symm
#print axioms gArrows_eq_of_rightEquiv
#print axioms card_trivial_block
#print axioms gArrows_preMut
#print axioms GQP.IsGradedMutL.fpst
#print axioms GQP.IsGradedMutR.fpst
#print axioms GQP.IsGradedMutL.euler_eq
#print axioms GQP.IsGradedMutL.cokerEquiv
#print axioms GQP.IsGradedMutL.det_euler
#print axioms CPA.decomp_eq
#print axioms SplitData.step
#print axioms SplitData.limit
#print axioms onePair
#print axioms GQP.exists_split
#print axioms GQP.exists_isGradedMutL
#print axioms CPA.canon_noCycRepeats
#print axioms CPA.cder_single_cyc
#print axioms CPA.cder_mul
#print axioms CPA.boxD_mul
#print axioms CPA.cder_hom
#print axioms CPA.mem_jac_iff_map
#print axioms CPA.cycEquiv_iff_mem_Ccomm
#print axioms CPA.tr_IJ
#print axioms CPA.jac_eq_of_sq
#print axioms CPA.theta_mem
#print axioms CPA.rightEquiv_of_sq
#print axioms GRightEquiv.cancel_trivial
#print axioms tdim_eq_of_rightEquiv
#print axioms tdim_sum
#print axioms GQP.exists_split_std
#print axioms GQP.IsStd.rightEquiv_of_gArrows
#print axioms GQP.IsTrivial.exists_std
#print axioms GQP.split_unique
#print axioms GQP.split_unique'
#print axioms CPA.Dsp_eq_trivSpan
#print axioms GQP.splitting_theorem
#print axioms GQP.cancel_trivial_DWZ
#print axioms brk_mul
#print axioms brk_cycEquiv
#print axioms SubstData.stripL_identity
#print axioms SubstData.stripR_identity
#print axioms psi_brk
#print axioms psi_comp
#print axioms psi_delta
#print axioms GRightEquiv.preMut
#print axioms GQP.IsGradedMutL.rightEquiv
#print axioms GQP.IsGradedMutR.rightEquiv
#print axioms preMut_preMut_equiv
#print axioms CGQP_isTrivial
#print axioms preMut_preMut_split
#print axioms trivial_part_away
#print axioms preMut_sum_away
#print axioms mutation_involutive_raw
#print axioms GQP.IsGradedMutL.involutive
#print axioms GQP.IsGradedMutR.involutive
#print axioms GQP.preMut_rightEquiv_DWZ
#print axioms GQP.mutation_DWZ
#print axioms GQP.mutation_involutive_DWZ
