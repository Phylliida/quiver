import QuiverMutation.FPST.Graded
import QuiverMutation.FPST.Companion
import QuiverMutation.FPST.Topology
import QuiverMutation.FPST.Proper

/-! Axiom check for the FPST/Casals formalization (agent FPA). Only `propext`, `Classical.choice`,
`Quot.sound` may appear. -/

open QuiverMutation.FPST

#print axioms eulerMat_preMutL
#print axioms eulerMat_preMutR
#print axioms eulerMat_sub_balanced
#print axioms det_mutMat
#print axioms mutMat_mul_self
#print axioms cokerEquiv_preMutL
#print axioms det_eulerMat_preMutL
#print axioms IsGradedMutL.B_eq
#print axioms IsGradedMutL.euler_eq
#print axioms IsGradedMutL.cokerEquiv
#print axioms IsGradedMutL.det_euler
#print axioms IsGradedMutR.euler_eq
#print axioms IsGradedMutSeq.invariance
#print axioms GradedEquiv.invariance
#print axioms GradedEquiv.det_associated
#print axioms gEuler_gaugeDeg
#print axioms euler_descent
#print axioms casals_FN_comparison
#print axioms casals_FN_comparison_det
#print axioms euler_eval_one
#print axioms mutMat_eval_one
#print axioms fpst_invariants_of_mutEquiv
#print axioms milnor_formula
#print axioms isGradedMutL_descent
#print axioms mutMat_descent
#print axioms proper_companion_congr
