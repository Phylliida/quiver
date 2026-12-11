import QuiverMutation.CMatDichotomy.Instances
import QuiverMutation.CMatDichotomy.COnlyInstances
import QuiverMutation.CMatDichotomy.CEPFree

/-! Axiom check for the C-matrix dichotomy (agents MISC, MISC2). Expected: only propext, Classical.choice, Quot.sound. -/

open CMatDichotomy

#print axioms cmat_dichotomy
#print axioms cmat_dichotomy_upTo
#print axioms cmat_dichotomy_re
#print axioms cmat_dichotomy_upTo_re
#print axioms not_computable_cmat_bound
#print axioms rePred_isPrincipalSeed
#print axioms rePred_isPrincipalSeedUpTo
#print axioms computablePred_mutEquiv_of_seed
#print axioms klrSource_cmat_dichotomy
#print axioms klrSource_no_computable_cmat_bound
#print axioms klrSource_no_computable_cmat_bound_upTo
#print axioms klrSourceN_cmat_dichotomy
#print axioms klrSourceN3_cmat_dichotomy
#print axioms exists_cmat_dichotomy_38
#print axioms computablePred_isPrincipalSeed_of_pathBounded
#print axioms cmat_dichotomy_path
#print axioms klrSource_cmat_dichotomy_path
-- MISC2: C-matrices alone
#print axioms exchange_eq_cmat
#print axioms isPrincipalSeed_iff
#print axioms isPrincipalSeedUpTo_iff
#print axioms rePred_isCMat
#print axioms rePred_isCMatUpTo
#print axioms computablePred_isCMat_iff
#print axioms computablePred_isCMatUpTo_iff
#print axioms cmatC_dichotomy
#print axioms cmatC_dichotomy_upTo
#print axioms inBox_exchange_of_inBox_cmat
#print axioms seedPathBounded_of_cPathBounded
#print axioms computablePred_isCMat_of_cPathBounded
#print axioms cmatC_dichotomy_path
#print axioms klrSource_cmatC_dichotomy
#print axioms klrSource_no_computable_cmatC_bound
#print axioms klrSource_cmatC_dichotomy_path
#print axioms klrSourceN_cmatC_dichotomy
#print axioms klrSourceN3_cmatC_dichotomy
#print axioms exists_cmatC_dichotomy_38
-- MISC3: CEP-free (r+3)-norm theorem
#print axioms NormRoute.symm_twist_mem_iff
#print axioms NormRoute.normThm
#print axioms winHyp_hh_castLE
#print axioms nsubJ_TLN_eq
#print axioms normThm_le5
