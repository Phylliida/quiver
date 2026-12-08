import QuiverMutation.Laurent.CoeffFree
import QuiverMutation.Laurent.GVec

/-! Axiom check for the Laurent-phenomenon and `F`-polynomial headline theorems (expected:
`propext`, `Classical.choice`, `Quot.sound` only). -/

#print axioms QuiverMutation.Laurent.laurent_phenomenon
#print axioms QuiverMutation.Laurent.laurent_phenomenon_sum
#print axioms QuiverMutation.Laurent.laurentRing_eq_closure
#print axioms QuiverMutation.Laurent.clusterAlgebra_le_laurentRing
#print axioms QuiverMutation.Laurent.isClusterVar_mem_Dsub
#print axioms QuiverMutation.Laurent.clusOf_mem_map
#print axioms QuiverMutation.Laurent.local_lemma
#print axioms QuiverMutation.Laurent.prime_PZ
#print axioms QuiverMutation.Laurent.hasLeftInv_seedOf
#print axioms QuiverMutation.Laurent.cf_specialise
#print axioms QuiverMutation.Laurent.cf_laurent_phenomenon
#print axioms QuiverMutation.Laurent.IsValueAtOne.unique
#print axioms QuiverMutation.Laurent.isValueAtOne_Fpoly
#print axioms QuiverMutation.Laurent.valueAtOne_mem_polyY
#print axioms QuiverMutation.Laurent.Fpoly_nil
#print axioms QuiverMutation.Laurent.Fpoly_append_ne
#print axioms QuiverMutation.Laurent.Fpoly_append_self
#print axioms QuiverMutation.Laurent.Fpoly_ne_zero
#print axioms QuiverMutation.Laurent.Fpoly_unique
#print axioms QuiverMutation.Laurent.not_X_dvd_Fpoly
#print axioms QuiverMutation.Laurent.gmatL_mul_B
#print axioms QuiverMutation.Laurent.gvecL_append_self'
#print axioms QuiverMutation.Laurent.isHomog_lrep
#print axioms QuiverMutation.Laurent.eq_gvecL_of_isHomog
#print axioms QuiverMutation.Laurent.separation_formula
#print axioms QuiverMutation.Laurent.hasGVecAt_init_gvecL
#print axioms QuiverMutation.Laurent.hasGVecAt_init_iff
#print axioms QuiverMutation.Laurent.gvecL_eq_gmat
