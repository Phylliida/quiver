import QuiverMutation.Tang.RowOrbit
import QuiverMutation.Tang.GMat

open Tang

#print axioms Tang.mulVec_gmutate_transport
#print axioms Tang.gmutate_gmutate
#print axioms Tang.mutEquiv_reindex_iff
#print axioms Tang.rowAct_reverse_rowAct
#print axioms Tang.gmutate_eq_FT_mul_mul
#print axioms Tang.gmutate_comm
#print axioms Tang.transport_comm
#print axioms Tang.budget_gmutate_transport_of_zero
#print axioms Tang.gmutate_submatrix
#print axioms Tang.transport_transport
#print axioms Tang.gmutate_add_sh
#print axioms Tang.refl_mulVec
#print axioms Tang.corr_add_corr_neg

-- smoke tests: data compute
#eval (gmutate (0 : Fin 3) !![0, 2, -1; -2, 0, 3; 1, -3, 0]) 1 2
#eval rowAct (Dof !![0, 2; -2, 0]) [0, 1, 0] ![1, 2]
#eval (refl ![![1,0],![0,1]].uncurry) (0,0) (1,1)
