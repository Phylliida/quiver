import QuiverMutation.Tang.Frame

open Tang

#print axioms frame_iff
#print axioms Dmat_eq_Dof
#print axioms ehyp_Emat
#print axioms rowAct_eq_syl
#print axioms syl_reduced
#print axioms adjoint
#check @frame_iff
#check @Dmat_eq_Dof
#check @ehyp_Emat
#check @rowAct_eq_syl
#check @syl_reduced
#check @adjoint
#check @sylAct
#check @syl
-- computability of the data
#eval syl ([((0 : Fin 3), false), (0, true), (1, false), (1, false), (2, true), (0, false)] : List (Fin 3 × Bool))
