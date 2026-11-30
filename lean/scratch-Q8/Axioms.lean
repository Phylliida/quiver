import QuiverMutation.Tang.Words
open Tang
#print axioms Tang.phi_injective
#print axioms Tang.phi_mem_gamma4
#print axioms Tang.wmat_eq_phi
#print axioms Tang.mk_commW
#print axioms Tang.frameHyp_vT
#eval wmat (commW ([((0 : Fin 1), true)] : WordProblem.Word 1))
#eval mT ([[((0 : Fin 1), true), ((0 : Fin 1), true)]] : List (WordProblem.Word 1))
#eval vT ([[((0 : Fin 1), true)]] : List (WordProblem.Word 1)) ⟨5, by decide⟩ (0, 1)
