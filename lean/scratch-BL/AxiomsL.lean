import QuiverMutation.Tang.MembershipN
open Tang
#print axioms Tang.LetterRep.isTrivial_iff_refl
#print axioms Tang.isTrivial_iff_refl_repN
#print axioms Tang.isTrivial_iff_refl_repTang
#print axioms Tang.LetterRep.mem_NL_iff_refl
#print axioms Tang.mem_N_iff_mem_ML
#print axioms Tang.LetterRep.frameHyp_vL
#print axioms Tang.LetterRep.frameHyp_vT
#print axioms Tang.repN
#print axioms Tang.repN_ts
#print axioms Tang.repTang
#print axioms Tang.repTang_vT
#print axioms Tang.lift_matN
-- smoke: letters of a two-generator presentation: a ↦ t0 s0, t ↦ t1 s1
#eval (repN 2).wmat [(.t 0, true), (.s 0, true)]
#eval (repN 2).wmat [(.t 1, true), (.s 1, true)]
#eval (repN 2).wmat (substW [(0, true), (0, true), (0, true)])
#eval (List.finRange (mT ([] : List (WordProblem.Word 1)))).map fun i => [(repN 1).vT [] i (0,0), (repN 1).vT [] i (0,1), (repN 1).vT [] i (1,0), (repN 1).vT [] i (1,1)]
#eval (List.finRange (mT ([] : List (WordProblem.Word 1)))).map fun i => [vT ([] : List (WordProblem.Word 1)) i (0,0), vT ([] : List (WordProblem.Word 1)) i (1,0)]
