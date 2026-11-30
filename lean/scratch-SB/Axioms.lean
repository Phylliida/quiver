import QuiverMutation.WordProblem.TwoGen
open WordProblem
#print axioms WordProblem.fA_inj
#print axioms WordProblem.fB_inj
#print axioms WordProblem.TwoGenHNN.evalW_wW
#print axioms WordProblem.isTrivial_twoGen_iff
#print axioms WordProblem.wW_length
-- sanity: w_1 and the two-generator form of a^2 b^3 (k = 2)
#eval (wW 1).map fun p => (p.1.val, p.2)
#eval ((twoGenWord ([(0, true), (0, true), (1, true), (1, true), (1, true)] : Word 2)).length,
       (twoGenRels ([[(0, true), (0, true)], [(1, false)]] : List (Word 2))).map List.length)
