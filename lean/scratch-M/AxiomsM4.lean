import QuiverMutation.Tang.InstanceM
open Tang QuiverMutation
#print axioms gMutEquiv_M7G2_iff_M
#print axioms rowHypM_DM
#print axioms quiverOfMm
#print axioms quiverOfM
#print axioms quiverOfM_skew
#print axioms isTrivial_iff_mutEquivM
#print axioms isTrivial_iff_mutEquivMN
#print axioms NM_eq
#print axioms NM_eq'
#print axioms eMg

def Q0 : Mat (NM ([] : List (WordProblem.Word 1))) :=
  quiverOfM (repNP 0) [] (XTP (repNP 0) [])
-- size, skewness check, nonzero count above diagonal
#eval (NM ([] : List (WordProblem.Word 1)))
#eval (List.finRange 50).all fun i => (List.finRange 50).all fun j => Q0 i j == -Q0 j i
#eval ((List.finRange 50).map fun i => ((List.finRange 50).filter fun j => i < j && Q0 i j != 0).length).sum
#eval (List.finRange 50).map fun j => Q0 0 j
#eval (List.finRange 50).map fun j => Q0 16 j
#eval (List.finRange 50).map fun j => Q0 32 j
#eval (List.finRange 50).map fun j => Q0 40 j
#eval (List.finRange 50).map fun j => Q0 44 j
#eval (List.finRange 50).map fun j => Q0 47 j
