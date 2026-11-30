import QuiverMutation.Tang.InstanceSC1
open Tang
def relsA : List (WordProblem.Word 1) := []
def nA : ℕ := NSC1 relsA
#eval nA
#eval (List.finRange (NSC1 relsA)).map fun i => (List.finRange (NSC1 relsA)).map fun j =>
  quiverOfSC1 (repNP 0) relsA (XTP (repNP 0) relsA) i j
