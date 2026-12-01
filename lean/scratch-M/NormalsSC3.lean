import QuiverMutation.Tang.InstanceT
open Tang
#eval (List.finRange (mTP ([] : List (WordProblem.Word 1)))).map fun i => (List.finRange 2).map fun a => (List.finRange 2).map fun b => (repNP 0).vTP [] i (a, b)
#eval (List.finRange (mTP z2Rels)).map fun i => (List.finRange 2).map fun a => (List.finRange 2).map fun b => (repNP 1).vTP z2Rels i (a, b)
#eval (List.finRange 3).map fun q => (repNP 1).mat q
