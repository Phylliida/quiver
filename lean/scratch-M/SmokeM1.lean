import QuiverMutation.Tang.InstanceM
open Tang QuiverMutation
def Q0 : Mat 50 := quiverOfM (repNP 0) [] (XTP (repNP 0) [])
#eval (List.finRange 50).map fun j => Q0 0 j
