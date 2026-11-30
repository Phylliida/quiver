import QuiverMutation.Tang.InstanceM
open Tang QuiverMutation

def Q0 : Mat 50 := quiverOfM (repNP 0) [] (XTP (repNP 0) [])

def Q0a : Array (Array ℤ) := Array.ofFn fun i : Fin 50 => Array.ofFn fun j : Fin 50 => Q0 i j

#eval Q0a[0]!
#eval Q0a[16]!
#eval Q0a[32]!
#eval Q0a[40]!
#eval Q0a[45]!
#eval Q0a[47]!
#eval (List.range 50).all fun i => (List.range 50).all fun j => Q0a[i]![j]! == -Q0a[j]![i]!
#eval ((List.range 50).map fun i => ((List.range 50).filter fun j => i < j && Q0a[i]![j]! != 0).length).sum
#eval ((List.range 50).map fun i => ((List.range 50).map fun j => Q0a[i]![j]!.natAbs).foldl max 0).foldl max 0
