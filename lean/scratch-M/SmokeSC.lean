import QuiverMutation.Tang.InstanceSC1
open Tang QuiverMutation
def S0 : Mat 23 := quiverOfSC1 (repNP 0) [] (XTP (repNP 0) [])
def S0a : Array (Array ℤ) := Array.ofFn fun i : Fin 23 => Array.ofFn fun j : Fin 23 => S0 i j
#eval S0a
