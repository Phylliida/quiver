import QuiverMutation.Tang.InstanceSC2
open Tang QuiverMutation
def S0 : Mat 20 := quiverOfSC2 (repNP 0) [] (XTP (repNP 0) [])
def S0a : Array (Array ℤ) := Array.ofFn fun i : Fin 20 => Array.ofFn fun j : Fin 20 => S0 i j
#eval S0a
