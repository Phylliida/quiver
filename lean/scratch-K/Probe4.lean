import QuiverMutation.Tang.Normalize
import Mathlib.LinearAlgebra.Matrix.Adjugate
open QuiverMutation Matrix Tang
def M6 : Mat 6 := !![0, -2, 4, 0, 2, -2; 2, 0, -4, 2, -4, -4; -4, 4, 0, 4, -4, -2; 0, -2, -4, 0, 2, 4; -2, 4, 4, -2, 0, 0; 2, 4, 2, -4, 0, 1]
def M5 : Mat 5 := !![0, -2, 4, 0, 2; 2, 0, -4, 2, -4; -4, 4, 0, 4, -4; 0, -2, -4, 0, 2; -2, 4, 4, -2, 1]
def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2; 0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]
set_option profiler true in
#eval det M5
set_option profiler true in
#eval det M6
set_option profiler true in
#eval decide (∃ π : Equiv.Perm (Fin 7), relabel π B7 = relabel (Equiv.swap 2 5) B7)
