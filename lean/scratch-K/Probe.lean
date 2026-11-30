import QuiverMutation.Tang.Normalize
import Mathlib.LinearAlgebra.Matrix.Adjugate

open QuiverMutation Matrix Tang

def B3 : Mat 3 := !![0, 4, -4; -4, 0, 4; 4, -4, 0]
def B5 : Mat 5 := !![0, 2, -2, 4, -4; -2, 0, 2, -2, 2; 2, -2, 0, 2, -2; -4, 2, -2, 0, 4; 4, -2, 2, -4, 0]

#eval (adjugate B3 : Mat 3)
#eval (det B5)
#eval (adjugate B5 : Mat 5)
#eval decide (∃ π : Equiv.Perm (Fin 3), relabel π B3 = B3)
#eval decide (∃ π : Equiv.Perm (Fin 5), relabel π B5 = B5)
