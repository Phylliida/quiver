import QuiverMutation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open QuiverMutation Matrix
def detN : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)
def M6 : Mat 6 := !![0, -2, 4, 0, 2, -2; 2, 0, -4, 2, -4, -4; -4, 4, 0, 4, -4, -2; 0, -2, -4, 0, 2, 4; -2, 4, 4, -2, 0, 0; 2, 4, 2, -4, 0, 1]
def M5 : Mat 5 := !![0, -2, 4, 0, 2; 2, 0, -4, 2, -4; -4, 4, 0, 4, -4; 0, -2, -4, 0, 2; -2, 4, 4, -2, 1]
set_option profiler true in
#eval detN 6 M6
set_option profiler true in

