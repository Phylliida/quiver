import QuiverMutation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open QuiverMutation Matrix
variable {n : ℕ}
def arrOf (B : Mat n) : Array (Array ℤ) := Array.ofFn fun i => Array.ofFn fun j => B i j
@[noinline] def ofArr (a : Array (Array ℤ)) : Mat n := fun i j => (a.getD i.val #[]).getD j.val 0
def memoMat (B : Mat n) : Mat n := ofArr (arrOf B)
def detL : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detL m (memoMat (A.submatrix Fin.succ j.succAbove))
def detN : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)
def M6 : Mat 6 := !![0, -2, 4, 0, 2, -2; 2, 0, -4, 2, -4, -4; -4, 4, 0, 4, -4, -2; 0, -2, -4, 0, 2, 4; -2, 4, 4, -2, 0, 0; 2, 4, 2, -4, 0, 1]
def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2; 0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]
#eval detL 6 M6
#eval detL 7 B7
#eval detN 7 B7
