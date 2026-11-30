import QuiverMutation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open QuiverMutation Matrix
variable {n : ℕ}

def arrOf (B : Mat n) : Array (Array ℤ) := Array.ofFn fun i => Array.ofFn fun j => B i j
@[noinline] def ofArr (a : Array (Array ℤ)) : Mat n := fun i j => (a.getD i.val #[]).getD j.val 0
def memoMat (B : Mat n) : Mat n := ofArr (arrOf B)
theorem memoMat_eq (B : Mat n) : memoMat B = B := by
  funext i j; simp [memoMat, ofArr, arrOf, Array.getD]

def detL : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detL m (memoMat (A.submatrix Fin.succ j.succAbove))
def detN : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)
theorem detL_eq : ∀ (m : ℕ) (A : Mat m), detL m A = A.det
  | 0, A => by simp [detL]
  | m + 1, A => by
    rw [Matrix.det_succ_row_zero, detL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [memoMat_eq, detL_eq m]
def M6 : Mat 6 := !![0, -2, 4, 0, 2, -2; 2, 0, -4, 2, -4, -4; -4, 4, 0, 4, -4, -2; 0, -2, -4, 0, 2, 4; -2, 4, 4, -2, 0, 0; 2, 4, 2, -4, 0, 1]
def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2; 0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]
set_option profiler true in
#eval detN 6 M6
set_option profiler true in
#eval detL 6 M6
set_option profiler true in
#eval detL 7 B7
set_option profiler true in
#eval detN 7 B7
