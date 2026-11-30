import QuiverMutation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open QuiverMutation Matrix

abbrev AM := Array (Array ℤ)
def aget (a : AM) (i j : ℕ) : ℤ := (a.getD i #[]).getD j 0
def apos (x : ℤ) : ℤ := max x 0
def amut (N : ℕ) (k : ℕ) (a : AM) : AM :=
  Array.ofFn (n := N) fun i => Array.ofFn (n := N) fun j =>
    if i.val = k ∨ j.val = k then -aget a i j
    else aget a i j + apos (aget a i k) * apos (aget a k j) - apos (-aget a i k) * apos (-aget a k j)
def abudget (N : ℕ) (a : AM) (v : Array ℤ) (k : ℕ) : ℤ :=
  (List.range N).foldl (fun s j => s + apos (aget a k j) * v.getD j 0) 0
def adesc (N : ℕ) : ℕ → AM → Array ℤ → AM × Array ℤ
  | 0, a, v => (a, v)
  | f + 1, a, v =>
    match (List.range N).find? (fun k => decide (abudget N a v k < 2 * v.getD k 0)) with
    | none => (a, v)
    | some k => adesc N f (amut N k a) (v.set! k (abudget N a v k - v.getD k 0))
def detN : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)
def toMat (N : ℕ) (a : AM) : Mat N := fun i j => aget a i j
def ofMat {N : ℕ} (B : Mat N) : AM := Array.ofFn fun i => Array.ofFn fun j => B i j
def akerCol (N : ℕ) (a : AM) : Option (Array ℤ) :=
  let B := toMat N a
  (List.finRange N).findSome? fun (i : Fin N) =>
    let c := Array.ofFn (n := N) fun j => detN N (B.updateRow i (Pi.single j 1))
    if c.any (· ≠ 0) then some c else none
def T7 : Mat 7 := !![0, 322210, -4, 48, 3998, 34, 12377148; -322210, 0, 85548, -15222, -176043984, -204480, 192; 4, -85548, 0, -12, 1124, -6, -3286186; -48, 15222, 12, 0, -16534, -4, 584818; -3998, 176043984, -1124, 16534, 0, 7676, 6762521680; -34, 204480, 6, 4, -7676, 0, 7854900; -12377148, -192, 3286186, -584818, -6762521680, -7854900, 0]
#eval akerCol 7 (ofMat T7)
#eval match akerCol 7 (ofMat T7) with
  | some c => let c := if c.getD 0 0 < 0 then c.map (- ·) else c
              (adesc 7 (c.foldl (· + ·) 0).toNat (ofMat T7) c)
  | none => (#[], #[])
