import QuiverMutation.FinChecks.LinCert
import QuiverMutation.Tang.GMat

/-!
# The invertible-`E` register with two data rows, 18 vertices (wiki CONSTRUCTIONS)

`docs/kernel-descent/register18_check.py`.  `P = E ⊗ [[1,−1],[−1,1]]` (16 vertices, batches
`A = 1–4`, `B = 5–8`, `C = 9–12`, `D = 13–16`) plus two data rows `q₁, q₂` (entries doubled).

* `det_E18`: `det E = 429981696`; `qrank_P18`, `qrank_B18`: corank of `P` is 8, rank of the full matrix
  12; `B18_v`, `budget_B18`, `B18_even`.
* `ABAB_B18`: the word `ABAB` restores the whole matrix (identity on the data rows).
* `DABC_B18`: `DABC` restores the principal part and the data–data entry and multiplies the data rows on the
  left by `G = [[1,2],[2,5]]`; `BADC_B18`: the result of `BADC`.
-/

namespace FinChecks

open QuiverMutation Matrix

def E18 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, -18, 18, 10, 8, 28, 26;
    0, 0, 18, 18, -8, 10, 26, 28;
    18, -18, 0, 0, -8, -10, 10, 8;
    -18, -18, 0, 0, -10, -8, 8, 10;
    -10, 8, 8, 10, 0, 0, 18, 18;
    -8, -10, 10, 8, 0, 0, 18, 18;
    -28, -26, -10, -8, -18, -18, 0, 0;
    -26, -28, -8, -10, -18, -18, 0, 0]

theorem det_E18 : E18.det = 429981696 := by rw [det_eq_berk]; decide +kernel

def P18 : Mat 16 := !![0, 0, 0, 0, -18, 18, 18, -18, 10, -10, 8, -8, 28, -28, 26, -26;
    0, 0, 0, 0, 18, -18, -18, 18, -10, 10, -8, 8, -28, 28, -26, 26;
    0, 0, 0, 0, 18, -18, 18, -18, -8, 8, 10, -10, 26, -26, 28, -28;
    0, 0, 0, 0, -18, 18, -18, 18, 8, -8, -10, 10, -26, 26, -28, 28;
    18, -18, -18, 18, 0, 0, 0, 0, -8, 8, -10, 10, 10, -10, 8, -8;
    -18, 18, 18, -18, 0, 0, 0, 0, 8, -8, 10, -10, -10, 10, -8, 8;
    -18, 18, -18, 18, 0, 0, 0, 0, -10, 10, -8, 8, 8, -8, 10, -10;
    18, -18, 18, -18, 0, 0, 0, 0, 10, -10, 8, -8, -8, 8, -10, 10;
    -10, 10, 8, -8, 8, -8, 10, -10, 0, 0, 0, 0, 18, -18, 18, -18;
    10, -10, -8, 8, -8, 8, -10, 10, 0, 0, 0, 0, -18, 18, -18, 18;
    -8, 8, -10, 10, 10, -10, 8, -8, 0, 0, 0, 0, 18, -18, 18, -18;
    8, -8, 10, -10, -10, 10, -8, 8, 0, 0, 0, 0, -18, 18, -18, 18;
    -28, 28, -26, 26, -10, 10, -8, 8, -18, 18, -18, 18, 0, 0, 0, 0;
    28, -28, 26, -26, 10, -10, 8, -8, 18, -18, 18, -18, 0, 0, 0, 0;
    -26, 26, -28, 28, -8, 8, -10, 10, -18, 18, -18, 18, 0, 0, 0, 0;
    26, -26, 28, -28, 8, -8, 10, -10, 18, -18, 18, -18, 0, 0, 0, 0]

def P18_K : Matrix (Fin 16) (Fin 8) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 1]

/-- Rank `8` over `ℚ` (corank `8`). -/
theorem qrank_P18 : qrank P18 = 8 :=
  qrank_eq P18 (by norm_num) ![0, 2, 4, 6, 8, 10, 12, 14] ![0, 2, 4, 6, 8, 10, 12, 14] (by rw [det_eq_berk]; decide +kernel)
    P18_K (by decide +kernel) ![0, 2, 4, 6, 8, 10, 12, 14] (by rw [det_eq_berk]; decide +kernel)

/-- The 18-vertex matrix with data rows `Q = [q₁; q₂]` (each entry doubled). -/
def B18rows (q1 q2 : Fin 8 → ℤ) : Mat 18 := fun i j =>
  if hi : i.val < 16 then
    (if hj : j.val < 16 then P18 ⟨i, hi⟩ ⟨j, hj⟩
     else if j.val = 16 then -q1 ⟨i.val / 2, by omega⟩ else -q2 ⟨i.val / 2, by omega⟩)
  else if hj : j.val < 16 then (if i.val = 16 then q1 ⟨j.val / 2, by omega⟩ else q2 ⟨j.val / 2, by omega⟩)
  else 0

def q18a : Fin 8 → ℤ := ![2, -2, 0, 0, -4, 4, -2, 2]
def q18b : Fin 8 → ℤ := ![0, 0, 2, -2, 2, -2, -4, 4]

def B18 : Mat 18 := B18rows q18a q18b

lemma B18_lit : B18 = !![0, 0, 0, 0, -18, 18, 18, -18, 10, -10, 8, -8, 28, -28, 26, -26, -2, 0;
    0, 0, 0, 0, 18, -18, -18, 18, -10, 10, -8, 8, -28, 28, -26, 26, -2, 0;
    0, 0, 0, 0, 18, -18, 18, -18, -8, 8, 10, -10, 26, -26, 28, -28, 2, 0;
    0, 0, 0, 0, -18, 18, -18, 18, 8, -8, -10, 10, -26, 26, -28, 28, 2, 0;
    18, -18, -18, 18, 0, 0, 0, 0, -8, 8, -10, 10, 10, -10, 8, -8, 0, -2;
    -18, 18, 18, -18, 0, 0, 0, 0, 8, -8, 10, -10, -10, 10, -8, 8, 0, -2;
    -18, 18, -18, 18, 0, 0, 0, 0, -10, 10, -8, 8, 8, -8, 10, -10, 0, 2;
    18, -18, 18, -18, 0, 0, 0, 0, 10, -10, 8, -8, -8, 8, -10, 10, 0, 2;
    -10, 10, 8, -8, 8, -8, 10, -10, 0, 0, 0, 0, 18, -18, 18, -18, 4, -2;
    10, -10, -8, 8, -8, 8, -10, 10, 0, 0, 0, 0, -18, 18, -18, 18, 4, -2;
    -8, 8, -10, 10, 10, -10, 8, -8, 0, 0, 0, 0, 18, -18, 18, -18, -4, 2;
    8, -8, 10, -10, -10, 10, -8, 8, 0, 0, 0, 0, -18, 18, -18, 18, -4, 2;
    -28, 28, -26, 26, -10, 10, -8, 8, -18, 18, -18, 18, 0, 0, 0, 0, 2, 4;
    28, -28, 26, -26, 10, -10, 8, -8, 18, -18, 18, -18, 0, 0, 0, 0, 2, 4;
    -26, 26, -28, 28, -8, 8, -10, 10, -18, 18, -18, 18, 0, 0, 0, 0, -2, -4;
    26, -26, 28, -28, 8, -8, 10, -10, 18, -18, 18, -18, 0, 0, 0, 0, -2, -4;
    2, 2, -2, -2, 0, 0, 0, 0, -4, -4, 4, 4, -2, -2, 2, 2, 0, 0;
    0, 0, 0, 0, 2, 2, -2, -2, 2, 2, -2, -2, -4, -4, 4, 4, 0, 0] := by decide +kernel

def B18_K : Matrix (Fin 18) (Fin 6) ℤ := !![1, 0, 2, -2, 1, -1;
    1, 0, 2, -2, 1, -1;
    1, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0;
    0, 1, -1, 1, 2, -2;
    0, 1, -1, 1, 2, -2;
    0, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0]

/-- Rank `12` over `ℚ` (corank `6`). -/
theorem qrank_B18 : qrank B18 = 12 :=
  qrank_eq B18 (by norm_num) ![0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 17] ![0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 17] (by rw [det_eq_berk]; decide +kernel)
    B18_K (by decide +kernel) ![0, 2, 4, 6, 8, 12] (by rw [det_eq_berk]; decide +kernel)

theorem B18_v : B18 *ᵥ (fun i => if i.val < 16 then 1 else 0) = 0 := by decide +kernel

theorem budget_B18 (k : Fin 16) :
    72 ≤ Tang.budget B18 (fun i => if i.val < 16 then 1 else 0) (Fin.castLE (by omega) k) := by
  revert k; decide +kernel

theorem B18_even (i j : Fin 18) : Even (B18 i j) := by revert i j; decide +kernel

def wABAB : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]
def wDABC : List (Fin 18) := [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def wBADC : List (Fin 18) := [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]

/-- `ABAB` is the identity. -/
theorem ABAB_B18 : mutateSeq wABAB B18 = B18 := by decide +kernel

/-- `DABC` multiplies the data rows on the left by `G = [[1,2],[2,5]]`. -/
theorem DABC_B18 : mutateSeq wDABC B18 =
    B18rows (fun j => 1 * q18a j + 2 * q18b j) (fun j => 2 * q18a j + 5 * q18b j) := by decide +kernel

theorem BADC_B18 : mutateSeq wBADC B18 = B18rows ![2, -2, 4, -4, 0, 0, -2, 2] ![-4, 4, 2, -2, 2, -2, 0, 0] := by decide +kernel

end FinChecks
