import QuiverMutation.FinChecks.FrozenRow

/-!
# Gadget reflections with one frozen row (wiki CONSTRUCTIONS, "gadget" rows tagged [num])

`docs/size-reduction/numerics/ig3_check.py` (a), (b) and `ig3_check2.py` (1), (3), (4)
(`prover-logs/improved-gadget-3.txt` lines 1774–2657).  All frozen-row statements are proved for **all**
integer parameters (the scripts check a finite range).

* `gadget3`: 3-vertex non-radical gadget `P₀` (+1 outside vertex), word `cabc` + `(ab)`:
  frozen row `(−x,−x,2x,y) ↦ (x,x,−2x,y+4x)`, i.e. `(x,y) ↦ (−x, y+4x)`.
* `gadget5`: 5-vertex charge-changing reflection (weights 16/4), word `cabc` + `(ab)`:
  `(−14x,−14x,8x,y,z) ↦ (14x,14x,−8x,y+16x,z)`, i.e. `(x,y,z) ↦ (−x, y+8x, z)` (on even `y, z` as in the
  script: `(2y, 2z) ↦ (2y+16x, 2z)`).
* `radical8`: connected 4-vertex radical reflection in the 8-vertex quiver `P_ij = 2 det(Z_i, Z_j)`, word
  `cabd` + `(ab)(cd)`: `x p + y r ↦ −x p + y r` (`p, r` radical vectors).
* `flat4`: flat 2-vertex reflection on the weight-2 4-cycle, mutate 1, 3, swap:
  `(x, y, x, −2x−y) ↦ (−x, y+2x, −x, −y)`.
* `lock4`: the universal 4-vertex lock identities.
-/

namespace FinChecks

open QuiverMutation Matrix

/-! ### 3-vertex non-radical gadget -/

def G3 : Mat 4 := !![0, 4, -2, 2; -4, 0, 2, -2; 2, -2, 0, 0; -2, 2, 0, 0]

def G3_1 : Mat 4 := !![0, 0, 2, 2; 0, 0, -2, -2; -2, 2, 0, 0; -2, 2, 0, 0]
lemma G3_step1 : mutate 2 G3 = G3_1 := by decide
def G3_2 : Mat 4 := !![0, 0, -2, -2; 0, 0, -2, -2; 2, 2, 0, 0; 2, 2, 0, 0]
lemma G3_step2 : mutate 0 G3_1 = G3_2 := by decide
def G3_3 : Mat 4 := !![0, 0, -2, -2; 0, 0, 2, 2; 2, -2, 0, 0; 2, -2, 0, 0]
lemma G3_step3 : mutate 1 G3_2 = G3_3 := by decide
def G3_4 : Mat 4 := !![0, -4, 2, -2; 4, 0, -2, 2; -2, 2, 0, 0; 2, -2, 0, 0]
lemma G3_step4 : mutate 2 G3_3 = G3_4 := by decide

lemma isSkew_G3 : IsSkew G3 := by decide

theorem gadget3 (x y : ℤ) :
    relabel (Equiv.swap 0 1) (mutateSeq [2, 0, 1, 2] (withRow G3 ![-x, -x, 2 * x, y])) =
      withRow G3 ![x, x, -2 * x, y + 4 * x] := by
  rw [show ([2, 0, 1, 2] : List (Fin 5)) = ([2, 0, 1, 2] : List (Fin 4)).map Fin.castSucc from rfl,
    mutateSeq_withRow _ isSkew_G3, relabel_withRow (Equiv.swap 0 1) (Equiv.swap 0 1) (by decide)
      (by decide)]
  congr 1
  · decide
  · simp only [rowSeq, G3_step1, G3_step2, G3_step3]
    funext j
    fin_cases j <;> simp [rowStep, pos, G3, G3_1, G3_2, G3_3, Equiv.swap_apply_def] <;> omega

/-! ### 5-vertex charge-changing reflection -/

def G5 : Mat 5 := !![0, 16, -4, 4, -16; -16, 0, 4, -4, 16; 4, -4, 0, 0, 0; -4, 4, 0, 0, 0; 16, -16, 0, 0, 0]

def G5_1 : Mat 5 := !![0, 0, 4, 4, -16; 0, 0, -4, -4, 16; -4, 4, 0, 0, 0; -4, 4, 0, 0, 0; 16, -16, 0, 0, 0]
lemma G5_step1 : mutate 2 G5 = G5_1 := by decide
def G5_2 : Mat 5 := !![0, 0, -4, -4, 16; 0, 0, -4, -4, 16; 4, 4, 0, 0, -64; 4, 4, 0, 0, -64; -16, -16, 64, 64, 0]
lemma G5_step2 : mutate 0 G5_1 = G5_2 := by decide
def G5_3 : Mat 5 := !![0, 0, -4, -4, 16; 0, 0, 4, 4, -16; 4, -4, 0, 0, 0; 4, -4, 0, 0, 0; -16, 16, 0, 0, 0]
lemma G5_step3 : mutate 1 G5_2 = G5_3 := by decide
def G5_4 : Mat 5 := !![0, -16, 4, -4, 16; 16, 0, -4, 4, -16; -4, 4, 0, 0, 0; 4, -4, 0, 0, 0; -16, 16, 0, 0, 0]
lemma G5_step4 : mutate 2 G5_3 = G5_4 := by decide

lemma isSkew_G5 : IsSkew G5 := by decide

/-- The principal part has zero row sums (`P𝟏 = 0`). -/
theorem G5_rowsum : G5 *ᵥ (fun _ => 1) = 0 := by decide

theorem gadget5 (x y z : ℤ) :
    relabel (Equiv.swap 0 1) (mutateSeq [2, 0, 1, 2] (withRow G5 ![-14 * x, -14 * x, 8 * x, y, z])) =
      withRow G5 ![14 * x, 14 * x, -8 * x, y + 16 * x, z] := by
  rw [show ([2, 0, 1, 2] : List (Fin 6)) = ([2, 0, 1, 2] : List (Fin 5)).map Fin.castSucc from rfl,
    mutateSeq_withRow _ isSkew_G5, relabel_withRow (Equiv.swap 0 1) (Equiv.swap 0 1) (by decide)
      (by decide)]
  congr 1
  · decide
  · simp only [rowSeq, G5_step1, G5_step2, G5_step3]
    funext j
    fin_cases j <;> simp [rowStep, pos, G5, G5_1, G5_2, G5_3, Equiv.swap_apply_def] <;> omega

/-! ### Connected 4-vertex radical reflection (8 vertices) -/

/-- `Z_i` (columns of the realization). -/
def Zv : Fin 8 → Fin 2 → ℤ := ![![-1, 0], ![1, 2], ![0, -1], ![0, 1], ![1, 3], ![2, 1], ![-3, 1], ![0, -7]]

def R8 : Mat 8 := !![0, -4, 2, -2, -6, -2, -2, 14; 4, 0, -2, 2, 2, -6, 14, -14; -2, 2, 0, 0, 2, 4, -6, 0; 2, -2, 0, 0, -2, -4, 6, 0; 6, -2, -2, 2, 0, -10, 20, -14; 2, 6, -4, 4, 10, 0, 10, -28; 2, -14, 6, -6, -20, -10, 0, 42; -14, 14, 0, 0, 14, 28, -42, 0]

theorem R8_eq (i j : Fin 8) : R8 i j = 2 * (Zv i 0 * Zv j 1 - Zv i 1 * Zv j 0) := by
  revert i j; decide

def pR : Vec 8 := ![2, 2, -1, -5, -1, 2, 1, 0]
def rR : Vec 8 := ![0, 0, 0, 0, 20, -19, -6, 5]

/-- `p` and `r` are radical vectors of zero charge. -/
theorem radical_pr : pR ᵥ* R8 = 0 ∧ rR ᵥ* R8 = 0 ∧ ∑ i, pR i = 0 ∧ ∑ i, rR i = 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

def R8_1 : Mat 8 := !![0, 0, -2, -2, -2, 6, -2, 14; 0, 0, 2, 2, 2, -6, 2, -14; 2, -2, 0, 0, -2, -4, 6, 0; 2, -2, 0, 0, -2, -4, 6, 0; 2, -2, 2, 2, 0, -10, 8, -14; -6, 6, 4, 4, 10, 0, -14, -28; 2, -2, -6, -6, -8, 14, 0, 42; -14, 14, 0, 0, 14, 28, -42, 0]
lemma R8_step1 : mutate 2 R8 = R8_1 := by decide
def R8_2 : Mat 8 := !![0, 0, 2, 2, 2, -6, 2, -14; 0, 0, 2, 2, 2, -6, 2, -14; -2, -2, 0, 0, -2, 8, 6, 28; -2, -2, 0, 0, -2, 8, 6, 28; -2, -2, 2, 2, 0, 2, 8, 14; 6, 6, -8, -8, -2, 0, -26, -28; -2, -2, -6, -6, -8, 26, 0, 70; 14, 14, -28, -28, -14, 28, -70, 0]
lemma R8_step2 : mutate 0 R8_1 = R8_2 := by decide
def R8_3 : Mat 8 := !![0, 0, 2, 2, 2, -6, 2, -14; 0, 0, -2, -2, -2, 6, -2, 14; -2, 2, 0, 0, -2, -4, 6, 0; -2, 2, 0, 0, -2, -4, 6, 0; -2, 2, 2, 2, 0, -10, 8, -14; 6, -6, 4, 4, 10, 0, -14, -28; -2, 2, -6, -6, -8, 14, 0, 42; 14, -14, 0, 0, 14, 28, -42, 0]
lemma R8_step3 : mutate 1 R8_2 = R8_3 := by decide
def R8_4 : Mat 8 := !![0, 4, 2, -2, 2, -6, 14, -14; -4, 0, -2, 2, -6, -2, -2, 14; -2, 2, 0, 0, -2, -4, 6, 0; 2, -2, 0, 0, 2, 4, -6, 0; -2, 6, 2, -2, 0, -10, 20, -14; 6, 2, 4, -4, 10, 0, 10, -28; -14, 2, -6, 6, -20, -10, 0, 42; 14, -14, 0, 0, 14, 28, -42, 0]
lemma R8_step4 : mutate 3 R8_3 = R8_4 := by decide

lemma isSkew_R8 : IsSkew R8 := by decide

theorem radical8 (x y : ℤ) :
    relabel (Equiv.swap 0 1 * Equiv.swap 2 3) (mutateSeq [2, 0, 1, 3]
      (withRow R8 (fun i => x * pR i + y * rR i))) = withRow R8 (fun i => -x * pR i + y * rR i) := by
  rw [show ([2, 0, 1, 3] : List (Fin 9)) = ([2, 0, 1, 3] : List (Fin 8)).map Fin.castSucc from rfl,
    mutateSeq_withRow _ isSkew_R8, relabel_withRow (Equiv.swap 0 1 * Equiv.swap 2 3)
      (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)]
  congr 1
  · decide
  · simp only [rowSeq, R8_step1, R8_step2, R8_step3]
    funext j
    fin_cases j <;> simp [rowStep, pos, R8, R8_1, R8_2, R8_3, pR, rR, Equiv.swap_apply_def,
      Equiv.Perm.mul_apply] <;> omega

/-! ### Flat 2-vertex reflection on the weight-2 4-cycle -/

def F4 : Mat 4 := !![0, 2, 0, -2; -2, 0, 2, 0; 0, -2, 0, 2; 2, 0, -2, 0]

def F4_1 : Mat 4 := !![0, -2, 0, 2; 2, 0, 2, -4; 0, -2, 0, 2; -2, 4, -2, 0]
lemma F4_step1 : mutate 0 F4 = F4_1 := by decide
def F4_2 : Mat 4 := !![0, -2, 0, 2; 2, 0, -2, 0; 0, 2, 0, -2; -2, 0, 2, 0]
lemma F4_step2 : mutate 2 F4_1 = F4_2 := by decide

lemma isSkew_F4 : IsSkew F4 := by decide

theorem flat4 (x y : ℤ) :
    relabel (Equiv.swap 0 2) (mutateSeq [0, 2] (withRow F4 ![x, y, x, -2 * x - y])) =
      withRow F4 ![-x, y + 2 * x, -x, -y] := by
  rw [show ([0, 2] : List (Fin 5)) = ([0, 2] : List (Fin 4)).map Fin.castSucc from rfl,
    mutateSeq_withRow _ isSkew_F4, relabel_withRow (Equiv.swap 0 2) (Equiv.swap 0 2) (by decide)
      (by decide)]
  congr 1
  · decide
  · simp only [rowSeq, F4_step1]
    funext j
    fin_cases j <;> simp [rowStep, pos, F4, F4_1, Equiv.swap_apply_def] <;> omega

/-! ### The universal 4-vertex lock -/

/-- The weight-4 4-cycle. -/
def H4 : Mat 4 := !![0, 4, 0, -4; -4, 0, 4, 0; 0, -4, 0, 4; 4, 0, -4, 0]

/-- `H𝟏 = 0`, `Hk = 0` for `k = (1,0,1,0)`, and `k · (1,−1,1,−1) = 2`. -/
theorem lock4 : H4 *ᵥ (fun _ => 1) = 0 ∧ H4 *ᵥ ![1, 0, 1, 0] = 0 ∧
    (![1, 0, 1, 0] : Fin 4 → ℤ) ⬝ᵥ ![1, -1, 1, -1] = 2 := by
  refine ⟨by decide, by decide, by decide⟩

end FinChecks
