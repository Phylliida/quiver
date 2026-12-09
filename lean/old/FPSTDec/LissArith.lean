import QuiverMutation.FPSTDec.PathDet
import QuiverMutation.FPSTConj.Scan

/-!
# Grid arithmetic for the Lissajous quiver

`gq c t j l t' j' l'`: the exchange matrix entry between grid squares `(j, l)` (type `t`: node iff `true`) and
`(j', l')` of the Lissajous divide `liss a b c` (FPST sign conventions: regions `⊕` at even levels, arrows
`node → ⊕ → ⊖ → node`). **`grid_arith`**: with blocks `⊖ < node < ⊕`, the matrix `1 - (block-upper part)` is the
tensor product `U_{c+1} ⊗ U_0` of two bipartite path matrices (`Uf`).
-/

namespace QuiverMutation.FPSTDec

open FPSTConj

/-- Entry of the grid quiver. -/
def gq (t : Bool) (j l : ℕ) (t' : Bool) (j' l' : ℕ) : ℤ :=
  match t, t' with
  | true, false =>
    if (l' = l ∧ (j' = j + 1 ∨ j' + 1 = j)) ∨ ((l' = l + 1 ∨ l = l' + 1) ∧ j' = j) then sgn l' else 0
  | false, true =>
    if (l = l' ∧ (j = j' + 1 ∨ j + 1 = j')) ∨ ((l = l' + 1 ∨ l' = l + 1) ∧ j = j') then -sgn l else 0
  | false, false =>
    (if l' = l + 1 ∧ (j + 1 = j' ∨ j' + 1 = j) then sgn l else 0) -
      (if l = l' + 1 ∧ (j' + 1 = j ∨ j + 1 = j') then sgn l' else 0)
  | true, true => 0

/-- Blocks: `⊖` regions `0`, nodes `1`, `⊕` regions `2`. -/
def blkG (t : Bool) (l : ℕ) : ℕ := if t then 1 else if l % 2 = 0 then 2 else 0

/-- Entries of the bipartite path matrix `U = 1 - N`. -/
def Uf (ε x y : ℕ) : ℤ := (if x = y then 1 else 0) - (if Src ε x ∧ (y = x + 1 ∨ x = y + 1) then 1 else 0)

lemma near_cases (x y : ℕ) : y = x ∨ y = x + 1 ∨ x = y + 1 ∨ (y + 2 ≤ x ∨ x + 2 ≤ y) := by omega

lemma gq_far_j {t t' : Bool} {j l j' l' : ℕ} (h : j' + 2 ≤ j ∨ j + 2 ≤ j') : gq t j l t' j' l' = 0 := by
  cases t <;> cases t' <;> simp only [gq] <;> split_ifs <;> omega

lemma gq_far_l {t t' : Bool} {j l j' l' : ℕ} (h : l' + 2 ≤ l ∨ l + 2 ≤ l') : gq t j l t' j' l' = 0 := by
  cases t <;> cases t' <;> simp only [gq] <;> split_ifs <;> omega

lemma Uf_far {ε x y : ℕ} (h : y + 2 ≤ x ∨ x + 2 ≤ y) : Uf ε x y = 0 := by
  unfold Uf; rw [if_neg (by omega), if_neg (by omega)]; simp

set_option maxHeartbeats 1000000 in
/-- **The block-unitriangular matrix of the Lissajous grid quiver is `U_{c+1} ⊗ U_0`.** -/
theorem grid_arith (c : ℕ) (t t' : Bool) (j l j' l' : ℕ) (hl : 1 ≤ l) (hl' : 1 ≤ l')
    (ht : t = true ↔ (j + l + c) % 2 = 1) (ht' : t' = true ↔ (j' + l' + c) % 2 = 1) :
    (if j = j' ∧ l = l' then 1 else if blkG t l < blkG t' l' then -gq t j l t' j' l' else 0) =
      Uf (c + 1) j j' * Uf 0 (l - 1) (l' - 1) := by
  rcases near_cases j j' with rfl | rfl | rfl | hj
  rotate_left 3
  · rw [gq_far_j hj, Uf_far hj, if_neg (by omega)]; simp
  all_goals rcases near_cases l l' with rfl | rfl | rfl | hl2
  rotate_left 3
  · rw [gq_far_l hl2, Uf_far (ε := 0) (by omega), if_neg (by omega)]; simp
  rotate_left 3
  · rw [gq_far_l hl2, Uf_far (ε := 0) (by omega), if_neg (by omega)]; simp
  rotate_left 3
  · rw [gq_far_l hl2, Uf_far (ε := 0) (by omega), if_neg (by omega)]; simp
  all_goals
    cases t <;> cases t' <;> simp only [Bool.false_eq_true, true_iff, false_iff] at ht ht' <;>
      simp only [gq, blkG, sgn, Uf, Src, Bool.false_eq_true, if_true, if_false, and_self, true_and, and_true, not_true_eq_false] <;> split_ifs <;> omega

end QuiverMutation.FPSTDec
