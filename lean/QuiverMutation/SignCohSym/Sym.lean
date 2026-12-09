import QuiverMutation.SignCoh.MIW
import QuiverMutation.NZ

/-!
# Skew-symmetrizable exchange matrices

* `IsSymz d B`: `d` is a symmetrizer of `B`: positive integers with `d_i b_ij = -d_j b_ji`.
* `Om d B = D B`: the skew-symmetric integer form `ω(e_i, e_j) = d_i b_ij` of the seed (P3 §1). The group model of
  `SignCoh/` (built for an arbitrary integer skew matrix) is used with the matrix `Om d B`.
* `Om_mutate`: `D μ_k(B) = Fᵀ (D B) F` for `F = 1 + rowE s k B` (`s = ±1`), i.e. the form in the mutated basis
  `e'_k = -e_k`, `e'_i = e_i + [s b_ki]_+ e_k` is `D μ_k(B)`; the symmetrizer is unchanged.
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh Matrix

variable {n : ℕ}

/-- The skew form `D B`: `ω(e_i, e_j) = d_i b_ij`. -/
def Om (d : Fin n → ℤ) (B : Mat n) : Mat n := fun i j => d i * B i j

/-- `d` is a (positive) symmetrizer of `B`: `d_i > 0` and `d_i b_ij = -d_j b_ji`. -/
def IsSymz (d : Fin n → ℤ) (B : Mat n) : Prop := (∀ i, 0 < d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)

variable {d : Fin n → ℤ} {B : Mat n}

lemma Om_apply (d : Fin n → ℤ) (B : Mat n) (i j : Fin n) : Om d B i j = d i * B i j := rfl

lemma IsSymz.pos (h : IsSymz d B) (i : Fin n) : 0 < d i := h.1 i

lemma IsSymz.skew (h : IsSymz d B) : IsSkew (Om d B) := fun i j => by
  simp only [Om]; rw [h.2 j i]

lemma IsSymz.diag (h : IsSymz d B) (k : Fin n) : B k k = 0 := by
  have h1 := h.2 k k
  have h2 := h.pos k
  have : d k * B k k = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · omega
  · exact h3

lemma isSymz_of_skew (hd : ∀ i, 0 < d i) (h : IsSkew (Om d B)) : IsSymz d B :=
  ⟨hd, fun i j => by have := h i j; simp only [Om] at this; linarith⟩

lemma isSkew_iff_isSymz_one : IsSkew B ↔ IsSymz (fun _ => 1) B := by
  constructor
  · intro h; exact ⟨fun _ => one_pos, fun i j => by simp [h i j]⟩
  · intro h i j; have := h.2 j i; simpa using this

lemma Om_one (B : Mat n) : Om (fun _ => 1) B = B := by ext i j; simp [Om]

lemma mul_pos_eq {c : ℤ} (hc : 0 < c) (x : ℤ) : c * pos x = pos (c * x) := by
  unfold pos
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_left (by positivity)]
  · rw [max_eq_right hx, max_eq_right (by nlinarith), mul_zero]

/-- `D μ_k(B) = Fᵀ (D B) F` with `F = 1 + rowE s k B`. -/
theorem Om_mutate (h : IsSymz d B) (k : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Om d (mutate k B) = (1 + rowE s k B)ᵀ * Om d B * (1 + rowE s k B) := by
  have hkk : Om d B k k = 0 := by simp [Om, h.diag k]
  have hBkk := h.diag k
  have expand : (1 + rowE s k B)ᵀ * Om d B * (1 + rowE s k B) =
      Om d B + (rowE s k B)ᵀ * Om d B + Om d B * rowE s k B + (rowE s k B)ᵀ * Om d B * rowE s k B := by
    simp only [transpose_add, transpose_one, add_mul, mul_add, one_mul, mul_one]
    abel
  rw [expand]
  ext i j
  simp only [add_apply, transpose_rowE_mul_apply, mul_rowE_apply, mul_assoc]
  rw [hkk]
  simp only [rowE, if_true, mul_zero, zero_mul, add_zero, mutate, Om]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hBkk]
  · subst hi; simp [hj, hBkk]; ring
  · subst hj; simp [hi, hBkk]; ring
  · have h1 : ¬ (i = k ∨ j = k) := by tauto
    rw [if_neg h1, if_neg hi, if_neg hj]
    -- `d_k [s b_ki]_+ = d_i [-s b_ik]_+`
    have e1 : pos (s * B k i) * (d k * B k j) = d i * (pos (-(s * B i k)) * B k j) := by
      have : d k * pos (s * B k i) = d i * pos (-(s * B i k)) := by
        rw [mul_pos_eq (h.pos k), mul_pos_eq (h.pos i)]
        congr 1
        have := h.2 i k
        rcases hs with rfl | rfl <;> linarith
      linear_combination (B k j) * this
    rw [e1]
    have := pos_identity s (B i k) (B k j) hs
    linear_combination (-(d i)) * this

lemma Fmat_eq (k : Fin n) (B : Mat n) : Tang.Fmat k B = 1 + rowE 1 k B := by
  ext i j
  simp [Tang.Fmat, Tang.rowE, rowE]

theorem Om_mutate_Fmat (h : IsSymz d B) (k : Fin n) :
    Om d (mutate k B) = (Tang.Fmat k B)ᵀ * Om d B * Tang.Fmat k B := by
  rw [Fmat_eq]; exact Om_mutate h k (Or.inl rfl)

lemma isSkew_iff_transpose (M : Mat n) : IsSkew M ↔ Mᵀ = -M := by
  constructor
  · intro h; ext i j; simp [h i j]
  · intro h i j; have := congrFun (congrFun h i) j; simpa using this

lemma IsSymz.mutate (h : IsSymz d B) (k : Fin n) : IsSymz d (mutate k B) := by
  refine isSymz_of_skew h.1 ?_
  rw [Om_mutate_Fmat h k, isSkew_iff_transpose]
  have hs := (isSkew_iff_transpose _).1 h.skew
  rw [transpose_mul, transpose_mul, transpose_transpose, hs]
  simp [Matrix.mul_assoc]

lemma IsSymz.mutateSeq (h : IsSymz d B) (ks : List (Fin n)) : IsSymz d (mutateSeq ks B) := by
  induction ks generalizing B with
  | nil => exact h
  | cons k ks ih => exact ih (h.mutate k)

lemma IsSymz.neg (h : IsSymz d B) : IsSymz d (-B) :=
  ⟨h.1, fun i j => by simp only [Matrix.neg_apply]; linarith [h.2 i j]⟩

end QuiverMutation.SignCohSym
