import Mathlib

/-!
# Hadamard's inequality

`hadamard_cols`: `|det A|² ≤ ∏ⱼ ∑ᵢ |A i j|²` for complex square matrices, via Gram–Schmidt
(`A = U R` with `R` unit upper triangular and `U` with orthogonal columns `uⱼ`, `‖uⱼ‖ ≤ ‖aⱼ‖`).
`hadamard_rows`: the same with rows.
-/

namespace SpecBounds

open Matrix InnerProductSpace

theorem hadamard_cols {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖A i j‖ ^ 2 := by
  classical
  set a : Fin m → EuclideanSpace ℂ (Fin m) := fun j => WithLp.toLp 2 (fun i => A i j) with ha
  set u := gramSchmidt ℂ a with hu
  set U : Matrix (Fin m) (Fin m) ℂ := fun i j => (u j).ofLp i with hU
  set R : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    if i = j then 1 else if i < j then inner ℂ (u i) (a j) / (‖u i‖ : ℂ) ^ 2 else 0 with hR
  have hA : A = U * R := by
    ext i j
    have h := congrArg (fun x : EuclideanSpace ℂ (Fin m) => x.ofLp i) (gramSchmidt_def'' ℂ a j)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' : A i j = (u j).ofLp i + ∑ x ∈ Finset.Iio j,
        inner ℂ (u x) (a j) / (‖u x‖ : ℂ) ^ 2 * (u x).ofLp i := h
    rw [h', Matrix.mul_apply]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [hR, if_pos rfl, mul_one, hU]
    rw [add_comm]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (· < j)]
    have h1 : ∑ x ∈ (Finset.univ.erase j).filter (· < j),
        (u x).ofLp i * (if x = j then 1 else if x < j then inner ℂ (u x) (a j) / (‖u x‖ : ℂ) ^ 2 else 0) =
        ∑ x ∈ Finset.Iio j, inner ℂ (u x) (a j) / (‖u x‖ : ℂ) ^ 2 * (u x).ofLp i := by
      apply Finset.sum_congr
      · ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      · intro x hx
        have hx' := Finset.mem_Iio.mp hx
        rw [if_neg (ne_of_lt hx'), if_pos hx', mul_comm]
    have h2 : ∑ x ∈ (Finset.univ.erase j).filter (fun x => ¬ x < j),
        (u x).ofLp i * (if x = j then 1 else if x < j then inner ℂ (u x) (a j) / (‖u x‖ : ℂ) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase] at hx
      rw [if_neg hx.1.1, if_neg hx.2, mul_zero]
    rw [h1, h2, add_zero]
  have hRdet : R.det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · simp [hR]
    · intro i j hij
      simp only [id] at hij
      simp only [hR, if_neg (ne_of_gt hij), if_neg (not_lt.mpr hij.le)]
  have hdet : A.det = U.det := by rw [hA, det_mul, hRdet, mul_one]
  have hUU : Uᴴ * U = Matrix.diagonal (fun j => ((‖u j‖ : ℝ) : ℂ) ^ 2) := by
    ext j k
    rw [Matrix.mul_apply]
    have hin : ∑ x, Uᴴ j x * U x k = inner ℂ (u j) (u k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [hU, conjTranspose_apply, dotProduct]
      apply Finset.sum_congr rfl; intro x _; rw [Pi.star_apply, mul_comm]
    rw [hin]
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.diagonal_apply_eq, inner_self_eq_norm_sq_to_K]
      simp
    · rw [Matrix.diagonal_apply_ne _ hjk, gramSchmidt_orthogonal ℂ a hjk]
  have hnorm : ‖U.det‖ ^ 2 = ∏ j, ‖u j‖ ^ 2 := by
    have h1 := congrArg Matrix.det hUU
    rw [det_mul, det_conjTranspose, det_diagonal] at h1
    have h2 : star U.det * U.det = ((‖U.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [h2] at h1
    exact_mod_cast h1
  have hle : ∀ j, ‖u j‖ ^ 2 ≤ ∑ i, ‖A i j‖ ^ 2 := by
    intro j
    have hdecomp := gramSchmidt_def'' ℂ a j
    set w := ∑ i ∈ Finset.Iio j, (inner ℂ (u i) (a j) / (‖u i‖ : ℂ) ^ 2) • u i with hw
    have horth : inner ℂ (u j) w = 0 := by
      rw [hw, inner_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [inner_smul_right, gramSchmidt_orthogonal ℂ a (ne_of_gt (Finset.mem_Iio.mp hi)), mul_zero]
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u j) w horth
    have haj : ‖a j‖ ^ 2 = ∑ i, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hsq : ‖a j‖ ^ 2 = ‖u j‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [show a j = u j + w from hdecomp, sq, sq, sq]; exact hp
    rw [← haj, hsq]
    nlinarith [sq_nonneg ‖w‖]
  rw [hdet, hnorm]
  exact Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => hle j)

theorem hadamard_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖A i j‖ ^ 2 := by
  have := hadamard_cols Aᵀ
  rwa [det_transpose] at this

end SpecBounds
