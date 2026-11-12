import QuiverMutation.LiouvillePoly

/-!
# Bounds for weighted adjugate sums `Σ W_ij adj(zI - M)_ij`

For an integer matrix `M` and integer weights `W`, `z ↦ Σ W_ij adj(zI - M)_ij` is an integer
polynomial. At complex `z` with `‖z‖ + max|M_ij| ≤ c` (`c ≥ 1`) it is bounded by
`(Σ|W_ij|) n! cⁿ`; at an eigenvalue `ρ` of `M` where it does not vanish, Liouville (via
`liouville_poly`) gives a lower bound.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-- The integer polynomial `Σ W_ij adj(XI - M)_ij`. -/
noncomputable def adjPoly (M W : Matrix (Fin n) (Fin n) ℤ) : ℤ[X] :=
  ∑ i, ∑ j, C (W i j) * adjugate (charmatrix M) i j

/-- The weighted adjugate sum at a complex point. -/
noncomputable def adjVal (M W : Matrix (Fin n) (Fin n) ℤ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, (W i j : ℂ) * adjugate (scalar (Fin n) z - M.map (algebraMap ℤ ℂ)) i j

lemma charmatrix_map_eval (M : Matrix (Fin n) (Fin n) ℤ) (z : ℂ) :
    (charmatrix M).map (eval₂RingHom (algebraMap ℤ ℂ) z) = scalar (Fin n) z - M.map (algebraMap ℤ ℂ) := by
  ext i j
  rw [Matrix.map_apply, charmatrix_apply, map_sub, coe_eval₂RingHom, eval₂_C, sub_apply,
    Matrix.scalar_apply, Matrix.map_apply]
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq, diagonal_apply_eq, eval₂_X]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h, eval₂_zero]

lemma eval_adjPoly (M W : Matrix (Fin n) (Fin n) ℤ) (z : ℂ) :
    eval z ((adjPoly M W).map (algebraMap ℤ ℂ)) = adjVal M W z := by
  rw [eval_map, ← coe_eval₂RingHom]
  simp only [adjPoly, map_sum, map_mul, coe_eval₂RingHom, eval₂_C, adjVal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := RingHom.map_adjugate (eval₂RingHom (algebraMap ℤ ℂ) z) (charmatrix M)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charmatrix_map_eval] at this
  rw [← this]; rfl

/-- At a real point the weighted adjugate sum is real. -/
lemma adjVal_ofReal (M W : Matrix (Fin n) (Fin n) ℤ) (ρ : ℝ) :
    adjVal M W ρ = ((∑ i, ∑ j, (W i j : ℝ) *
      adjugate (scalar (Fin n) ρ - M.map (algebraMap ℤ ℝ)) i j : ℝ) : ℂ) := by
  have h : (scalar (Fin n) ρ - M.map (algebraMap ℤ ℝ)).map Complex.ofRealHom =
      scalar (Fin n) (ρ : ℂ) - M.map (algebraMap ℤ ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, diagonal_apply_ne _ hij]
  have := RingHom.map_adjugate Complex.ofRealHom (scalar (Fin n) ρ - M.map (algebraMap ℤ ℝ))
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, h] at this
  simp only [adjVal, ← this]
  push_cast
  simp [Matrix.map_apply]

/-- Norm bound for the weighted adjugate sum. -/
lemma norm_adjVal_le (M W : Matrix (Fin n) (Fin n) ℤ) {z : ℂ} {A c : ℝ} (hc : 1 ≤ c)
    (hA : ∀ i j, (|M i j| : ℝ) ≤ A) (hz : ‖z‖ + A ≤ c) :
    ‖adjVal M W z‖ ≤ (∑ i, ∑ j, (|W i j| : ℝ)) * (n.factorial * c ^ n) := by
  have hent : ∀ i j, ‖(scalar (Fin n) z - M.map (algebraMap ℤ ℂ)) i j‖ ≤ c := by
    intro i j
    have hA' := hA i j
    by_cases h : i = j
    · subst h
      simp only [sub_apply, Matrix.scalar_apply, diagonal_apply_eq, Matrix.map_apply]
      calc ‖z - (algebraMap ℤ ℂ) (M i i)‖ ≤ ‖z‖ + ‖(algebraMap ℤ ℂ) (M i i)‖ := norm_sub_le _ _
        _ ≤ ‖z‖ + A := by simp [Complex.norm_intCast]; linarith
        _ ≤ c := hz
    · simp only [sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ h, Matrix.map_apply,
        zero_sub, norm_neg]
      simp [Complex.norm_intCast]
      linarith [norm_nonneg z]
  unfold adjVal
  calc ‖∑ i, ∑ j, (W i j : ℂ) * adjugate (scalar (Fin n) z - M.map (algebraMap ℤ ℂ)) i j‖
      ≤ ∑ i, ∑ j, ‖(W i j : ℂ) * adjugate (scalar (Fin n) z - M.map (algebraMap ℤ ℂ)) i j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (|W i j| : ℝ) * (n.factorial * c ^ n) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_left (norm_adjugate_le hc hent i j) (by positivity)
    _ = (∑ i, ∑ j, (|W i j| : ℝ)) * (n.factorial * c ^ n) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

/-- **Liouville lower bound** for a nonvanishing weighted adjugate sum at an eigenvalue. -/
theorem adjVal_lower (M W : Matrix (Fin n) (Fin n) ℤ) {ρ : ℂ}
    (hρ : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot ρ) (h0 : adjVal M W ρ ≠ 0) {Λ A : ℝ}
    (hΛ : ∀ l : ℂ, (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ Λ) (hA0 : 0 ≤ A)
    (hA : ∀ i j, (|M i j| : ℝ) ≤ A) :
    1 ≤ ‖adjVal M W ρ‖ * (max 1 ((∑ i, ∑ j, (|W i j| : ℝ)) *
      (n.factorial * (Λ + A + 1) ^ n))) ^ (n - 1) := by
  have hΛ0 : 0 ≤ Λ := le_trans (norm_nonneg _) (hΛ ρ hρ)
  have h := liouville_poly M (adjPoly M W) hρ (by rwa [eval_adjPoly]) (le_max_left _ _)
    (fun l hl => by
      rw [eval_adjPoly]
      exact (norm_adjVal_le M W (c := Λ + A + 1) (by linarith) hA
        (by linarith [hΛ l hl])).trans (le_max_right _ _))
  rwa [eval_adjPoly] at h

end QuiverMutation
