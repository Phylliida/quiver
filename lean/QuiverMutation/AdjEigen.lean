import QuiverMutation.LiouvillePoly
import QuiverMutation.DominantLimit

/-!
# The adjugate at a simple eigenvalue

For a real matrix `M` with a simple eigenvalue `ρ`, right eigenvector `y` and left eigenvector `ℓ`
with `ℓ·y ≠ 0`,
`adj(ρI - M) = (χ'_M(ρ) / (ℓ·y)) · y ℓᵀ`.
Proof: the columns of `adj(ρI - M)` lie in `ker(ρI - M) = ℝy` and its rows in the left kernel
`ℝℓ`; the scalar comes from differentiating `(XI - M) adj(XI - M) = χ_M(X) I` at `X = ρ` and
sandwiching with `ℓ` and `y`.

This expresses all normalization-free spectral quantities of writeup §6.5 as quotients of values of
integer polynomials at `ρ`, to which `liouville_poly` applies.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-- Entrywise derivative of a polynomial matrix. -/
noncomputable def matDeriv (A : Matrix (Fin n) (Fin n) ℝ[X]) : Matrix (Fin n) (Fin n) ℝ[X] :=
  A.map derivative

lemma matDeriv_mul (A B : Matrix (Fin n) (Fin n) ℝ[X]) :
    matDeriv (A * B) = matDeriv A * B + A * matDeriv B := by
  ext i j
  simp only [matDeriv, Matrix.map_apply, mul_apply, add_apply, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

lemma matDeriv_charmatrix (M : Matrix (Fin n) (Fin n) ℝ) : matDeriv (charmatrix M) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [matDeriv]
  · simp [matDeriv, charmatrix_apply_ne _ _ _ h, one_apply_ne h]

lemma matDeriv_smul_one (p : ℝ[X]) :
    matDeriv (p • (1 : Matrix (Fin n) (Fin n) ℝ[X])) = derivative p • 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [matDeriv]
  · simp [matDeriv, one_apply_ne h]

lemma eval_charmatrix (M : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    (charmatrix M).map (eval ρ) = scalar (Fin n) ρ - M := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.scalar_apply]
  · simp [charmatrix_apply_ne _ _ _ h, Matrix.scalar_apply, diagonal_apply_ne _ h]

/-- **The derivative identity**: `adj(ρI - M) + (ρI - M) E = χ'_M(ρ) I` for some matrix `E`. -/
lemma adjugate_add_mul_eq (M : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, adjugate (scalar (Fin n) ρ - M) + (scalar (Fin n) ρ - M) * E =
      eval ρ (derivative M.charpoly) • 1 := by
  have h := congrArg matDeriv (mul_adjugate (charmatrix M))
  rw [matDeriv_mul, matDeriv_charmatrix, Matrix.one_mul, ← Matrix.charpoly, matDeriv_smul_one] at h
  have h2 := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ[X] => A.map (eval ρ)) h
  simp only at h2
  refine ⟨(matDeriv (adjugate (charmatrix M))).map (eval ρ), ?_⟩
  have e1 : (adjugate (charmatrix M)).map (eval ρ) = adjugate (scalar (Fin n) ρ - M) := by
    rw [← eval_charmatrix]
    have := RingHom.map_adjugate (evalRingHom ρ) (charmatrix M)
    simpa [RingHom.mapMatrix_apply] using this
  have e2 : ∀ A B : Matrix (Fin n) (Fin n) ℝ[X], (A * B).map (eval ρ) = A.map (eval ρ) * B.map (eval ρ) :=
    fun A B => (RingHom.mapMatrix (evalRingHom ρ)).map_mul A B
  rw [Matrix.map_add, e2, e1, eval_charmatrix] at h2
  · rw [h2]; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [one_apply_ne hij]
  · intro a b; exact eval_add

lemma scalar_mulVec' (ρ : ℝ) (v : Fin n → ℝ) : scalar (Fin n) ρ *ᵥ v = ρ • v := by
  ext i; simp [Matrix.scalar_apply, mulVec_diagonal]

/-- **The adjugate at a simple eigenvalue is `(χ'(ρ)/(ℓ·y)) y ℓᵀ`.** -/
theorem adjugate_simple_eig (M : Matrix (Fin n) (Fin n) ℝ) {ρ : ℝ}
    (hsimple : M.charpoly.rootMultiplicity ρ = 1) {y ℓ : Fin n → ℝ}
    (hy : M *ᵥ y = ρ • y) (hy0 : y ≠ 0) (hℓ : Mᵀ *ᵥ ℓ = ρ • ℓ) (hℓ0 : ℓ ≠ 0)
    (hℓy : ℓ ⬝ᵥ y ≠ 0) (i j : Fin n) :
    adjugate (scalar (Fin n) ρ - M) i j = eval ρ (derivative M.charpoly) / (ℓ ⬝ᵥ y) * y i * ℓ j := by
  set A := scalar (Fin n) ρ - M
  have hdet : A.det = 0 := by
    have : eval ρ M.charpoly = 0 := by
      have hr : M.charpoly.IsRoot ρ := by
        by_contra h; rw [rootMultiplicity_eq_zero h] at hsimple; exact zero_ne_one hsimple
      exact hr
    rwa [Matrix.eval_charpoly] at this
  have hsimpleT : Mᵀ.charpoly.rootMultiplicity ρ = 1 := by rwa [Matrix.charpoly_transpose]
  -- columns are multiples of `y`
  have hcol : ∀ j, ∃ a : ℝ, (fun i => adjugate A i j) = a • y := by
    intro j
    have hAadj : A * adjugate A = 0 := by rw [mul_adjugate, hdet, zero_smul]
    have h0 : A *ᵥ (fun i => adjugate A i j) = 0 := by
      rw [show (fun i => adjugate A i j) = adjugate A *ᵥ Pi.single j 1 by
        ext i; simp [mulVec_single], mulVec_mulVec, hAadj, zero_mulVec]
    have hv : M *ᵥ (fun i => adjugate A i j) = ρ • (fun i => adjugate A i j) := by
      rw [show A = scalar (Fin n) ρ - M from rfl, sub_mulVec, scalar_mulVec', sub_eq_zero] at h0
      exact h0.symm
    exact eq_smul_of_eigvec hsimple hy hy0 hv
  -- rows are multiples of `ℓ`
  have hrow : ∀ i, ∃ b : ℝ, (fun j => adjugate A i j) = b • ℓ := by
    intro i
    have hadjA : Aᵀ * (adjugate A)ᵀ = 0 := by
      rw [← transpose_mul, adjugate_mul, hdet, zero_smul, transpose_zero]
    have h0 : Aᵀ *ᵥ (fun j => adjugate A i j) = 0 := by
      rw [show (fun j => adjugate A i j) = (adjugate A)ᵀ *ᵥ Pi.single i 1 by
        ext j; simp [mulVec_single], mulVec_mulVec, hadjA, zero_mulVec]
    have hv : Mᵀ *ᵥ (fun j => adjugate A i j) = ρ • (fun j => adjugate A i j) := by
      rw [show Aᵀ = scalar (Fin n) ρ - Mᵀ by simp [A, transpose_sub], sub_mulVec, scalar_mulVec',
        sub_eq_zero] at h0
      exact h0.symm
    exact eq_smul_of_eigvec hsimpleT hℓ hℓ0 hv
  choose a ha using hcol
  choose b hb using hrow
  have hab : ∀ i j, a j * y i = b i * ℓ j := by
    intro i j
    have h1 := congrFun (ha j) i
    have h2 := congrFun (hb i) j
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [← h1, ← h2]
  -- `b = t y`
  obtain ⟨j0, hj0⟩ : ∃ j0, ℓ j0 ≠ 0 := by
    by_contra h; push Not at h; exact hℓ0 (funext h)
  set t := a j0 / ℓ j0
  have hbt : ∀ i, b i = t * y i := by
    intro i
    have h := hab i j0
    have : b i * ℓ j0 = (t * y i) * ℓ j0 := by
      simp only [t]; field_simp; linarith [h]
    exact mul_right_cancel₀ hj0 this
  have hadj : ∀ i j, adjugate A i j = t * y i * ℓ j := by
    intro i j
    have h2 := congrFun (hb i) j
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [h2, hbt]
  -- the scalar, from the derivative identity
  obtain ⟨E, hE⟩ := adjugate_add_mul_eq M ρ
  have hℓA : ℓ ᵥ* A = 0 := by
    ext j
    simp only [A, vecMul, dotProduct, sub_apply, scalar_apply, Pi.zero_apply]
    have := congrFun hℓ j
    simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [diagonal_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h2 : ∑ x, ℓ x * M x j = ρ * ℓ j := by
      rw [← this]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    linarith
  have key : ℓ ⬝ᵥ (adjugate A *ᵥ y) = eval ρ (derivative M.charpoly) * (ℓ ⬝ᵥ y) := by
    have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => ℓ ⬝ᵥ (X *ᵥ y)) hE
    simp only [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul] at this
    rw [← mulVec_mulVec, dotProduct_mulVec ℓ A, hℓA, zero_dotProduct, add_zero] at this
    exact this
  have hval : ℓ ⬝ᵥ (adjugate A *ᵥ y) = t * (ℓ ⬝ᵥ y) * (ℓ ⬝ᵥ y) := by
    calc ℓ ⬝ᵥ (adjugate A *ᵥ y) = ∑ i, ∑ j, ℓ i * (t * y i * ℓ j * y j) := by
          simp only [dotProduct, mulVec, hadj, Finset.mul_sum]
      _ = t * (∑ i, ℓ i * y i) * (∑ j, ℓ j * y j) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have ht : t = eval ρ (derivative M.charpoly) / (ℓ ⬝ᵥ y) := by
    rw [hval] at key
    field_simp
    have := mul_right_cancel₀ hℓy key
    linarith
  rw [hadj, ht]

end QuiverMutation
