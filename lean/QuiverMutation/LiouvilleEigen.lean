import QuiverMutation.Liouville

/-!
# Liouville bounds for eigenvalues of integer matrices

Every lower bound in writeup §6.5 is a Liouville bound for an algebraic integer. Here every such
number is realized as an *eigenvalue of an explicit integer matrix* `N`: its conjugates are among
the eigenvalues of `N`, which are bounded by the absolute row sums of `N`. So a nonzero eigenvalue
`ξ` satisfies `|ξ| ≥ X^{1-m}` when `X ≥ 1` bounds the row sums and `N` is `m × m`.

For instance `ρ² - λλ̄` (Lemma `lower`(b)) is an eigenvalue of the Kronecker matrix
`c² ⊗ 1 ⊗ 1 - 1 ⊗ c ⊗ c`.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every complex eigenvalue of an integer matrix is bounded by its absolute row sums. -/
theorem eigenvalue_norm_le (N : Matrix ι ι ℤ) {X : ℝ} (hX : ∀ i, ∑ j, (|N i j| : ℝ) ≤ X) {z : ℂ}
    (hz : z ∈ (N.charpoly.map (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ X := by
  set NC : Matrix ι ι ℂ := N.map (algebraMap ℤ ℂ)
  have hroot : NC.charpoly.IsRoot z := by
    rw [Matrix.charpoly_map]; exact (mem_roots'.1 hz).2
  rw [IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  have hcv : NC *ᵥ v = z • v := by
    rw [sub_mulVec] at hv
    have : (scalar ι z) *ᵥ v = z • v := by ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
    rw [this] at hv
    exact (sub_eq_zero.1 hv).symm
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    exact hv0 (funext fun i => (h.false i).elim)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) hne
  have hvi : 0 < ‖v i‖ := by
    rcases (norm_nonneg (v i)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0; funext j
      have := hi j (Finset.mem_univ _); rw [← h] at this
      exact norm_le_zero_iff.1 this
  have key : ‖z‖ * ‖v i‖ ≤ X * ‖v i‖ := by
    have e := congrFun hcv i
    rw [Pi.smul_apply, smul_eq_mul] at e
    rw [← norm_mul, ← e]
    simp only [mulVec, dotProduct, NC, Matrix.map_apply]
    calc ‖∑ j, (algebraMap ℤ ℂ) (N i j) * v j‖ ≤ ∑ j, ‖(algebraMap ℤ ℂ) (N i j) * v j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j, (|N i j| : ℝ) * ‖v i‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          have : ‖(algebraMap ℤ ℂ) (N i j)‖ = (|N i j| : ℝ) := by simp [Complex.norm_intCast]
          rw [this]
          exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (by positivity)
      _ = (∑ j, (|N i j| : ℝ)) * ‖v i‖ := by rw [Finset.sum_mul]
      _ ≤ X * ‖v i‖ := mul_le_mul_of_nonneg_right (hX i) (norm_nonneg _)
  exact le_of_mul_le_mul_right key hvi

/-- **Liouville for eigenvalues**: a nonzero complex eigenvalue `ξ` of an integer `m × m` matrix
whose absolute row sums are at most `X ≥ 1` satisfies `|ξ| X^{m-1} ≥ 1`. -/
theorem liouville_eigen (N : Matrix ι ι ℤ) {X : ℝ} (hX1 : 1 ≤ X)
    (hX : ∀ i, ∑ j, (|N i j| : ℝ) ≤ X) {ξ : ℂ} (h0 : ξ ≠ 0) {v : ι → ℂ} (hv0 : v ≠ 0)
    (hv : N.map (algebraMap ℤ ℂ) *ᵥ v = ξ • v) : 1 ≤ ‖ξ‖ * X ^ (Fintype.card ι - 1) := by
  have hroot : aeval ξ N.charpoly = 0 := by
    have h1 : aeval ξ N.charpoly = eval ξ ((N.map (algebraMap ℤ ℂ)).charpoly) := by
      rw [Matrix.charpoly_map, eval_map_algebraMap]
    rw [h1, Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec, hv]
    ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
  have := liouville_of_root h0 (Matrix.charpoly_monic N) hroot hX1
    (fun z hz => eigenvalue_norm_le N hX hz)
  rwa [Matrix.charpoly_natDegree_eq_dim] at this

/-- Real version: a nonzero real eigenvalue with a real eigenvector. -/
theorem liouville_eigen_real (N : Matrix ι ι ℤ) {X : ℝ} (hX1 : 1 ≤ X)
    (hX : ∀ i, ∑ j, (|N i j| : ℝ) ≤ X) {ξ : ℝ} (h0 : ξ ≠ 0) {v : ι → ℝ} (hv0 : v ≠ 0)
    (hv : N.map (algebraMap ℤ ℝ) *ᵥ v = ξ • v) : 1 ≤ |ξ| * X ^ (Fintype.card ι - 1) := by
  have h := liouville_eigen N hX1 hX (ξ := (ξ : ℂ)) (by exact_mod_cast h0)
    (v := fun i => (v i : ℂ)) (by
      intro h; apply hv0; funext i; have := congrFun h i; simpa using this)
    (by
      ext i
      have := congrFun hv i
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      have := congrArg (fun x : ℝ => (x : ℂ)) this
      push_cast at this
      simpa using this)
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

end QuiverMutation
