import Mathlib

/-!
# The adjugate of the characteristic matrix

For a square matrix `A` of size `N` with characteristic polynomial `p = ∑ p_k X^k`,

  `adj (X·I − A) = ∑_{k < N} X^k · B_k`,   `B_k = ∑_{l < N - k} p_{l+k+1} • A^l`.

* `adjCoeff A k` is `B_k` (it is `0` for `k ≥ N`).
* `coeff_adjugate_charmatrix`: `(adjugate (charmatrix A) i j).coeff k = adjCoeff A k i j` for all
  `k`; `matPolyEquiv_adjugate_charmatrix` is the same statement in `(Matrix n n R)[X]`.
* `adjCoeff_rec`: `B_k = A * B_{k+1} + p_{k+1} • 1` (for all `k`), and `adjCoeff_last`:
  `B_{N-1} = 1`. These give the usual computation of the `B_k` by `N - 1` matrix products.

The proof: `(X - C A) * ∑ X^k B_k = p(X) • 1` coefficientwise, using `adjCoeff_rec` and
Cayley–Hamilton (`aeval_self_charpoly`) for the constant coefficient; then `p` is monic, so it
can be cancelled against `charmatrix A * adjugate (charmatrix A) = p • 1`.
-/

namespace QuiverMutation.LinAlg

open Matrix Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `B_k = ∑_{l < N - k} p_{l+k+1} • A^l`, the coefficient of `X^k` in `adj (X·I − A)`. -/
noncomputable def adjCoeff (A : Matrix m m R) (k : ℕ) : Matrix m m R :=
  ∑ l ∈ Finset.range (Fintype.card m - k), A.charpoly.coeff (l + k + 1) • A ^ l

/-- `∑_{k < N} X^k B_k` as a polynomial with matrix coefficients. -/
noncomputable def adjPoly (A : Matrix m m R) : (Matrix m m R)[X] :=
  ∑ k ∈ Finset.range (Fintype.card m), monomial k (adjCoeff A k)

omit [Nontrivial R] in
lemma adjCoeff_eq_zero (A : Matrix m m R) {k : ℕ} (hk : Fintype.card m ≤ k) :
    adjCoeff A k = 0 := by
  simp [adjCoeff, Nat.sub_eq_zero_of_le hk]

omit [Nontrivial R] in
lemma coeff_adjPoly (A : Matrix m m R) (k : ℕ) : (adjPoly A).coeff k = adjCoeff A k := by
  simp only [adjPoly, finset_sum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (Fintype.card m)) k (fun j => adjCoeff A j)]
  split_ifs with h
  · rfl
  · rw [adjCoeff_eq_zero A (by simpa using h)]

lemma charpoly_coeff_eq_zero (A : Matrix m m R) {k : ℕ} (hk : Fintype.card m < k) :
    A.charpoly.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim])

lemma charpoly_coeff_card (A : Matrix m m R) : A.charpoly.coeff (Fintype.card m) = 1 := by
  have := (charpoly_monic A).coeff_natDegree
  rwa [charpoly_natDegree_eq_dim] at this

/-- `B_k = A * B_{k+1} + p_{k+1} • 1`. -/
theorem adjCoeff_rec (A : Matrix m m R) (k : ℕ) :
    adjCoeff A k = A * adjCoeff A (k + 1) + A.charpoly.coeff (k + 1) • (1 : Matrix m m R) := by
  by_cases hk : k < Fintype.card m
  · have hN : Fintype.card m - k = (Fintype.card m - (k + 1)) + 1 := by omega
    rw [adjCoeff, hN, Finset.sum_range_succ', adjCoeff, Finset.mul_sum]
    simp only [pow_zero, mul_smul_comm, ← pow_succ']
    have e : ∀ l, l + 1 + k + 1 = l + (k + 1) + 1 := fun l => by ring
    simp only [e, zero_add]
  · rw [adjCoeff_eq_zero A (by omega), adjCoeff_eq_zero A (by omega),
      charpoly_coeff_eq_zero A (by omega)]
    simp

/-- `B_{N-1} = 1`. -/
theorem adjCoeff_last (A : Matrix m m R) (h : 1 ≤ Fintype.card m) :
    adjCoeff A (Fintype.card m - 1) = 1 := by
  have hN : Fintype.card m - (Fintype.card m - 1) = 1 := by omega
  rw [adjCoeff, hN, Finset.sum_range_one, pow_zero, zero_add, Nat.sub_add_cancel h,
    charpoly_coeff_card, one_smul]

/-- Cayley–Hamilton, in the form `∑_{l < N} p_{l+1} A^{l+1} = - p_0 • 1`. -/
lemma cayley_hamilton_shift (A : Matrix m m R) :
    A * adjCoeff A 0 = -(A.charpoly.coeff 0 • (1 : Matrix m m R)) := by
  have h := aeval_self_charpoly A
  rw [aeval_eq_sum_range, charpoly_natDegree_eq_dim, Finset.sum_range_succ'] at h
  rw [adjCoeff, Nat.sub_zero, Finset.mul_sum]
  simp only [mul_smul_comm, ← pow_succ', add_zero]
  simp only [pow_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `(X - C A) * ∑ X^k B_k = p(X)`, in `(Matrix m m R)[X]`. -/
lemma X_sub_C_mul_adjPoly (A : Matrix m m R) :
    (X - C A) * adjPoly A = A.charpoly.map (algebraMap R (Matrix m m R)) := by
  ext1 k
  rw [coeff_map, Algebra.algebraMap_eq_smul_one, sub_mul, coeff_sub, coeff_C_mul]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, coeff_adjPoly, cayley_hamilton_shift, zero_sub, neg_neg]
  | succ k =>
    rw [coeff_X_mul, coeff_adjPoly, coeff_adjPoly, adjCoeff_rec A k]
    abel

lemma charmatrix_mul_adjPoly (A : Matrix m m R) :
    charmatrix A * matPolyEquiv.symm (adjPoly A) = A.charpoly • (1 : Matrix m m R[X]) := by
  apply matPolyEquiv.injective
  rw [map_mul, matPolyEquiv_charmatrix, AlgEquiv.apply_symm_apply, matPolyEquiv_smul_one,
    X_sub_C_mul_adjPoly]

/-- `adj (X·I − A) = ∑_{k < N} X^k B_k`, in `(Matrix m m R)[X]`. -/
theorem matPolyEquiv_adjugate_charmatrix (A : Matrix m m R) :
    matPolyEquiv (adjugate (charmatrix A)) = adjPoly A := by
  rw [← AlgEquiv.apply_symm_apply matPolyEquiv (adjPoly A)]
  congr 1
  set P := matPolyEquiv.symm (adjPoly A)
  have h1 := charmatrix_mul_adjPoly A
  have h2 : charmatrix A * adjugate (charmatrix A) = A.charpoly • (1 : Matrix m m R[X]) :=
    mul_adjugate _
  have h3 : A.charpoly • (adjugate (charmatrix A) - P) = 0 := by
    have : adjugate (charmatrix A) * (charmatrix A * (adjugate (charmatrix A) - P)) = 0 := by
      rw [mul_sub, h1, h2, sub_self, mul_zero]
    rwa [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, Matrix.one_mul] at this
  rw [← sub_eq_zero]
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h3 i) j
  simp only [smul_apply, smul_eq_mul, zero_apply] at this
  simpa using (charpoly_monic A).mul_right_eq_zero_iff.mp this

/-- `adj (X·I − A) = ∑_{k < N} X^k B_k`, entrywise and coefficientwise. -/
theorem coeff_adjugate_charmatrix (A : Matrix m m R) (i j : m) (k : ℕ) :
    (adjugate (charmatrix A) i j).coeff k = adjCoeff A k i j := by
  rw [← matPolyEquiv_coeff_apply, matPolyEquiv_adjugate_charmatrix, coeff_adjPoly]

/-- The same, as a sum of monomials. -/
theorem adjugate_charmatrix_eq_sum (A : Matrix m m R) (i j : m) :
    adjugate (charmatrix A) i j =
      ∑ k ∈ Finset.range (Fintype.card m), monomial k (adjCoeff A k i j) := by
  have h := congrArg (fun P => matPolyEquiv.symm P i j) (matPolyEquiv_adjugate_charmatrix A)
  simp only [AlgEquiv.symm_apply_apply] at h
  rw [h]
  ext1 k
  rw [← matPolyEquiv_coeff_apply, AlgEquiv.apply_symm_apply, coeff_adjPoly, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (Fintype.card m)) k (fun j' => adjCoeff A j' i j)]
  split_ifs with h
  · rfl
  · rw [adjCoeff_eq_zero A (by simpa using h)]; rfl

end QuiverMutation.LinAlg
