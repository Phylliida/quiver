import QuiverMutation.FPSTDec.PathDet
import QuiverMutation.FPSTDec.LemmaB

/-!
# `det (Xᵀ - t X)` for `X = U_p ⊗ U_q`: the Brieskorn polynomial

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §2.

Let `U_p = pathU p ε`, `U_q = pathU q ε'` (bipartite paths) and `X = U_p ⊗ₖ U_q`. Then
`det (Xᵀ - t X) · (1 - t^{p+1})(1 - t^{q+1}) = (1 - t^L)^d (1 - t)`, `L = lcm (p+1) (q+1)`, `d = gcd`
(**`isBrieskorn_kronE`**). This is the graded Euler determinant of the Lissajous divide quivers (the
Thom–Sebastiani product structure of `x^a + y^b`).

Proof: `Xᵀ - tX = (U_pᵀ ⊗ U_qᵀ)(1 - (t H_p) ⊗ H_q)` with `H = (Uᵀ)⁻¹ U`; `H_q` is diagonalizable over `ℂ`
with the `q` distinct eigenvalues `-ξ^{l+1}` (`ξ` a primitive `(q+1)`-th root of unity; `det(1 - s H_q) =
Σ_{i ≤ q} (-s)^i`, `det_pencil`), which splits `det (1 - (tH_p) ⊗ H_q)` into `∏_l det (1 + t ξ^{l+1} H_p) =
∏_l Σ_{i ≤ p} (t ξ^{l+1})^i`; the product is evaluated with `∏_{i<n} (1 - η^i y) = 1 - y^n`.
-/

namespace QuiverMutation.FPSTDec

open Matrix Finset Polynomial
open scoped Kronecker

/-! ### Diagonalization with distinct eigenvalues -/

section diag

variable {K : Type*} [Field K] {q : ℕ}

/-- A matrix with `q` distinct eigenvalues `β` is diagonalizable: `H Q = Q diag β` with `Q` invertible. -/
theorem exists_diag (H : Matrix (Fin q) (Fin q) K) (β : Fin q → K) (hβ : Function.Injective β)
    (hroot : ∀ l, (β l • (1 : Matrix (Fin q) (Fin q) K) - H).det = 0) :
    ∃ Q : Matrix (Fin q) (Fin q) K, IsUnit Q.det ∧ H * Q = Q * diagonal β := by
  have hv : ∀ l, ∃ v : Fin q → K, v ≠ 0 ∧ (β l • (1 : Matrix (Fin q) (Fin q) K) - H) *ᵥ v = 0 :=
    fun l => exists_mulVec_eq_zero_iff.mpr (hroot l)
  choose v hv0 hv using hv
  have heig : ∀ l, H *ᵥ v l = β l • v l := by
    intro l
    have := hv l
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    exact this.symm
  let Q : Matrix (Fin q) (Fin q) K := Matrix.of fun i l => v l i
  have hli : LinearIndependent K v := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) β hβ v (fun l => ⟨?_, hv0 l⟩)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, heig l]
  refine ⟨Q, (Matrix.isUnit_iff_isUnit_det Q).mp (linearIndependent_cols_iff_isUnit.mp hli), ?_⟩
  ext i l
  rw [mul_diagonal]
  have := congrFun (heig l) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  simp only [mul_apply, Q, of_apply]
  rw [this, mul_comm]

end diag

/-! ### Conjugating one Kronecker factor to a diagonal matrix -/

theorem det_one_sub_kron {S : Type*} [CommRing S] {p q : ℕ} (M : Matrix (Fin p) (Fin p) S)
    (H Q : Matrix (Fin q) (Fin q) S) (β : Fin q → S) (hQ : IsUnit Q.det) (hHQ : H * Q = Q * diagonal β) :
    (1 - M ⊗ₖ H).det = ∏ l, (1 - β l • M).det := by
  have key : (1 - M ⊗ₖ H) * ((1 : Matrix (Fin p) (Fin p) S) ⊗ₖ Q) =
      ((1 : Matrix (Fin p) (Fin p) S) ⊗ₖ Q) * (1 - M ⊗ₖ diagonal β) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, hHQ]
  have hdet := congrArg det key
  rw [det_mul, det_mul, mul_comm] at hdet
  have hu : IsUnit ((1 : Matrix (Fin p) (Fin p) S) ⊗ₖ Q).det := by
    rw [det_kronecker, det_one, one_pow, one_mul]; exact hQ.pow _
  rw [hu.mul_left_cancel hdet]
  have hbd : (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) S) - M ⊗ₖ diagonal β =
      blockDiagonal (fun l => 1 - β l • M) := by
    ext ⟨i, l⟩ ⟨i', l'⟩
    simp only [sub_apply, kroneckerMap_apply, blockDiagonal_apply, one_apply, diagonal_apply,
      Prod.mk.injEq, smul_apply, smul_eq_mul]
    by_cases hl : l = l'
    · subst hl; by_cases hi : i = i' <;> simp [hi, mul_comm]
    · simp [hl, Ne.symm hl]
  rw [hbd, det_blockDiagonal]

end QuiverMutation.FPSTDec
