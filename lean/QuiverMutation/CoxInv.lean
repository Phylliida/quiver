import QuiverMutation.Sizes
import QuiverMutation.CoxeterPow

/-!
# The inverse Coxeter matrix `c_U⁻¹` (any order)

For `U = U(B, id)` (any skew-symmetric `B`, not necessarily upper labelled, so that this applies to
`companionAt B σ`), `c = -U⁻¹Uᵀ` and `c⁻¹ = -U⁻ᵀU`. Hence `c⁻¹` has the same characteristic
polynomial as `c` (it is `cᵀ` up to conjugation), and its entries are bounded by `n (1+β)ⁿ`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma coxPow_one' {U : Mat n} (hU : IsUnitri U) : coxPow hU 1 = reflProd (U + Uᵀ) simple := by
  simp [coxPow, coxUnit]

/-- `c⁻¹ = -U⁻ᵀ U`. -/
lemma coxInv_eq_neg (B : Mat n) :
    coxPow (companion_isUnitri B) (-1) = -((companionInv B)ᵀ * companion B) := by
  set U := companion B
  set X := companionInv B
  set c := reflProd (U + Uᵀ) simple
  set Ψ := coxPow (companion_isUnitri B) (-1)
  have hXU : X * U = 1 := companionInv_mul B
  have hUX : U * X = 1 := mul_eq_one_comm.1 hXU
  have hUc : U * c = -Uᵀ := mul_reflProd_simple (companion_isUnitri B)
  have hcΨ : c * Ψ = 1 := by
    have := (coxPow_inv (companion_isUnitri B) 1).2
    rwa [coxPow_one'] at this
  have h1 : Uᵀ * Ψ = -U := by
    have : U = -Uᵀ * Ψ := by
      calc U = U * (c * Ψ) := by rw [hcΨ, Matrix.mul_one]
        _ = (U * c) * Ψ := by rw [Matrix.mul_assoc]
        _ = -Uᵀ * Ψ := by rw [hUc]
    calc Uᵀ * Ψ = -(-Uᵀ * Ψ) := by rw [Matrix.neg_mul, neg_neg]
      _ = -U := by rw [← this]
  calc Ψ = (U * X)ᵀ * Ψ := by rw [hUX, transpose_one, Matrix.one_mul]
    _ = Xᵀ * (Uᵀ * Ψ) := by rw [transpose_mul, Matrix.mul_assoc]
    _ = -(Xᵀ * U) := by rw [h1, Matrix.mul_neg]

/-- `c⁻¹` and `c` have the same characteristic polynomial. -/
lemma charpoly_coxInv' (B : Mat n) :
    (coxPow (companion_isUnitri B) (-1)).charpoly =
      (reflProd (companion B + (companion B)ᵀ) simple).charpoly := by
  set U := companion B
  set X := companionInv B
  have hXU : X * U = 1 := companionInv_mul B
  have hc : reflProd (U + Uᵀ) simple = -(X * Uᵀ) := by
    calc reflProd (U + Uᵀ) simple = X * U * reflProd (U + Uᵀ) simple := by
          rw [hXU, Matrix.one_mul]
      _ = -(X * Uᵀ) := by rw [Matrix.mul_assoc, mul_reflProd_simple (companion_isUnitri B),
          Matrix.mul_neg]
  rw [coxInv_eq_neg, hc, ← Matrix.neg_mul, Matrix.charpoly_mul_comm, Matrix.mul_neg,
    ← Matrix.neg_mul (X) (Uᵀ)]
  rw [show -(U * Xᵀ) = (-(X * Uᵀ))ᵀ by simp [transpose_mul], Matrix.charpoly_transpose,
    Matrix.neg_mul]

variable {B : Mat n} {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
include hβ

lemma companionInv_abs_le' (k i : Fin n) : |companionInv B k i| ≤ (1 + β) ^ (n - 1) := by
  have h1 : (1 : ℤ) ≤ 1 + β := by linarith [Int.natCast_nonneg β]
  rcases lt_trichotomy k i with h | rfl | h
  · refine (companionInv_abs_le hβ h).trans ?_
    calc (β : ℤ) * (1 + β) ^ (i.val - k.val - 1) ≤ (1 + β) * (1 + β) ^ (i.val - k.val - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 + β) ^ (i.val - k.val) := by
          rw [← pow_succ']; congr 1; rw [Fin.lt_def] at h; omega
      _ ≤ (1 + β) ^ (n - 1) := pow_le_pow_right₀ h1 (by omega)
  · rw [companionInv_diag, abs_one]; exact one_le_pow₀ h1
  · rw [companionInv_lower B h, abs_zero]; positivity

/-- Entries of `c⁻¹` are bounded by `n (1+β)ⁿ`. -/
theorem coxInv_abs_le (i j : Fin n) :
    |coxPow (companion_isUnitri B) (-1) i j| ≤ n * (1 + β) ^ n := by
  rw [coxInv_eq_neg, neg_apply, abs_neg, mul_apply]
  have hn : 1 ≤ n := Fin.pos i
  calc |∑ k, (companionInv B)ᵀ i k * companion B k j|
      ≤ ∑ k, |(companionInv B)ᵀ i k * companion B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, ((1 + β) ^ (n - 1) * (1 + β) : ℤ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, transpose_apply]
        exact mul_le_mul (companionInv_abs_le' hβ k i) (companion_abs_le hβ k j) (abs_nonneg _)
          (by positivity)
    _ = n * (1 + β) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← pow_succ]; congr 2; omega

end QuiverMutation
