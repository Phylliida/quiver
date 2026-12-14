import QuiverMutation.DyadicDecide.Bridge
import QuiverMutation.UserImpl.LemmaP

/-!
# Eigenrows of `c` for `μ ≠ 1` vanish on `ker(U + Uᵀ)` (DYAD2)

`r ∈ ker(U + Uᵀ)` gives `Uᵀr = −Ur`, so `c r = −U⁻¹Uᵀ r = r`; a left eigenrow `λ c = μ λ` with `μ ≠ 1` then has
`λ·r = 0`. Used for the equal-rows obstruction of the descent at `err ≠ 0` (DYAD1's `CompleteStmt`).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

lemma fixed_of_rad {U : Mat n} (hU : IsUnitri U) {x : Vec n} (hx : (U + Uᵀ) *ᵥ x = 0) :
    toReal (phiU U) *ᵥ vR x = vR x := by
  have hUc := UserImpl.U_coxR hU
  have h : toReal (U + Uᵀ) *ᵥ vR x = 0 := by rw [toReal_mulVec, hx]; funext i; simp [vR]
  have e : toReal (U + Uᵀ) = toReal U + (toReal U)ᵀ := by ext i j; simp [toReal]
  rw [e, add_mulVec] at h
  have hxR : toReal U *ᵥ vR x = -((toReal U)ᵀ *ᵥ vR x) := eq_neg_of_add_eq_zero_left h
  have hdet : IsUnit (toReal U).det := by
    rw [show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) U).symm,
      det_eq_one_of_unitri hU]
    simp
  have hkey : toReal U *ᵥ (toReal (phiU U) *ᵥ vR x) = toReal U *ᵥ vR x := by
    rw [mulVec_mulVec, show toReal U * toReal (phiU U) = toReal U * UserImpl.coxR U from rfl, hUc, neg_mulVec,
      hxR]
  have := congrArg (fun v => (toReal U)⁻¹ *ᵥ v) hkey
  simp only [mulVec_mulVec] at this
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.one_mulVec] at this
  exact this

/-- **A left eigenrow for `μ ≠ 1` vanishes on `ker(U + Uᵀ)`.** -/
lemma eigrow_rad {U : Mat n} (hU : IsUnitri U) {lam : Fin n → ℝ} {μ : ℝ} (hμ : μ ≠ 1)
    (hlam : lam ᵥ* toReal (phiU U) = μ • lam) {x : Vec n} (hx : (U + Uᵀ) *ᵥ x = 0) :
    lam ⬝ᵥ vR x = 0 := by
  have h1 := fixed_of_rad hU hx
  have h2 : lam ⬝ᵥ (toReal (phiU U) *ᵥ vR x) = μ * (lam ⬝ᵥ vR x) := by
    rw [dotProduct_mulVec, hlam, smul_dotProduct, smul_eq_mul]
  rw [h1] at h2
  have : (1 - μ) * (lam ⬝ᵥ vR x) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by linarith : μ = 1) hμ
  · exact h

end QuiverMutation.Dyadic
