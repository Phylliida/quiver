import QuiverMutation.Spectral
import QuiverMutation.DominantLimit
import QuiverMutation.Dominance

/-!
# Lemma `perron`(d): the dominant term of `Φ^k`

For `ρ` a simple, strictly dominant eigenvalue, `ρ^{-k} Φ^k x → (ℓ⁺(x) / ℓ⁺(y⁺)) y⁺` and
`ρ^{-k} Φ^{-k} x → (ℓ⁻(x) / ℓ⁻(y⁻)) y⁻`.

The linear algebra is `dominant_limit` (`DominantLimit.lean`). For `Φ⁻¹` we use that
`Φ⁻¹ = U₀⁻ᵀ Φᵀ U₀ᵀ` has the same characteristic polynomial as `Φ`.
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ} {B : Mat n}

/-- `Φ⁻¹` as a real matrix. -/
noncomputable def coxInvR (B : Mat n) : Matrix (Fin n) (Fin n) ℝ :=
  toReal (coxPow (companion_isUnitri B) (-1))

/-- `ℓ⁻(y⁻) = -ρ ℓ⁺(y⁺)`: `χ₀(y⁺, y⁻) = -χ₀(y⁻, Φy⁺) = -ρ χ₀(y⁻, y⁺)`. -/
lemma ellM_ym_eq (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) :
    ellM sd ⬝ᵥ sd.ym = -sd.ρ * (ellP sd ⬝ᵥ sd.yp) := by
  rw [ellM_dot, ellP_dot, chiR_mulVec_coxeter hskew hup, sd.yp_eig]
  simp [chiR, mulVec_smul, dotProduct_smul]

lemma coxPow_one_eq (hskew : IsSkew B) (hup : UpperLabelled B) :
    coxPow (companion_isUnitri B) 1 = coxeter B := by
  simp [coxPow, coxUnit, coxeter, cartan_eq_companion_add hskew hup]

lemma pos_of_spectralData (sd : SpectralData B) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have := sd.isRoot
    simp [coxPoly, Matrix.charpoly_isEmpty] at this
  · exact h

lemma charpoly_toReal_coxeter : (toReal (coxeter B)).charpoly = coxPoly ℝ B :=
  Matrix.charpoly_map _ _

lemma coxPoly_map_complex : (coxPoly ℝ B).map Complex.ofRealHom = coxPoly ℂ B := by
  rw [coxPoly, coxPoly, Polynomial.map_map]
  congr 1

lemma vec_ne_zero_of_pos {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) : v ≠ 0 := by
  intro h; have := hv ⟨0, hn⟩; rw [h] at this; simp at this

/-- `y ᵥ* U ≠ 0` for `y ≠ 0`, as `U = U(B, id)` is invertible. -/
lemma vecMul_companion_ne_zero {v : Fin n → ℝ} (hv : v ≠ 0) :
    v ᵥ* toReal (companion B) ≠ 0 := by
  intro h
  have hinv : toReal (companion B) * toReal (companionInv B) = 1 := by
    rw [← toReal_mul, mul_eq_one_comm.1 (companionInv_mul B), toReal_one]
  apply hv
  rw [← vecMul_one v, ← hinv, ← vecMul_vecMul, h, zero_vecMul]

lemma ellP_ne_zero (sd : SpectralData B) : ellP sd ≠ 0 :=
  vecMul_companion_ne_zero (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos)

lemma ellM_ne_zero (sd : SpectralData B) : ellM sd ≠ 0 :=
  vecMul_companion_ne_zero (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos)

/-- Left and right eigenvectors of a simple eigenvalue pair nontrivially. -/
lemma ellP_yp_ne_zero (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) : ellP sd ⬝ᵥ sd.yp ≠ 0 :=
  dot_left_right_ne_zero (by rw [charpoly_toReal_coxeter]; exact sd.simple) sd.yp_eig
    (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos) (ellP_coxeter hskew hup sd)
    (ellP_ne_zero sd)

lemma ellM_ym_ne_zero (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) : ellM sd ⬝ᵥ sd.ym ≠ 0 := by
  rw [ellM_ym_eq hskew hup]
  have := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  intro h
  exact this (by
    have := mul_eq_zero.1 (show -sd.ρ * (ellP sd ⬝ᵥ sd.yp) = 0 from h)
    rcases this with h1 | h1
    · exact absurd (neg_eq_zero.1 h1) hρ
    · exact h1)

/-- **Lemma `perron`(d)**, forward direction. -/
theorem perron_limit_plus (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((toReal (coxeter B)) ^ k *ᵥ x)) atTop
      (𝓝 ((ellP sd ⬝ᵥ x / ellP sd ⬝ᵥ sd.yp) • sd.yp)) := by
  refine dominant_limit (by linarith [sd.one_lt]) (by rw [charpoly_toReal_coxeter]; exact sd.simple)
    ?_ sd.yp_eig (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos)
    (ellP_coxeter hskew hup sd) (ellP_ne_zero sd) x
  intro μ hμ hne
  rw [charpoly_toReal_coxeter, coxPoly_map_complex] at hμ
  exact spectral_dominant hskew hup hconn hwild sd μ hμ hne

/-- `Φ⁻¹ = U₀⁻ᵀ Φᵀ U₀ᵀ` has the same characteristic polynomial as `Φ`. -/
lemma charpoly_coxInv (hskew : IsSkew B) (hup : UpperLabelled B) :
    (coxPow (companion_isUnitri B) (-1)).charpoly = (coxeter B).charpoly := by
  set U := companion B
  set X := companionInv B
  set Φ := coxeter B
  set Ψ := coxPow (companion_isUnitri B) (-1)
  have hXU : X * U = 1 := companionInv_mul B
  have hUX : U * X = 1 := mul_eq_one_comm.1 hXU
  have hUΦ : U * Φ = -Uᵀ := companion_mul_coxeter hskew hup
  have hΦΨ : Φ * Ψ = 1 := by
    have := (coxPow_inv (companion_isUnitri B) 1).2
    rw [coxPow_one_eq hskew hup] at this; exact this
  have hUΨ : Uᵀ * Ψ = Φᵀ * Uᵀ := by
    have h1 : Uᵀ * Ψ = -U := by
      have : U = -Uᵀ * Ψ := by
        calc U = U * (Φ * Ψ) := by rw [hΦΨ, Matrix.mul_one]
          _ = (U * Φ) * Ψ := by rw [Matrix.mul_assoc]
          _ = -Uᵀ * Ψ := by rw [hUΦ]
      calc Uᵀ * Ψ = -(-Uᵀ * Ψ) := by rw [Matrix.neg_mul, neg_neg]
        _ = -U := by rw [← this]
    have h2 : Φᵀ * Uᵀ = -U := by rw [← transpose_mul, hUΦ]; simp
    rw [h1, h2]
  have hΨ : Ψ = Xᵀ * (Φᵀ * Uᵀ) := by
    rw [← hUΨ, ← Matrix.mul_assoc, ← transpose_mul, hUX, transpose_one, Matrix.one_mul]
  rw [hΨ, Matrix.charpoly_mul_comm, Matrix.mul_assoc, ← transpose_mul, hXU, transpose_one,
    Matrix.mul_one, Matrix.charpoly_transpose]

/-- **Lemma `perron`(d)**, backward direction. -/
theorem perron_limit_minus (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((coxInvR B) ^ k *ᵥ x)) atTop
      (𝓝 ((ellM sd ⬝ᵥ x / ellM sd ⬝ᵥ sd.ym) • sd.ym)) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hcp : (coxInvR B).charpoly = coxPoly ℝ B := by
    rw [coxInvR, toReal, Matrix.charpoly_map, charpoly_coxInv hskew hup]; rfl
  have hΦΨ : toReal (coxeter B) * coxInvR B = 1 := by
    rw [coxInvR, ← toReal_mul, ← coxPow_one_eq hskew hup, (coxPow_inv (companion_isUnitri B) 1).2,
      toReal_one]
  have hΨΦ : coxInvR B * toReal (coxeter B) = 1 := mul_eq_one_comm.1 hΦΨ
  have heig : coxInvR B *ᵥ sd.ym = sd.ρ • sd.ym := by
    have h := congrArg (coxInvR B *ᵥ ·) sd.ym_eig
    simp only [mulVec_mulVec, hΨΦ, one_mulVec, mulVec_smul] at h
    have : sd.ρ • sd.ym = coxInvR B *ᵥ sd.ym := by
      conv_lhs => rw [h]
      rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
    exact this.symm
  have hleft : ∀ x, ellM sd ⬝ᵥ (coxInvR B *ᵥ x) = sd.ρ * (ellM sd ⬝ᵥ x) := by
    intro x
    have := ellM_coxeter hskew hup sd (coxInvR B *ᵥ x)
    rw [mulVec_mulVec, hΦΨ, one_mulVec] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  refine dominant_limit (by linarith [sd.one_lt]) (by rw [hcp]; exact sd.simple) ?_ heig
    (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos) hleft (ellM_ne_zero sd) x
  intro μ hμ hne
  rw [hcp, coxPoly_map_complex] at hμ
  exact spectral_dominant hskew hup hconn hwild sd μ hμ hne

end QuiverMutation
