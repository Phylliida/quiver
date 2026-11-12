import QuiverMutation.Spectral

/-!
# Lemma `perron`(d): the dominant term of `Φ^k`

For `ρ` a simple, strictly dominant eigenvalue, `ρ^{-k} Φ^k x → (ℓ⁺(x) / ℓ⁺(y⁺)) y⁺` and
`ρ^{-k} Φ^{-k} x → (ℓ⁻(x) / ℓ⁻(y⁻)) y⁻`.

**Status.** The limits and `ℓ⁺(y⁺) ≠ 0` are pure linear algebra (spectral radius `< 1` of
`Φ/ρ - y⁺ℓ⁺/ℓ⁺(y⁺)`, then the Gelfand formula). They are left as `sorry` for now and tracked in
`PROGRESS.md`.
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

/-- Left and right eigenvectors of a simple eigenvalue pair nontrivially. -/
lemma ellP_yp_ne_zero (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) : ellP sd ⬝ᵥ sd.yp ≠ 0 := by
  sorry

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
  sorry

/-- **Lemma `perron`(d)**, backward direction. -/
theorem perron_limit_minus (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ => (sd.ρ ^ k)⁻¹ • ((coxInvR B) ^ k *ᵥ x)) atTop
      (𝓝 ((ellM sd ⬝ᵥ x / ellM sd ⬝ᵥ sd.ym) • sd.ym)) := by
  sorry

end QuiverMutation
