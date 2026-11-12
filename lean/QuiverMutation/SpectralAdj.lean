import QuiverMutation.AdjEigen
import QuiverMutation.Transport

/-!
# Normalization-free spectral quantities as adjugate values

For an upper labelled connected wild quiver with spectral data `ρ, y^±, ℓ^± = χ₀(y^∓, -)`:
* `adj(ρI - Φ) = (χ'(ρ)/(ℓ⁺·y⁺)) y⁺ ℓ⁺ᵀ`, and the same for `Φ⁻¹` (same characteristic polynomial)
  with `y⁻, ℓ⁻`;
* `ν(v) = |ℓ⁺(e_v) ℓ⁻(e_v)| / |ℓ⁺·y⁺| = |(Uᵀ adj(ρI - Φ))_{vv}| / |χ'(ρ)|` (writeup Lemma `lower`(d));
* `ℓ⁺(x)/ℓ⁺(x') = (adj(ρI - Φ) x)_r / (adj(ρI - Φ) x')_r`, and similarly for `ℓ⁻` with `Φ⁻¹`.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ} {B : Mat n}

/-- At a simple root the derivative does not vanish. -/
lemma eval_derivative_ne_zero_of_simple {p : ℝ[X]} {t : ℝ} (h : p.rootMultiplicity t = 1) :
    eval t (derivative p) ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at h
  have hroot : p.IsRoot t := by
    by_contra hr; rw [rootMultiplicity_eq_zero hr] at h; exact zero_ne_one h
  have h1 := derivative_rootMultiplicity_of_root hroot
  rw [h] at h1
  intro h0
  have hd0 : derivative p ≠ 0 := by
    intro hd
    have := natDegree_eq_zero_of_derivative_eq_zero hd
    rw [eq_C_of_natDegree_eq_zero this] at hroot h
    have hc : p.coeff 0 ≠ 0 := by
      intro hc; rw [hc, C_0] at h; simp at h
    simp [IsRoot, hc] at hroot
  have := (rootMultiplicity_pos hd0).2 h0
  omega

section

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- The adjugate of `ρI - Φ` is rank one. -/
theorem adj_coxeter (i j : Fin n) :
    adjugate (scalar (Fin n) sd.ρ - toReal (coxeter B)) i j =
      eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellP sd ⬝ᵥ sd.yp) *
        sd.yp i * ellP sd j :=
  adjugate_simple_eig _ (by rw [charpoly_toReal_coxeter]; exact sd.simple) sd.yp_eig
    (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.yp_pos)
    (transpose_mulVec_eq_of_left (ellP_coxeter hskew hup sd)) (ellP_ne_zero sd)
    (ellP_yp_ne_zero hskew hup hconn hwild sd) i j

omit hconn hwild in
lemma coxInvR_ym : coxInvR B *ᵥ sd.ym = sd.ρ • sd.ym := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hΨΦ : coxInvR B * toReal (coxeter B) = 1 := by
    rw [coxInvR, ← toReal_mul, ← coxPow_one_eq hskew hup, (coxPow_inv (companion_isUnitri B) 1).1,
      toReal_one]
  have h1 : coxInvR B *ᵥ (toReal (coxeter B) *ᵥ sd.ym) = sd.ym := by
    rw [mulVec_mulVec, hΨΦ, one_mulVec]
  rw [sd.ym_eig, mulVec_smul] at h1
  calc coxInvR B *ᵥ sd.ym = sd.ρ • (sd.ρ⁻¹ • (coxInvR B *ᵥ sd.ym)) := by
        rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
    _ = sd.ρ • sd.ym := by rw [h1]

/-- The adjugate of `ρI - Φ⁻¹` is rank one. -/
theorem adj_coxInv (i j : Fin n) :
    adjugate (scalar (Fin n) sd.ρ - coxInvR B) i j =
      eval sd.ρ (derivative (coxInvR B).charpoly) / (ellM sd ⬝ᵥ sd.ym) * sd.ym i * ellM sd j := by
  have hcp : (coxInvR B).charpoly = (toReal (coxeter B)).charpoly := by
    rw [coxInvR, show toReal (coxPow (companion_isUnitri B) (-1)) =
        (coxPow (companion_isUnitri B) (-1)).map (Int.castRingHom ℝ) from rfl,
      show toReal (coxeter B) = (coxeter B).map (Int.castRingHom ℝ) from rfl,
      Matrix.charpoly_map, Matrix.charpoly_map, charpoly_coxInv hskew hup]
  exact adjugate_simple_eig _ (by rw [hcp, charpoly_toReal_coxeter]; exact sd.simple)
    (coxInvR_ym hskew hup sd) (vec_ne_zero_of_pos (pos_of_spectralData sd) sd.ym_pos)
    (transpose_mulVec_eq_of_left (ellM_coxInv hskew hup sd)) (ellM_ne_zero sd)
    (ellM_ym_ne_zero hskew hup hconn hwild sd) i j

/-- **`ν` as an adjugate value**: `ℓ⁺_v ℓ⁻_v / (ℓ⁺·y⁺) = (Uᵀ adj(ρI - Φ))_{vv} / χ'(ρ)`. -/
theorem nu_eq (v : Fin n) :
    ellP sd v * ellM sd v / (ellP sd ⬝ᵥ sd.yp) =
      ((toReal (companion B))ᵀ * adjugate (scalar (Fin n) sd.ρ - toReal (coxeter B))) v v /
        eval sd.ρ (derivative (toReal (coxeter B)).charpoly) := by
  have hd : eval sd.ρ (derivative (toReal (coxeter B)).charpoly) ≠ 0 :=
    eval_derivative_ne_zero_of_simple (by rw [charpoly_toReal_coxeter]; exact sd.simple)
  have hy := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hM : ellM sd v = ∑ i, sd.yp i * toReal (companion B) i v := by
    simp [ellM, vecMul, dotProduct]
  have h1 : ((toReal (companion B))ᵀ * adjugate (scalar (Fin n) sd.ρ - toReal (coxeter B))) v v =
      eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellP sd ⬝ᵥ sd.yp) *
        (ellP sd v * ellM sd v) := by
    simp only [mul_apply, transpose_apply, adj_coxeter hskew hup hconn hwild sd]
    rw [hM, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]; field_simp

end

end QuiverMutation
