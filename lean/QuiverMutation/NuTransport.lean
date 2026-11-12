import QuiverMutation.NuBound
import QuiverMutation.Q1Axis

/-!
# `ν` is invariant under slice transport

Let `Pᵀ U₀ P = G` with `G` upper unitriangular (nonpositive above the diagonal), `Q' = Q_G`. The
Perron functionals of `Q₀` pulled back by `P` are multiples of those of `Q'`:
`ℓ⁺₀∘P = c₊ ℓ⁺'`, `ℓ⁻₀∘P = c₋ ℓ⁻'`, and `y⁺₀ = c₋ P y⁺'`. Hence
`ν₀(P x) = ν'(x)`, where `ν(x) = ℓ⁺(x) ℓ⁻(x) / (ℓ⁺·y⁺)` is normalization-free.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

/-- `ν(x) = ℓ⁺(x) ℓ⁻(x) / (ℓ⁺·y⁺)`. -/
noncomputable def nuF (sd : SpectralData B) (x : Vec n) : ℝ :=
  (ellP sd ⬝ᵥ vR x) * (ellM sd ⬝ᵥ vR x) / (ellP sd ⬝ᵥ sd.yp)

theorem nuF_transport (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {P G : Mat n} (hGdef : Pᵀ * companion B * P = G) (hG1 : IsUnitri G)
    (hG2 : ∀ a b, a < b → G a b ≤ 0) (sd' : SpectralData (quiverOfGram G)) (x : Vec n) :
    nuF sd (P *ᵥ x) = nuF sd' x := by
  have hQskew : IsSkew (quiverOfGram G) := quiverOfGram_isSkew G
  have hQup : UpperLabelled (quiverOfGram G) := quiverOfGram_upper hG2
  have hcompQ : companion (quiverOfGram G) = G := companion_quiverOfGram hG1
  have hU0 := companion_isUnitri B
  have hcox : coxeter B * P = P * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram hU0 hG1 hGdef
    show reflProd (cartan B) simple * P = P * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram hU0 hG1 hGdef
  have hpoly : coxPoly ℂ B = coxPoly ℂ (quiverOfGram G) :=
    coxPoly_eq_of_charpoly (charpoly_eq_of_conj hdetP hcox) ℂ
  have hρ : sd.ρ = sd'.ρ := rho_eq_of_coxPoly_eq hpoly sd sd'
  have hμp : ∀ y, (ellP sd ᵥ* toReal P) ⬝ᵥ (toReal (coxeter (quiverOfGram G)) *ᵥ y) =
      sd'.ρ * ((ellP sd ᵥ* toReal P) ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← toReal_mul, ← hcox, toReal_mul,
      ← mulVec_mulVec, ellP_coxeter hskew hup sd, hρ]
  have hμm : ∀ y, (ellM sd ᵥ* toReal P) ⬝ᵥ (toReal (coxeter (quiverOfGram G)) *ᵥ y) =
      sd'.ρ⁻¹ * ((ellM sd ᵥ* toReal P) ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← toReal_mul, ← hcox, toReal_mul,
      ← mulVec_mulVec, ellM_coxeter hskew hup sd, hρ]
  obtain ⟨cp, hcp⟩ := left_eig_eq_smul_ellP hQskew hQup sd' hμp
  obtain ⟨cm, hcm⟩ := left_eig_eq_smul_ellM hQskew hQup sd' hμm
  -- `y⁺₀ = c₋ P y⁺'`
  have hUP : IsUnit (toReal (companion B) * toReal P).det := by
    rw [det_mul]
    have h1 : (toReal (companion B)).det = 1 := by
      rw [toReal, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_one_of_unitri hU0]; simp
    have h2 : (toReal P).det ≠ 0 := by
      rw [toReal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      obtain ⟨u, hu⟩ := hdetP
      rcases Int.isUnit_iff.1 ⟨u, hu⟩ with h | h <;> simp [h]
    rw [h1, one_mul]; exact isUnit_iff_ne_zero.2 h2
  have hyp : sd.yp = cm • (toReal P *ᵥ sd'.yp) := by
    have hG : toReal G = (toReal P)ᵀ * toReal (companion B) * toReal P := by
      rw [← hGdef, toReal_mul, toReal_mul, toReal_transpose]
    have e : (sd.yp - cm • (toReal P *ᵥ sd'.yp)) ᵥ* (toReal (companion B) * toReal P) = 0 := by
      rw [sub_vecMul, ← vecMul_vecMul, smul_vecMul]
      have h1 : sd.yp ᵥ* toReal (companion B) ᵥ* toReal P = cm • ellM sd' := by
        rw [show sd.yp ᵥ* toReal (companion B) = ellM sd from rfl, hcm]
      have h2 : (toReal P *ᵥ sd'.yp) ᵥ* (toReal (companion B) * toReal P) = ellM sd' := by
        rw [show ellM sd' = sd'.yp ᵥ* toReal (companion (quiverOfGram G)) from rfl, hcompQ, hG,
          ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul sd'.yp, vecMul_transpose]
      rw [h1, h2, sub_self]
    have := congrArg (· ᵥ* (toReal (companion B) * toReal P)⁻¹) e
    simp only [vecMul_vecMul, mul_nonsing_inv _ hUP, vecMul_one, zero_vecMul] at this
    exact sub_eq_zero.1 this
  -- the three factors
  have hPv : ∀ z : Vec n, ellP sd ⬝ᵥ vR (P *ᵥ z) = cp * (ellP sd' ⬝ᵥ vR z) := by
    intro z; rw [vR_mulVec, dotProduct_mulVec, hcp, smul_dotProduct, smul_eq_mul]
  have hMv : ∀ z : Vec n, ellM sd ⬝ᵥ vR (P *ᵥ z) = cm * (ellM sd' ⬝ᵥ vR z) := by
    intro z; rw [vR_mulVec, dotProduct_mulVec, hcm, smul_dotProduct, smul_eq_mul]
  have hden : ellP sd ⬝ᵥ sd.yp = cm * cp * (ellP sd' ⬝ᵥ sd'.yp) := by
    rw [hyp, dotProduct_smul, dotProduct_mulVec, hcp, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  unfold nuF
  rw [hPv, hMv, hden]
  by_cases hcp0 : cp = 0
  · exfalso
    have : ellP sd ᵥ* toReal P = 0 := by rw [hcp, hcp0, zero_smul]
    have h2 : ellP sd = 0 := by
      have hPi := hUP
      have hdetP' : IsUnit (toReal P).det := by
        rw [det_mul] at hPi; exact (IsUnit.mul_iff.1 hPi).2
      have := congrArg (· ᵥ* (toReal P)⁻¹) this
      simpa only [vecMul_vecMul, mul_nonsing_inv _ hdetP', vecMul_one, zero_vecMul] using this
    exact ellP_ne_zero sd h2
  by_cases hcm0 : cm = 0
  · exfalso
    have : ellM sd ᵥ* toReal P = 0 := by rw [hcm, hcm0, zero_smul]
    have h2 : ellM sd = 0 := by
      have hPi := hUP
      have hdetP' : IsUnit (toReal P).det := by
        rw [det_mul] at hPi; exact (IsUnit.mul_iff.1 hPi).2
      have := congrArg (· ᵥ* (toReal P)⁻¹) this
      simpa only [vecMul_vecMul, mul_nonsing_inv _ hdetP', vecMul_one, zero_vecMul] using this
    exact ellM_ne_zero sd h2
  rw [show cp * (ellP sd' ⬝ᵥ vR x) * (cm * (ellM sd' ⬝ᵥ vR x)) =
    (cm * cp) * ((ellP sd' ⬝ᵥ vR x) * (ellM sd' ⬝ᵥ vR x)) by ring]
  rw [mul_div_mul_left _ _ (mul_ne_zero hcm0 hcp0)]

end QuiverMutation
