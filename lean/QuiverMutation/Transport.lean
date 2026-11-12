import QuiverMutation.Slices
import QuiverMutation.SeedOrder
import QuiverMutation.DominantLimit

/-!
# Lemma `transport` (writeup §5.2)

At a seed order `σ` with transport map `L` (`L e_a = w_a`, `Lᵀ U₀ L = U = U(B^t, σ)`,
`L c_U = Φ L`), let `λ_±` be left eigenvectors of `c_U` for `ρ^{±1}`, with the relative sign fixed
by `χ_U(x, x) > 0` where `λ₊ + λ₋ = χ_U(x, -)` (as in `Spectral`). Then
* (a) `λ_± = κ_± (ℓ^± ∘ L)` and `κ₊ κ₋ < 0`;
* (b) `s λ₊ + s⁻¹ λ₋ = η (φ_{u(s)} ∘ L)` with `η = s κ₊` and `u(s) = -κ₋/(κ₊ s²) > 0`.

Left eigenvectors are unique up to scalars because `ρ` is a simple root of the characteristic
polynomials of `Φᵀ` and of `(Φ⁻¹)ᵀ`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

lemma transpose_mulVec_eq_of_left {A : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ} {c : ℝ}
    (h : ∀ y, μ ⬝ᵥ (A *ᵥ y) = c * (μ ⬝ᵥ y)) : Aᵀ *ᵥ μ = c • μ := by
  ext i
  have := h (Pi.single i 1)
  simp only [dotProduct_mulVec, dotProduct_single, mul_one] at this
  simp [mulVec_transpose, this]

/-- Left `ρ`-eigenvectors of `Φ` are multiples of `ℓ⁺`. -/
lemma left_eig_eq_smul_ellP (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {μ : Fin n → ℝ} (hμ : ∀ y, μ ⬝ᵥ (toReal (coxeter B) *ᵥ y) = sd.ρ * (μ ⬝ᵥ y)) :
    ∃ κ : ℝ, μ = κ • ellP sd := by
  have hsimple : ((toReal (coxeter B))ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [Matrix.charpoly_transpose, charpoly_toReal_coxeter]; exact sd.simple
  exact eq_smul_of_eigvec hsimple (transpose_mulVec_eq_of_left (ellP_coxeter hskew hup sd))
    (ellP_ne_zero sd) (transpose_mulVec_eq_of_left hμ)

/-- `ℓ⁻ ∘ Φ⁻¹ = ρ ℓ⁻`. -/
lemma ellM_coxInv (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    (x : Fin n → ℝ) : ellM sd ⬝ᵥ (coxInvR B *ᵥ x) = sd.ρ * (ellM sd ⬝ᵥ x) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hΦΨ : toReal (coxeter B) * coxInvR B = 1 := by
    rw [coxInvR, ← toReal_mul, ← coxPow_one_eq hskew hup, (coxPow_inv (companion_isUnitri B) 1).2,
      toReal_one]
  have := ellM_coxeter hskew hup sd (coxInvR B *ᵥ x)
  rw [mulVec_mulVec, hΦΨ, one_mulVec] at this
  rw [this, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

/-- Left `ρ⁻¹`-eigenvectors of `Φ` are multiples of `ℓ⁻`. -/
lemma left_eig_eq_smul_ellM (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {μ : Fin n → ℝ} (hμ : ∀ y, μ ⬝ᵥ (toReal (coxeter B) *ᵥ y) = sd.ρ⁻¹ * (μ ⬝ᵥ y)) :
    ∃ κ : ℝ, μ = κ • ellM sd := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hΦΨ : toReal (coxeter B) * coxInvR B = 1 := by
    rw [coxInvR, ← toReal_mul, ← coxPow_one_eq hskew hup, (coxPow_inv (companion_isUnitri B) 1).2,
      toReal_one]
  have hμ' : ∀ x, μ ⬝ᵥ (coxInvR B *ᵥ x) = sd.ρ * (μ ⬝ᵥ x) := by
    intro x
    have := hμ (coxInvR B *ᵥ x)
    rw [mulVec_mulVec, hΦΨ, one_mulVec] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  have hsimple : ((coxInvR B)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [Matrix.charpoly_transpose, coxInvR, toReal, Matrix.charpoly_map, charpoly_coxInv hskew hup]
    exact sd.simple
  exact eq_smul_of_eigvec hsimple (transpose_mulVec_eq_of_left (ellM_coxInv hskew hup sd))
    (ellM_ne_zero sd) (transpose_mulVec_eq_of_left hμ')

/-- `χ₀(y^±, y^±) = 0`. -/
lemma chiR_self_eig_zero (hskew : IsSkew B) (hup : UpperLabelled B) {y : Fin n → ℝ} {c : ℝ}
    (hc : c * c ≠ 1) (hy : toReal (coxeter B) *ᵥ y = c • y) : chiR (companion B) y y = 0 := by
  have h := chiR_coxeter_coxeter hskew hup y y
  rw [hy] at h
  simp only [chiR, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  have : (c * c - 1) * (y ⬝ᵥ toReal (companion B) *ᵥ y) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (by linarith : c * c = 1) hc
  · exact h1

/-- A real vector killed by `χ₀(·, -)` is zero (`U₀` is invertible). -/
lemma eq_zero_of_chiR_forall {x : Fin n → ℝ} (h : ∀ y, chiR (companion B) x y = 0) : x = 0 := by
  by_contra hx
  apply vecMul_companion_ne_zero hx
  ext j
  have := h (Pi.single j 1)
  simp only [chiR, dotProduct_mulVec, dotProduct_single, mul_one] at this
  simpa using this

namespace DerivedModel

variable (D : DerivedModel B)

include D in
/-- **Lemma `transport`(a)**: `λ_± = κ_± (ℓ^± ∘ L)` with `κ₊ κ₋ < 0`. -/
theorem transport (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple) {lp lm : Fin n → ℝ}
    (hp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lp ⬝ᵥ x))
    (hm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lm ⬝ᵥ x))
    {x0 : Fin n → ℝ} (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR U x0 z) (hpos : 0 < chiR U x0 x0) :
    ∃ κp κm : ℝ, κp * κm < 0 ∧ (∀ z, lp ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z))) ∧
      ∀ z, lm ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z)) := by
  -- `L` is invertible
  have hdetL : IsUnit L.det := by
    have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Li := L⁻¹
  have hLLi : L * Li = 1 := mul_nonsing_inv L hdetL
  have hLiL : Li * L = 1 := nonsing_inv_mul L hdetL
  set cU := reflProd (U + Uᵀ) simple
  have hLiΦ : Li * coxeter B = cU * Li := by
    calc Li * coxeter B = Li * coxeter B * (L * Li) := by rw [hLLi, Matrix.mul_one]
      _ = Li * (coxeter B * L) * Li := by simp only [Matrix.mul_assoc]
      _ = cU * Li := by rw [hcox, ← Matrix.mul_assoc Li L cU, hLiL, Matrix.one_mul]
  have hR : ∀ (M N : Mat n) (z : Fin n → ℝ), toReal M *ᵥ (toReal N *ᵥ z) = toReal (M * N) *ᵥ z := by
    intro M N z; rw [mulVec_mulVec, toReal_mul]
  -- transported functionals are eigenvectors of `Φ`
  have htr : ∀ (μ : Fin n → ℝ) (c : ℝ), (∀ x, μ ⬝ᵥ (toReal cU *ᵥ x) = c * (μ ⬝ᵥ x)) →
      ∀ y, (μ ᵥ* toReal Li) ⬝ᵥ (toReal (coxeter B) *ᵥ y) = c * ((μ ᵥ* toReal Li) ⬝ᵥ y) := by
    intro μ c hμ y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, hR, hLiΦ, ← hR, hμ]
  obtain ⟨κp, hκp⟩ := left_eig_eq_smul_ellP hskew hup sd (htr lp sd.ρ hp)
  obtain ⟨κm, hκm⟩ := left_eig_eq_smul_ellM hskew hup sd (htr lm sd.ρ⁻¹ hm)
  have hback : ∀ (μ : Fin n → ℝ) z, μ ⬝ᵥ z = (μ ᵥ* toReal Li) ⬝ᵥ (toReal L *ᵥ z) := by
    intro μ z; rw [← dotProduct_mulVec, hR, hLiL, toReal_one, one_mulVec]
  have hlp : ∀ z, lp ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z)) := by
    intro z; rw [hback, hκp, smul_dotProduct, smul_eq_mul]
  have hlm : ∀ z, lm ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z)) := by
    intro z; rw [hback, hκm, smul_dotProduct, smul_eq_mul]
  refine ⟨κp, κm, ?_, hlp, hlm⟩
  -- `L x₀ = κ₊ y⁻ + κ₋ y⁺`
  have hiso : ∀ a b, chiR U a b = chiR (companion B) (toReal L *ᵥ a) (toReal L *ᵥ b) := by
    intro a b
    simp only [chiR]
    rw [← hgram, toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec, ← mulVec_mulVec]
    conv_lhs => rw [dotProduct_mulVec, vecMul_transpose]
  have hLx : toReal L *ᵥ x0 = κp • sd.ym + κm • sd.yp := by
    have hall : ∀ y, chiR (companion B) (toReal L *ᵥ x0 - (κp • sd.ym + κm • sd.yp)) y = 0 := by
      intro y
      have h1 := hx0 (toReal Li *ᵥ y)
      rw [add_dotProduct, hlp, hlm, hR, hLLi, toReal_one, one_mulVec, hiso, hR, hLLi, toReal_one,
        one_mulVec, ellP_dot, ellM_dot] at h1
      simp only [chiR, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      linarith
    have := eq_zero_of_chiR_forall hall
    exact sub_eq_zero.1 this
  have hρ1 := sd.one_lt
  have hiso_m : chiR (companion B) sd.ym sd.ym = 0 :=
    chiR_self_eig_zero hskew hup (by
      have : sd.ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
      have h0 : 0 < sd.ρ⁻¹ := inv_pos.2 (by linarith)
      nlinarith) sd.ym_eig
  have hiso_p : chiR (companion B) sd.yp sd.yp = 0 :=
    chiR_self_eig_zero hskew hup (by nlinarith) sd.yp_eig
  have hcross : chiR (companion B) sd.yp sd.ym = -sd.ρ * chiR (companion B) sd.ym sd.yp := by
    have := ellM_ym_eq hskew hup sd
    rwa [ellM_dot, ellP_dot] at this
  have hpp := D.ellP_yp_pos hskew hup hconn hwild sd i0
  rw [ellP_dot] at hpp
  have hval : chiR U x0 x0 = κp * κm * (1 - sd.ρ) * chiR (companion B) sd.ym sd.yp := by
    rw [hiso, hLx]
    simp only [chiR, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at hiso_m hiso_p hcross ⊢
    rw [hiso_m, hiso_p, hcross]; ring
  rw [hval] at hpos
  by_contra hc
  push Not at hc
  have : κp * κm * (1 - sd.ρ) * chiR (companion B) sd.ym sd.yp ≤ 0 := by
    have h1 : (1 - sd.ρ) * chiR (companion B) sd.ym sd.yp < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hpp
    nlinarith
  linarith

/-- **Lemma `transport`(b)**: `s λ₊ + s⁻¹ λ₋ = η (φ_{u(s)} ∘ L)` with `η = s κ₊`,
`u(s) = -κ₋ / (κ₊ s²) > 0`. -/
lemma transport_axis (sd : SpectralData B) {L : Mat n} {lp lm : Fin n → ℝ} {κp κm : ℝ}
    (hκ : κp * κm < 0) (hlp : ∀ z, lp ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z)))
    (hlm : ∀ z, lm ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z))) {s : ℝ} (hs : 0 < s) :
    0 < -κm / (κp * s ^ 2) ∧ ∀ z, (s • lp + s⁻¹ • lm) ⬝ᵥ z =
      (s * κp) * (phiU sd (-κm / (κp * s ^ 2)) ⬝ᵥ (toReal L *ᵥ z)) := by
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  refine ⟨?_, fun z => ?_⟩
  · rw [div_pos_iff]
    have hs2 : 0 < s ^ 2 := by positivity
    rcases lt_or_gt_of_ne hκp with h | h
    · right; constructor
      · nlinarith
      · nlinarith
    · left; constructor
      · nlinarith
      · nlinarith
  · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hlp, hlm, phiU, sub_dotProduct,
      smul_dotProduct, qF, pF, neg_dotProduct, neg_dotProduct]
    simp only [smul_eq_mul]
    field_simp
    ring

end DerivedModel

end QuiverMutation
