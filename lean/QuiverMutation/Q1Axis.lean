import QuiverMutation.Walk
import QuiverMutation.TheoremB

/-!
# The standard chamber of a slice quiver is an axis chamber (writeup, proof of Theorem B′)

Let `u > 0` be generic and let `Q₁ = Q_{Σ_u}` be the quiver of the slice chamber of `φ_u`, with simple
system `Γ_a = w e_{σ a}` and Euler Gram matrix `G = Pᵀ U₀ P`, `P = (Γ_a)`. The writeup argues through
the derived equivalence `D^b(mod kQ₁) ≃ D^b(mod kQ₀)`. Here we only use linear algebra:

* `P` maps real roots of `Q₁` to real roots of `Q₀`, and positive roots of `Q₁` into
  `wΔ⁺ = Δ⁺(φ_u)`, so `φ_u ∘ P > 0` on positive roots of `Q₁`;
* `ℓ^±_{Q₀} ∘ P = c_± ℓ^±_{Q₁}` (left eigenvectors of `Φ_{Q₁} = P⁻¹ Φ_{Q₀} P` for simple eigenvalues);
* positivity on the preprojectives (`u → 0`) and on the preinjectives (`u → ∞`) of `Q₁` forces
  `c_± > 0`, and then `u(τ^m P_i) < u c₋/c₊` exactly for `m ≤ 0`.

So the standard chamber `{m ≤ 0}` of `Q₁` is the axis chamber at `u₁ = u c₋/c₊`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- If `Pᵀ S₀ P = S₁` and the columns of `P` are real roots of `S₀`, then `P` maps real roots of
`S₁` to real roots of `S₀`. -/
lemma isRealRoot_transport {S0 S1 P : Mat n} (hS0 : IsCartanLike S0) (hiso : Pᵀ * S0 * P = S1)
    (hcol : ∀ a, IsRealRoot S0 (P *ᵥ simple a)) {β : Vec n} (hβ : IsRealRoot S1 β) :
    IsRealRoot S0 (P *ᵥ β) := by
  induction hβ with
  | simple a => exact hcol a
  | reflect i _ ih =>
    rw [reflMat_mulVec_transport hiso]
    exact ((hcol i).reflMat_isW hS0).isRealRoot ih

variable {B : Mat n}

/-- **The standard chamber of the slice quiver is an axis chamber.** -/
theorem standard_axis (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {w : Mat n} {σ : Equiv.Perm (Fin n)} (hw : IsW (cartan B) w) {u : ℝ} (hu : 0 < u)
    (hPos : PosSys B (phiU sd u) = WPos B w) {P G : Mat n}
    (hP : ∀ a, P *ᵥ simple a = w *ᵥ simple (σ a)) (hGdef : Pᵀ * companion B * P = G)
    (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (D1 : DerivedModel (quiverOfGram G)) (sd1 : SpectralData (quiverOfGram G)) :
    ∃ u1 : ℝ, 0 < u1 ∧ ∀ x : ℤ × Fin n, D1.uT sd1 x < u1 ↔ x.1 ≤ 0 := by
  have hS := isCartanLike_cartan hskew
  have hQskew : IsSkew (quiverOfGram G) := quiverOfGram_isSkew G
  have hQup : UpperLabelled (quiverOfGram G) := quiverOfGram_upper hG2
  have hcompQ : companion (quiverOfGram G) = G := companion_quiverOfGram hG1
  have hU0 := companion_isUnitri B
  have hcartan : Pᵀ * cartan B * P = cartan (quiverOfGram G) := by
    rw [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hQskew hQup, hcompQ, ← hGdef]
    simp [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]
  have hcox : coxeter B * P = P * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram hU0 hG1 hGdef
    show reflProd (cartan B) simple * P = P * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram hU0 hG1 hGdef
  have hpoly : coxPoly ℂ B = coxPoly ℂ (quiverOfGram G) :=
    coxPoly_eq_of_charpoly (charpoly_eq_of_conj hdetP hcox) ℂ
  have hρ : sd.ρ = sd1.ρ := rho_eq_of_coxPoly_eq hpoly sd sd1
  -- `P` maps positive roots of `Q₁` into the chamber of `φ_u`
  have hcol : ∀ a, IsRealRoot (cartan B) (P *ᵥ simple a) := fun a => by
    rw [hP a]; exact hw.isRealRoot (.simple _)
  obtain ⟨N, hN, hNw, hwN⟩ := hw.exists_inv hS
  have hpos : ∀ β, IsRealRoot (cartan (quiverOfGram G)) β → Nonneg β → 0 < ev (phiU sd u) (P *ᵥ β) := by
    intro β hβ hnn
    have hmem : P *ᵥ β ∈ WPos B w := by
      refine ⟨N *ᵥ (P *ᵥ β), ⟨hN.isRealRoot (isRealRoot_transport hS hcartan hcol hβ),
        fun j => ?_⟩, ?_⟩
      · rw [mulVec_mulVec, mulVec_eq_sum_simple]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg fun a _ => mul_nonneg (hnn a) ?_
        rw [← mulVec_mulVec, hP a, mulVec_mulVec, hNw, one_mulVec]
        simp only [simple, Pi.single_apply]; split_ifs <;> norm_num
      · rw [mulVec_mulVec, hwN, one_mulVec]
    rw [← hPos] at hmem
    exact hmem.2
  -- the Perron functionals of `Q₀` pulled back by `P`
  have hμp : ∀ y, (ellP sd ᵥ* toReal P) ⬝ᵥ (toReal (coxeter (quiverOfGram G)) *ᵥ y) =
      sd1.ρ * ((ellP sd ᵥ* toReal P) ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← toReal_mul, ← hcox, toReal_mul,
      ← mulVec_mulVec, ellP_coxeter hskew hup sd, hρ]
  have hμm : ∀ y, (ellM sd ᵥ* toReal P) ⬝ᵥ (toReal (coxeter (quiverOfGram G)) *ᵥ y) =
      sd1.ρ⁻¹ * ((ellM sd ᵥ* toReal P) ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← toReal_mul, ← hcox, toReal_mul,
      ← mulVec_mulVec, ellM_coxeter hskew hup sd, hρ]
  obtain ⟨cp, hcp⟩ := left_eig_eq_smul_ellP hQskew hQup sd1 hμp
  obtain ⟨cm, hcm⟩ := left_eig_eq_smul_ellM hQskew hQup sd1 hμm
  have hphi : ∀ v, ev (phiU sd u) (P *ᵥ v) = u * cm * ev (qF sd1) v - cp * ev (pF sd1) v := by
    intro v
    rw [ev_eq_dotProduct, ev_eq_dotProduct, ev_eq_dotProduct, vR_mulVec]
    simp only [phiU, qF, pF, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec, dotProduct_mulVec, hcp, hcm]
    simp only [smul_dotProduct, smul_eq_mul]; ring
  -- positivity on the preprojectives and preinjectives of `Q₁`
  have hA : ∀ x : ℤ × Fin n, x.1 ≤ 0 → cp * D1.uT sd1 x < u * cm := by
    intro x hx
    have h := hpos _ (D1.cls_tobj_isRealRoot hQskew hQup x) (D1.cls_mod_nonneg _ (D1.tobj_isMod hx))
    rw [hphi] at h
    have hq : 0 < ev (qF sd1) (D1.cls (D1.tobj x)) := D1.qv_tobj_pos sd1 hQskew hQup x
    have : cp * D1.uT sd1 x = cp * ev (pF sd1) (D1.cls (D1.tobj x)) / ev (qF sd1) (D1.cls (D1.tobj x)) := by
      simp only [DerivedModel.uT, DerivedModel.pv, DerivedModel.qv]; ring
    rw [this, div_lt_iff₀ hq]; linarith
  have hB : ∀ x : ℤ × Fin n, 1 ≤ x.1 → u * cm < cp * D1.uT sd1 x := by
    intro x hx
    have hnn : Nonneg (-D1.cls (D1.tobj x)) := by
      rw [← D1.cls_sh]; exact D1.cls_mod_nonneg _ (D1.sh_tobj_isMod hx)
    have h := hpos _ ((D1.cls_tobj_isRealRoot hQskew hQup x).neg (isCartanLike_cartan hQskew)) hnn
    rw [hphi, ev_neg, ev_neg] at h
    have hq : 0 < ev (qF sd1) (D1.cls (D1.tobj x)) := D1.qv_tobj_pos sd1 hQskew hQup x
    have : cp * D1.uT sd1 x = cp * ev (pF sd1) (D1.cls (D1.tobj x)) / ev (qF sd1) (D1.cls (D1.tobj x)) := by
      simp only [DerivedModel.uT, DerivedModel.pv, DerivedModel.qv]; ring
    rw [this, lt_div_iff₀ hq]; linarith
  have i0 : Fin n := ⟨0, pos_of_spectralData sd1⟩
  -- `c₊ > 0`
  have hcp0 : 0 < cp := by
    by_contra h0; push Not at h0
    have h1 := hB (1, i0) le_rfl
    have hu1 := D1.uT_pos sd1 hQskew hQup (1, i0)
    have hneg : u * cm < 0 := lt_of_lt_of_le h1 (mul_nonpos_of_nonpos_of_nonneg h0 hu1.le)
    set c := -(u * cm) / (1 - cp)
    have hc : 0 < c := div_pos (by linarith) (by linarith)
    obtain ⟨M0, hM0⟩ := D1.exists_level_lt sd1 hQskew hQup hc
    set x0 : ℤ × Fin n := (min M0 0, i0)
    have hx0 := hM0 x0 (min_le_left _ _)
    have h2 := hA x0 (min_le_right _ _)
    have h3 : cp * c ≤ cp * D1.uT sd1 x0 := mul_le_mul_of_nonpos_left hx0.le h0
    have h4 : u * cm ≤ cp * c := by
      simp only [c]; rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
    linarith
  -- `c₋ > 0`
  have hcm0 : 0 < cm := by
    have h := hA (0, i0) le_rfl
    have := D1.uT_pos sd1 hQskew hQup (0, i0)
    have : 0 < u * cm := lt_trans (mul_pos hcp0 this) h
    exact pos_of_mul_pos_right this hu.le
  refine ⟨u * cm / cp, div_pos (mul_pos hu hcm0) hcp0, fun x => ?_⟩
  constructor
  · intro h
    by_contra hx; push Not at hx
    have := hB x (by omega)
    rw [lt_div_iff₀ hcp0] at h; linarith
  · intro hx
    rw [lt_div_iff₀ hcp0]; linarith [hA x hx]

end QuiverMutation
