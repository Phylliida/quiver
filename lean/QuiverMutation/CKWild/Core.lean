import QuiverMutation.CKWild.Refl
import QuiverMutation.PortsT
import QuiverMutation.WildSmall
import QuiverMutation.ProperOrders

/-!
# Caldero–Keller, wild case: a slope reference in the class is a section quiver (blueprint M4–M6)

`docs/formalization-survey/ck-wild/BLUEPRINT.md`, Steps 2–7. Let `B⁰` be skew, upper labelled,
connected and wild, and let `R` be an upper labelled slope reference in its mutation class.

* **M4** (`isTransport_of_inLambda'` with `inLambda_refl_of_upper`): a basis `L e` of real roots of
  `B⁰`, whose reflections generate `W`, with Euler Gram matrix `companion R`. `isTransport_neg`.
* **M5** `axis_transport` (Lemma 2): `ℓ⁺_R = κ₊ ℓ⁺ ∘ L` and `-ℓ⁻_R = κ₋ ℓ⁻ ∘ L` with `κ₊κ₋ < 0`
  (`TF.transport`), hence `φ^R_{u₁} = κ₊ φ_u ∘ L` with `u = -u₁κ₋/κ₊ > 0`.
* **M6** `slopeRef_core`, `slopeRef_eq_secQ`: the standard basis of `R` is obtuse with positive
  heights for `φ^R_{u₁}` (`u₁` in the window of `R`, `axis_of_window`, `phi_simple_pos`), so Lemma R1
  (`TF.generic_of_obtuse`, `TF.prop_descent_terminal`) and Theorem M (`axis_chamber`,
  `SecFrame.sliceChamber`) identify `L e` with the slice basis of a section `k`; reading off the
  Gram matrix gives `R = relabel τ (secQ B⁰ k)`.
-/

namespace QuiverMutation

namespace CKWild

open Matrix

variable {n : ℕ}

lemma ck_bil_simple (S : Mat n) (a b : Fin n) : bil S (simple a) (simple b) = S a b := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- Negating a transport map keeps the transport data. -/
lemma isTransport_neg {B U L : Mat n} (hskew : IsSkew B) (h : IsTransport B U L) :
    IsTransport B U (-L) := by
  obtain ⟨hgram, hroots, hgen⟩ := h
  have hS := isCartanLike_cartan hskew
  refine ⟨by rw [gram_neg]; exact hgram, fun a => ?_, fun k => ?_⟩
  · rw [neg_mulVec]; exact (hroots a).neg hS
  · refine IsWgen.of_gens (gs := fun a => L *ᵥ simple a) (fun b => ?_) (hgen k)
    have : reflMat (cartan B) (L *ᵥ simple b) = reflMat (cartan B) ((-L) *ᵥ simple b) := by
      rw [neg_mulVec, reflMat_neg]
    rw [this]; exact IsWgen.gen b

/-- **Lemma 2** of the blueprint, raw form: the Perron functionals of `R` pulled back along a
transport map `L` from `B`, with opposite signs of the two factors. -/
lemma axis_transport {B R L : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n)
    (hskR : IsSkew R) (hupR : UpperLabelled R) (hconnR : IsConnected R) (hwildR : IsWild R)
    (sdR : SpectralData R) (hgram : Lᵀ * companion B * L = companion R) :
    ∃ κp κm : ℝ, κp * κm < 0 ∧ (∀ z, ellP sdR ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z))) ∧
      ∀ z, (-ellM sdR) ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z)) := by
  set U := companion R with hUdef
  have hU : IsUnitri U := companion_isUnitri R
  have hcartR : cartan R = U + Uᵀ := cartan_eq_companion_add hskR hupR
  have hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hU hgram
    show reflProd (cartan B) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have hpoly : coxPoly ℂ B = coxPoly ℂ R := coxPoly_eq_of_gram hskew hup hskR hupR hgram
  have hρ : sd.ρ = sdR.ρ := rho_eq_of_coxPoly_eq hpoly sd sdR
  have hcoxR : reflProd (U + Uᵀ) simple = coxeter R := by rw [coxeter, hcartR]
  have hp : ∀ x, ellP sdR ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) =
      sd.ρ * (ellP sdR ⬝ᵥ x) := by
    intro x; rw [hcoxR, ellP_coxeter hskR hupR sdR, hρ]
  have hm : ∀ x, (-ellM sdR) ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * ((-ellM sdR) ⬝ᵥ x) := by
    intro x; rw [hcoxR, neg_dotProduct, neg_dotProduct, ellM_coxeter hskR hupR sdR, hρ]; ring
  set x0 := sdR.ym - sdR.yp with hx0def
  have hx0 : ∀ z, (ellP sdR + -ellM sdR) ⬝ᵥ z = chiR U x0 z := by
    intro z
    rw [add_dotProduct, neg_dotProduct, ellP_dot, ellM_dot]
    simp only [chiR, x0, sub_dotProduct]
    ring
  have hρ1 := sdR.one_lt
  have hiso_m : chiR U sdR.ym sdR.ym = 0 :=
    chiR_self_eig_zero hskR hupR (by
      have : sdR.ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
      have h0 : 0 < sdR.ρ⁻¹ := inv_pos.2 (by linarith)
      nlinarith) sdR.ym_eig
  have hiso_p : chiR U sdR.yp sdR.yp = 0 :=
    chiR_self_eig_zero hskR hupR (by nlinarith) sdR.yp_eig
  have hcross : chiR U sdR.yp sdR.ym = -sdR.ρ * chiR U sdR.ym sdR.yp := by
    have := ellM_ym_eq hskR hupR sdR
    rwa [ellM_dot, ellP_dot] at this
  have hpp := ellP_yp_pos_comb hskR hupR hconnR hwildR sdR
  rw [ellP_dot] at hpp
  have hpos : 0 < chiR U x0 x0 := by
    have e : chiR U x0 x0 = chiR U sdR.ym sdR.ym - chiR U sdR.ym sdR.yp -
        chiR U sdR.yp sdR.ym + chiR U sdR.yp sdR.yp := by
      simp only [chiR, x0, mulVec_sub, dotProduct_sub, sub_dotProduct]
      ring
    rw [e, hiso_m, hiso_p, hcross]
    nlinarith
  exact TF.transport hskew hup hconn hwild sd i0 hgram hU hcox hp hm hx0 hpos

/-- **Steps 5–7** of the blueprint, general form: let `L` be transport data from `B` for the
companion of an upper labelled `R`, and let `ψ = η · (φ_u ∘ L)` (`η, u > 0`) be positive on the
standard basis. Then the standard basis is an obtuse terminal end of the descent, so (Lemma R1,
Theorem M) `L e` is the slice basis of a section `k`, and `R` is a relabelling of `secQ B k`. -/
theorem transport_secQ {B R L : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n)
    (hskR : IsSkew R) (hupR : UpperLabelled R) (hL : IsTransport B (companion R) L)
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    (hposψ : ∀ a, 0 < ev ψ (simple a)) :
    ∃ (k : Fin n → ℤ) (τ : Equiv.Perm (Fin n)), IsSection B k ∧ R = relabel τ (secQ B k) := by
  obtain ⟨hgram, hroots, hgen⟩ := hL
  set U := companion R with hUdef
  have hU : IsUnitri U := companion_isUnitri R
  -- the start basis is the standard basis, obtuse and terminal
  set Γ : Fin n → Vec n := fun a => normPos ψ (simple a) with hΓdef
  have hΓe : Γ = simple := by
    funext a
    simp only [Γ, normPos]
    rw [if_neg (not_lt.2 (hposψ a).le)]
  have hcartR : U + Uᵀ = cartan R := (cartan_eq_companion_add hskR hupR).symm
  have hobt : ∀ i j, i ≠ j → bil (U + Uᵀ) (Γ i) (Γ j) ≤ 0 := by
    intro i j hij
    rw [hΓe, hcartR, ck_bil_simple]
    simp only [cartan, if_neg hij]
    exact neg_nonpos.2 (abs_nonneg _)
  have hterm : ∀ Γ', ¬ DStep (U + Uᵀ) ψ Γ Γ' := by
    intro Γ' h
    cases h with
    | step i j hij hα _ => exact absurd hα (not_lt.2 (hobt i j hij))
  have hposΓ : ∀ i, 0 < ev ψ (Γ i) := fun i => by rw [hΓe]; exact hposψ i
  have hreach : Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ :=
    .refl
  -- Lemma R1: `u` is generic and `L e` is the simple system of the chamber of `φ_u`
  have hg := TF.generic_of_obtuse hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hψ
    hreach hposΓ hobt
  obtain ⟨w, π, hw, hP, hπ⟩ := TF.prop_descent_terminal hskew hup hconn hwild sd i0 hgram hU
    hroots hgen hη hu hg hψ hreach hterm
  -- Theorem M at `u`
  obtain ⟨k, w', hk, -, hw'f, -, hP', -⟩ := axis_chamber hskew hup hconn hwild sd hu hg
  set σ' := Tuple.sort (secKey k) with hσ'
  obtain ⟨⟨hw', hG1, -, -⟩, hq⟩ := hw'f.sliceChamber hskew hup hk
  obtain ⟨τ, hτ⟩ := exists_perm_of_simple hskew hw
    (simple_system_unique hskew hw hw' (hP.symm.trans hP'))
  set π' : Equiv.Perm (Fin n) := σ'.trans (τ.symm.trans π.symm) with hπ'
  have hLΓ : ∀ a, L *ᵥ Γ (π' a) = w' *ᵥ simple (σ' a) := by
    intro a
    have := hπ (π' a)
    simp only [π', Equiv.trans_apply, Equiv.apply_symm_apply] at this ⊢
    rw [this, hτ, Equiv.apply_symm_apply]
  -- read off the quiver
  set G := (colMat fun a => w' *ᵥ simple (σ' a))ᵀ * companion B *
    colMat fun a => w' *ᵥ simple (σ' a) with hGdef
  have hGent : ∀ a b, G a b = U (π' a) (π' b) := by
    intro a b
    simp only [G]
    rw [transpose_colMat_mul_mul_apply, ← hLΓ a, ← hLΓ b, bil_mulVec_mulVec, hgram, hΓe,
      ck_bil_simple]
  have hGR : quiverOfGram G = relabel π' R := by
    rw [quiverOfGram_eq hG1]
    ext a b
    simp only [sub_apply, transpose_apply, hGent, relabel_apply]
    conv_rhs => rw [skew_eq_companion hskR]
    simp only [sub_apply, transpose_apply, U]
  rw [hGR] at hq
  refine ⟨k, π'.symm.trans σ', hk, ?_⟩
  rw [← relabel_relabel, ← hq, relabel_symm]

/-- **Steps 4–7** of the blueprint (with `κ₊ > 0`): at a slope reference `R` the window gives a
functional `φ^R_{u₁} = κ₊ φ_u ∘ L` positive on the standard basis (`transport_secQ`). -/
theorem slopeRef_core {B R L : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n)
    (hskR : IsSkew R) (hupR : UpperLabelled R) (hconnR : IsConnected R) (hwildR : IsWild R)
    (sdR : SpectralData R) (hwin : ∀ a b, ratY sdR b < sdR.ρ ^ 2 * ratY sdR a)
    (hL : IsTransport B (companion R) L) {κp κm : ℝ} (hκ : κp * κm < 0) (hκp : 0 < κp)
    (hlp : ∀ z, ellP sdR ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z)))
    (hlm : ∀ z, (-ellM sdR) ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z))) :
    ∃ (k : Fin n → ℤ) (τ : Equiv.Perm (Fin n)), IsSection B k ∧ R = relabel τ (secQ B k) := by
  -- the window of the slope reference
  obtain ⟨u1, hu1, hu1gen, hu1std⟩ := axis_of_window hskR hupR sdR hwin
  have hposR : ∀ a, 0 < ev (phiU sdR u1) (simple a) :=
    phi_simple_pos hskR hupR hconnR hwildR sdR hu1gen hu1std
  have hκm : κm < 0 := by nlinarith
  set u := -(u1 * κm) / κp with hudef
  have hu : 0 < u := div_pos (by nlinarith) hκp
  -- `φ^R_{u₁} = κ₊ · (φ_u ∘ L)`
  have hψ : ∀ v : Vec n, ev (phiU sdR u1) v = κp * ev (phiU sd u) (L *ᵥ v) := by
    intro v
    rw [ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec]
    have h1 : phiU sdR u1 ⬝ᵥ vR v = ellP sdR ⬝ᵥ vR v + u1 * ((-ellM sdR) ⬝ᵥ vR v) := by
      simp only [phiU, qF, pF, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul]
      ring
    rw [h1, hlp, hlm]
    simp only [phiU, qF, pF, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul, u]
    field_simp
    ring
  exact transport_secQ hskew hup hconn hwild sd i0 hskR hupR hL hκp hu hψ hposR

/-- **Steps 2–7** of the blueprint: an upper labelled slope reference `R` in the mutation class of
a connected wild upper labelled `B` is a relabelled section quiver of `B`. -/
theorem slopeRef_eq_secQ {B R : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B)
    (hskR : IsSkew R) (hupR : UpperLabelled R) (hconnR : IsConnected R) (hwildR : IsWild R)
    (sdR : SpectralData R) (hwin : ∀ a b, ratY sdR b < sdR.ρ ^ 2 * ratY sdR a)
    (hmut : MutEquiv B R) :
    ∃ (k : Fin n → ℤ) (τ : Equiv.Perm (Fin n)), IsSection B k ∧ R = relabel τ (secQ B k) := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  have hn := pos_of_spectralData sd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have i0 : Fin (m + 1) := 0
  obtain ⟨ks, π, hks⟩ := hmut
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew hup hks (inLambda_refl_of_upper hskR hupR)
  have hUR : companionAt R (Equiv.refl _) = companion R := by
    have : relabel (Equiv.refl (Fin (m + 1))) R = R := by ext a b; rfl
    rw [companionAt, this]
  rw [hUR] at hL
  obtain ⟨κp, κm, hκ, hlp, hlm⟩ :=
    axis_transport hskew hup hconn hwild sd i0 hskR hupR hconnR hwildR sdR hL.1
  have hκp0 : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  rcases lt_or_gt_of_ne hκp0 with hneg | hpos
  · refine slopeRef_core hskew hup hconn hwild sd i0 hskR hupR hconnR hwildR sdR hwin
      (isTransport_neg hskew hL) (κp := -κp) (κm := -κm) (by nlinarith) (by linarith)
      (fun z => ?_) (fun z => ?_)
    · rw [hlp z, toReal_neg, neg_mulVec, dotProduct_neg]; ring
    · rw [hlm z, toReal_neg, neg_mulVec, dotProduct_neg]; ring
  · exact slopeRef_core hskew hup hconn hwild sd i0 hskR hupR hconnR hwildR sdR hwin hL hκ hpos
      hlp hlm

end CKWild

end QuiverMutation
