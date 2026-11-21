import QuiverMutation.ChainCore
import QuiverMutation.SlopeRef

/-!
# Theorem `chain`: the certifying classes form a chain

Writeup Theorem `chain`, which assumes Theorem M (here the theorem `DerivedModel.theoremM`). The set
`G(o)` is stated intrinsically, from the Perron vectors of `o` (writeup Lemma `gset`): with
`λ±(e_x) = Σ_y z^±_y X_O(y, x)`, `G(o) ≠ ∅` means that some `θ > 0` makes `θλ₊ + λ₋` nonzero on
every `e_x`, with a sign pattern that satisfies `StOk` up to a global sign (`GNonI`).

* `gnonI_iff_frame`: for a frame `L` of `o`, `θλ₊ + λ₋` is a nonzero multiple of `φ_u ∘ L` with
  `u = -a/(θb)`, where `z^{L,±} = a z⁺, b z⁻` and `ab < 0` by the normalization. So `GNonI` is the
  reference condition `GNon` of `ChainCore.lean` for every reference.
* `gnonI_congr`: `GNonI` depends only on the class of `o`.
* `chain`: for a connected wild acyclic `Q₀`, `B'` in its mutation class, `o⁺ ∈ Λ(B')` with a
  positive `ρ`-Perron vector and a normalized Perron pair `(z⁺, z⁻)` at `o⁺`: an order `o ∈ Λ(B')`
  has `G(o) ≠ ∅` iff its orientation is `O⁺ ⊕ cut(J)` for an initial segment `J` of `(V_tr, r)`.
  The proof runs `chain_sub`/`chain_sup` at a slope reference (`slopeRef_exists`).

Class level (axiom-removal milestone M-A7): `gnonI_iff_frame_cls`, `gnon_iff_gnonI_cls` carry the
proofs (the model versions call them), and `chain` runs `chain_sub_cls`/`chain_sup_cls`, so neither
a derived nor a cluster category (nor any axiom) is used.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `λ(e_x) = Σ_y z_y X_O(y, x)`: the functional `χ_U(z, -)` in vertex coordinates. -/
noncomputable def lamV (B : Mat n) (o : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (x : Fin n) : ℝ :=
  ∑ y, z y * (compV B o y x : ℝ)

/-- **`G(o) ≠ ∅`** (writeup Lemma `gset`), for a pair `(z⁺, z⁻)` of Perron vectors of `o`. -/
def GNonI (B : Mat n) (o : Equiv.Perm (Fin n)) (zp zm : Fin n → ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ (∀ x, θ * lamV B o zp x + lamV B o zm x ≠ 0) ∧ ∃ g : ℤ, (g = 1 ∨ g = -1) ∧
    StOk (companionAt B o)
      (fun a => g * if 0 < θ * lamV B o zp (o a) + lamV B o zm (o a) then 1 else -1)

/-! ### Class invariance -/

lemma stOk_congr {B : Mat n} {o o' : Equiv.Perm (Fin n)} (h : SameOr B o o') (s : Fin n → ℤ)
    (hst : StOk (companionAt B o) (fun a => s (o a))) :
    StOk (companionAt B o') (fun a => s (o' a)) := by
  intro a b hab
  have he : companionAt B o' a b = compV B o (o' a) (o' b) := by
    rw [compV_congr h, compV_eq_companionAt]; simp
  rw [he]
  have hne : o' a ≠ o' b := fun h' => hab.ne (o'.injective h')
  by_cases hB0 : B (o' a) (o' b) = 0
  · have : compV B o (o' a) (o' b) = 0 := by
      unfold compV; rw [if_neg hne]; split_ifs <;> simp [hB0]
    rw [this]; exact ⟨fun _ => le_rfl, fun _ _ => rfl⟩
  · have hlt : opos o (o' a) < opos o (o' b) := by
      rw [h _ _ hB0]; simp only [opos, Equiv.symm_apply_apply]; exact hab
    have h2 := hst (o.symm (o' a)) (o.symm (o' b)) hlt
    rw [← compV_eq_companionAt] at h2
    simpa only [Equiv.apply_symm_apply] using h2

/-- `G(o) ≠ ∅` depends only on the class of `o`. -/
lemma gnonI_congr {B : Mat n} {o o' : Equiv.Perm (Fin n)} (h : SameOr B o o')
    (zp zm : Fin n → ℝ) : GNonI B o zp zm → GNonI B o' zp zm := by
  rintro ⟨θ, hθ, hne, g, hg, hst⟩
  have hl : lamV B o = lamV B o' := by funext z x; simp [lamV, compV_congr h]
  refine ⟨θ, hθ, fun x => by rw [← hl]; exact hne x, g, hg, ?_⟩
  rw [← hl]
  exact stOk_congr h (fun x => g * if 0 < θ * lamV B o zp x + lamV B o zm x then 1 else -1) hst

/-! ### `G(o)` from a frame -/

lemma sgn_mul_eq {K t : ℝ} (hK : K ≠ 0) (ht : t ≠ 0) :
    (if 0 < K * t then (1 : ℤ) else -1) = (if 0 < K then 1 else -1) * (if 0 < t then 1 else -1) := by
  rcases lt_or_gt_of_ne hK with h1 | h1 <;> rcases lt_or_gt_of_ne ht with h2 | h2
  · simp [mul_pos_of_neg_of_neg h1 h2, not_lt.2 h1.le, not_lt.2 h2.le]
  · simp [not_lt.2 (mul_neg_of_neg_of_pos h1 h2).le, not_lt.2 h1.le, h2]
  · simp [not_lt.2 (mul_neg_of_pos_of_neg h1 h2).le, h1, not_lt.2 h2.le]
  · simp [mul_pos h1 h2, h1, h2]

lemma sgn_sq (K : ℝ) : (if 0 < K then (1 : ℤ) else -1) * (if 0 < K then 1 else -1) = 1 := by
  split_ifs <;> norm_num

lemma sgn_pm (K : ℝ) : (if 0 < K then (1 : ℤ) else -1) = 1 ∨ (if 0 < K then (1 : ℤ) else -1) = -1 := by
  split_ifs <;> simp

lemma chiR_simple (U : Mat n) (z : Fin n → ℝ) (c : Fin n) :
    chiR U z (vR (simple c)) = ∑ b, z b * (U b c : ℝ) := by
  simp [chiR, dotProduct, mulVec, toReal, vR, simple, Pi.single_apply]

/-- `a λ(e_c) = χ_U(z_L, e_c)` when the frame vector `z_L` (positions) is `a z` (vertices). -/
lemma lamV_of_frame {B' : Mat n} {o : Equiv.Perm (Fin n)} {z : Fin n → ℝ} {zL : Fin n → ℝ}
    {a : ℝ} (ha : (fun x => zL (o.symm x)) = a • z) (c : Fin n) :
    a * lamV B' o z (o c) = chiR (companionAt B' o) zL (vR (simple c)) := by
  rw [chiR_simple, lamV, Finset.mul_sum,
    ← Equiv.sum_comp o.symm (fun b => zL b * ((companionAt B' o b c : ℤ) : ℝ))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := congrFun ha y
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [compV_eq_companionAt, Equiv.symm_apply_apply, ← mul_assoc, ← h1]

/-- **`G(o)` from a frame** (class level; no derived or cluster category). For a frame `L` of `o`
and a normalized Perron pair at `o`, the intrinsic condition `G(o) ≠ ∅` is the reference condition
on `φ_u ∘ L` for some `u > 0`. -/
theorem gnonI_iff_frame_cls {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L)
    {zp zm : Fin n → ℝ} (hzp : IsPerronVec B' o sd.ρ zp) (hzm : IsPerronVec B' o sd.ρ⁻¹ zm)
    (hzp0 : zp ≠ 0) (hzm0 : zm ≠ 0) (hnorm : NormPV B' o zp zm) :
    GNonI B' o zp zm ↔ ∃ u : ℝ, 0 < u ∧ (∀ a, ev (phiU sd u) (L *ᵥ simple a) ≠ 0) ∧
      ∃ g : ℤ, (g = 1 ∨ g = -1) ∧
        StOk (companionAt B' o)
          (fun a => g * if 0 < ev (phiU sd u) (L *ᵥ simple a) then 1 else -1) := by
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  obtain ⟨z1, hz1, hP1⟩ := perron_of_frame_plus hskew hup sd hL.1 1
  obtain ⟨z2, hz2, hP2⟩ := perron_of_frame_minus hskew hup sd hL.1 1
  obtain ⟨a, ha⟩ := perron_line hskew hup sd hL hP1 hzp hzp0
  obtain ⟨b, hb⟩ := perron_line_minus hskew hup sd hL hP2 hzm hzm0
  -- `ab < 0`
  have hX := ellP_yp_pos_comb hskew hup hconn hwild sd
  have hρ1 := sd.one_lt
  have hab : a * b < 0 := by
    have e := normSum_pos B' o z1 z2
    rw [norm_pair hskew hup sd hU hL.1 hz1 hz2] at e
    have e2 : ∑ x, ∑ y, z1 (o.symm x) * (((compV B' o x y : ℤ) : ℝ) + ((compV B' o y x : ℤ) : ℝ)) *
        z2 (o.symm y) = a * b * ∑ x, ∑ y, zp x *
          (((compV B' o x y : ℤ) : ℝ) + ((compV B' o y x : ℤ) : ℝ)) * zm y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      have h1 := congrFun ha x
      have h2 := congrFun hb y
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]; ring
    rw [e2] at e
    unfold NormPV at hnorm
    have hneg : 1 * 1 * (1 - sd.ρ) * (ellP sd ⬝ᵥ sd.yp) < 0 := by nlinarith
    rw [← e] at hneg
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc hnorm.le]
  have hab0 : a * b ≠ 0 := hab.ne
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  -- `a λ₊(e_c) = -p(L e_c)`, `b λ₋(e_c) = -q(L e_c)`
  have hlp : ∀ c, a * lamV B' o zp (o c) = -ev (pF sd) (L *ᵥ simple c) := by
    intro c
    rw [lamV_of_frame ha, hz1, one_mul, ← vR_mulVec, ev_eq_dotProduct, pF, neg_dotProduct, neg_neg]
  have hlm : ∀ c, b * lamV B' o zm (o c) = -ev (qF sd) (L *ᵥ simple c) := by
    intro c
    rw [lamV_of_frame hb, hz2, one_mul, ← vR_mulVec, ev_eq_dotProduct, qF, neg_dotProduct, neg_neg]
  -- `θλ₊ + λ₋ = K φ_u` when `θ b u = -a`
  have hval : ∀ θ u : ℝ, θ * b * u = -a → ∀ c,
      θ * lamV B' o zp (o c) + lamV B' o zm (o c) =
        b * θ / (a * b) * ev (phiU sd u) (L *ᵥ simple c) := by
    intro θ u hθu c
    have h1 := hlp c
    have h2 := hlm c
    have key : a * b * (θ * lamV B' o zp (o c) + lamV B' o zm (o c)) =
        b * θ * ev (phiU sd u) (L *ᵥ simple c) := by
      rw [ev_phiU]
      linear_combination (b * θ) * h1 + a * h2 - ev (qF sd) (L *ᵥ simple c) * hθu
    rw [div_mul_eq_mul_div, eq_div_iff hab0, mul_comm]
    exact key
  constructor
  · rintro ⟨θ, hθ, hne, g, hg, hst⟩
    set u := -a / (θ * b) with hu
    have hu0 : 0 < u := by
      rw [hu, show -a / (θ * b) = -(a * b) / (θ * b ^ 2) by field_simp]
      exact div_pos (by linarith) (by positivity)
    have hθu : θ * b * u = -a := by rw [hu]; field_simp
    set K := b * θ / (a * b)
    have hK : K ≠ 0 := div_ne_zero (mul_ne_zero hb0 hθ.ne') hab0
    have hφ : ∀ c, ev (phiU sd u) (L *ᵥ simple c) ≠ 0 := fun c h => by
      have := hval θ u hθu c; rw [h, mul_zero] at this; exact hne _ this
    refine ⟨u, hu0, hφ, g * (if 0 < K then 1 else -1), ?_, ?_⟩
    · rcases hg with rfl | rfl <;> rcases sgn_pm K with h | h <;> rw [h] <;> norm_num
    · have hfun : (fun c => g * if 0 < θ * lamV B' o zp (o c) + lamV B' o zm (o c) then 1 else -1) =
          (fun c => g * (if 0 < K then 1 else -1) *
            if 0 < ev (phiU sd u) (L *ᵥ simple c) then 1 else -1) := by
        funext c
        rw [hval θ u hθu c, sgn_mul_eq hK (hφ c), mul_assoc]
      rw [← hfun]; exact hst
  · rintro ⟨u, hu0, hφ, g, hg, hst⟩
    set θ := -a / (u * b) with hθ
    have hθ0 : 0 < θ := by
      rw [hθ, show -a / (u * b) = -(a * b) / (u * b ^ 2) by field_simp]
      exact div_pos (by linarith) (by positivity)
    have hθu : θ * b * u = -a := by rw [hθ]; field_simp
    set K := b * θ / (a * b)
    have hK : K ≠ 0 := div_ne_zero (mul_ne_zero hb0 hθ0.ne') hab0
    refine ⟨θ, hθ0, fun x => ?_, g * (if 0 < K then 1 else -1), ?_, ?_⟩
    · have := hval θ u hθu (o.symm x)
      rw [Equiv.apply_symm_apply] at this
      rw [this]; exact mul_ne_zero hK (hφ _)
    · rcases hg with rfl | rfl <;> rcases sgn_pm K with h | h <;> rw [h] <;> norm_num
    · have hfun : (fun c => g * (if 0 < K then 1 else -1) *
            if 0 < θ * lamV B' o zp (o c) + lamV B' o zm (o c) then 1 else -1) =
          (fun c => g * if 0 < ev (phiU sd u) (L *ᵥ simple c) then 1 else -1) := by
        funext c
        rw [hval θ u hθu c, sgn_mul_eq hK (hφ c), ← mul_assoc, mul_assoc g, sgn_sq, mul_one]
      rw [hfun]; exact hst

/-- The reference condition `GNon` is the intrinsic `G(o) ≠ ∅`, for every reference (class
level). -/
theorem gnon_iff_gnonI_cls {m : ℕ} {B0 : Mat (m + 1)} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    {B' : Mat (m + 1)} {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o) {zp zm : Fin (m + 1) → ℝ}
    (hzp : IsPerronVec B' o sd.ρ zp) (hzm : IsPerronVec B' o sd.ρ⁻¹ zm) (hzp0 : zp ≠ 0)
    (hzm0 : zm ≠ 0) (hnorm : NormPV B' o zp zm) :
    GNon B0 sd B' o ↔ GNonI B' o zp zm := by
  constructor
  · rintro ⟨L, hL, rest⟩
    exact (gnonI_iff_frame_cls hskew hup hconn hwild sd hL hzp hzm hzp0 hzm0 hnorm).2 rest
  · intro h
    obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew hup hks ho
    exact ⟨L, hL, (gnonI_iff_frame_cls hskew hup hconn hwild sd hL hzp hzm hzp0 hzm0 hnorm).1 h⟩

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

include D in
/-- **`G(o)` from a frame.** For a frame `L` of `o` and a normalized Perron pair at `o`, the
intrinsic condition `G(o) ≠ ∅` is the reference condition on `φ_u ∘ L` for some `u > 0` (model
version of `gnonI_iff_frame_cls`). -/
theorem gnonI_iff_frame (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L)
    {zp zm : Fin n → ℝ} (hzp : IsPerronVec B' o sd.ρ zp) (hzm : IsPerronVec B' o sd.ρ⁻¹ zm)
    (hzp0 : zp ≠ 0) (hzm0 : zm ≠ 0) (hnorm : NormPV B' o zp zm) :
    GNonI B' o zp zm ↔ ∃ u : ℝ, 0 < u ∧ (∀ a, ev (phiU sd u) (L *ᵥ simple a) ≠ 0) ∧
      ∃ g : ℤ, (g = 1 ∨ g = -1) ∧
        StOk (companionAt B' o)
          (fun a => g * if 0 < ev (phiU sd u) (L *ᵥ simple a) then 1 else -1) := by
  exact gnonI_iff_frame_cls hskew hup hconn hwild sd hL hzp hzm hzp0 hzm0 hnorm

-- `D` and `i0` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- The reference condition `GNon` is the intrinsic `G(o) ≠ ∅`, for every reference (model version
of `gnon_iff_gnonI_cls`). -/
theorem gnon_iff_gnonI {m : ℕ} {B0 : Mat (m + 1)} (D : DerivedModel B0) (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (i0 : Fin (m + 1)) {B' : Mat (m + 1)} {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o) {zp zm : Fin (m + 1) → ℝ}
    (hzp : IsPerronVec B' o sd.ρ zp) (hzm : IsPerronVec B' o sd.ρ⁻¹ zm) (hzp0 : zp ≠ 0)
    (hzm0 : zm ≠ 0) (hnorm : NormPV B' o zp zm) :
    GNon B0 sd B' o ↔ GNonI B' o zp zm := by
  exact gnon_iff_gnonI_cls hskew hup hconn hwild sd hks ho hzp hzm hzp0 hzm0 hnorm

/-- Every order with a frame has a normalized Perron pair. -/
theorem exists_normPair (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hgram : Lᵀ * companion B0 * L = companionAt B' o) :
    ∃ zp zm : Fin n → ℝ, IsPerronVec B' o sd.ρ zp ∧ IsPerronVec B' o sd.ρ⁻¹ zm ∧ zp ≠ 0 ∧
      zm ≠ 0 ∧ NormPV B' o zp zm := by
  have hU : IsUnitri (companionAt B' o) := companion_isUnitri _
  obtain ⟨z1, hz1, hP1⟩ := perron_of_frame_plus hskew hup sd hgram 1
  obtain ⟨z2, hz2, hP2⟩ := perron_of_frame_minus hskew hup sd hgram 1
  have hX := ellP_yp_pos_comb hskew hup hconn hwild sd
  have hρ1 := sd.one_lt
  have e := normSum_pos B' o z1 z2
  rw [norm_pair hskew hup sd hU hgram hz1 hz2] at e
  have hneg : 1 * 1 * (1 - sd.ρ) * (ellP sd ⬝ᵥ sd.yp) < 0 := by nlinarith
  rw [← e] at hneg
  refine ⟨fun x => z1 (o.symm x), (-1 : ℝ) • fun x => z2 (o.symm x), hP1, hP2.smul _, ?_, ?_, ?_⟩
  · intro h
    have h' : ∀ x, z1 (o.symm x) = 0 := fun x => congrFun h x
    simp [h'] at hneg
  · intro h
    have h' : ∀ x, z2 (o.symm x) = 0 := fun x => by
      have := congrFun h x; simpa using this
    simp [h'] at hneg
  · unfold NormPV
    have : ∑ x, ∑ y, z1 (o.symm x) * (((compV B' o x y : ℤ) : ℝ) + ((compV B' o y x : ℤ) : ℝ)) *
        ((-1 : ℝ) • fun x => z2 (o.symm x)) y = -(∑ x, ∑ y, z1 (o.symm x) *
          (((compV B' o x y : ℤ) : ℝ) + ((compV B' o y x : ℤ) : ℝ)) * z2 (o.symm y)) := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [this]; linarith

end DerivedModel

/-! ### Theorem `chain` -/

-- `hzm0` is implied by `hnorm` and not needed by the class-level proof; the statement is kept.
set_option linter.unusedVariables false in
/-- **Theorem `chain`.** Let `Q₀` be connected, wild and acyclic, `B'` in its mutation class,
`o⁺ ∈ Λ(B')` with a positive `ρ`-Perron vector `z⁺` and a normalized Perron pair `(z⁺, z⁻)`, so that
`V_tr = {z⁺z⁻ < 0}` and `r = |z⁺/z⁻|`. For `o ∈ Λ(B')` and any normalized Perron pair `(z'⁺, z'⁻)`
at `o`: `G(o) ≠ ∅` iff the orientation of `o` is `O⁺ ⊕ cut(J)` for an initial segment `J` of
`(V_tr, r)`. With `initSeg_card_le` there are at most `n + 1` such classes.
No axiom is used (class-level proof: `chain_sub_cls`, `chain_sup_cls`). -/
theorem chain {m : ℕ} {Q0 : Mat (m + 1)} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hwild : IsWild Q0) (sdQ : SpectralData Q0) {B' : Mat (m + 1)}
    (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks Q0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sdQ.ρ zp)
    (hzm : IsPerronVec B' op sdQ.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x) (hzm0 : zm ≠ 0)
    (hnorm : NormPV B' op zp zm) {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o)
    {zp' zm' : Fin (m + 1) → ℝ} (hzp' : IsPerronVec B' o sdQ.ρ zp')
    (hzm' : IsPerronVec B' o sdQ.ρ⁻¹ zm') (hzp'0 : zp' ≠ 0) (hzm'0 : zm' ≠ 0)
    (hnorm' : NormPV B' o zp' zm') :
    GNonI B' o zp' zm' ↔ ∃ J, IsInitSeg zp zm J ∧ CutOr B' o op J := by
  obtain ⟨B0, sd0, h0s, h0u, h0c, h0w, hρ, hmut, hsort, hwin⟩ :=
    slopeRef_exists hskew hup hconn hwild sdQ
  obtain ⟨ks0, π0, hks0⟩ := hmut.trans ⟨ks, π, hks⟩
  rw [← hρ] at hzp hzm hzp' hzm'
  have hρsq : 0 < sd0.ρ ^ 2 := by have := sd0.one_lt; positivity
  have hsortU : ∀ a b : Fin (m + 1), a ≤ b → tu sd0 (0, a) ≤ tu sd0 (0, b) := fun a b hab => by
    rw [tu_zero h0s h0u, tu_zero h0s h0u]
    exact mul_le_mul_of_nonneg_left (hsort a b hab) (inv_pos.2 hρsq).le
  have hwinU : ∀ a b : Fin (m + 1), tu sd0 (0, b) < sd0.ρ ^ 2 * tu sd0 (0, a) := fun a b => by
    rw [tu_zero h0s h0u, tu_zero h0s h0u, mul_inv_cancel_left₀ hρsq.ne', inv_mul_lt_iff₀ hρsq]
    exact hwin a b
  constructor
  · intro hG
    exact chain_sub_cls h0s h0u h0c h0w sd0 0 hsortU hwinU hB' hks0 hop hzp hzm hpos hnorm ho
      ((gnon_iff_gnonI_cls h0s h0u h0c h0w sd0 hks0 ho hzp' hzm' hzp'0 hzm'0 hnorm').2 hG)
  · rintro ⟨J, hJ, hcut⟩
    obtain ⟨o', ho', hG', hcut'⟩ :=
      chain_sup_cls h0s h0u h0c h0w sd0 0 hsortU hwinU hB' hks0 hop hzp hzm hpos hnorm hJ
    have hsame : SameOr B' o' o := fun v w hvw => by
      have h1 := hcut v w hvw
      have h2 := hcut' v w hvw
      tauto
    have hc := compV_congr hsame
    have hzp'' : IsPerronVec B' o' sd0.ρ zp' := by unfold IsPerronVec; rw [hc]; exact hzp'
    have hzm'' : IsPerronVec B' o' sd0.ρ⁻¹ zm' := by unfold IsPerronVec; rw [hc]; exact hzm'
    have hnorm'' : NormPV B' o' zp' zm' := by unfold NormPV; rw [hc]; exact hnorm'
    exact gnonI_congr hsame zp' zm'
      ((gnon_iff_gnonI_cls h0s h0u h0c h0w sd0 hks0 ho' hzp'' hzm'' hzp'0 hzm'0 hnorm'').1 hG')

/-- Every `o ∈ Λ(B')` has a normalized Perron pair, so `G(o)` is defined for every order of
`Λ(B')`. -/
theorem exists_normPair' {m : ℕ} {Q0 : Mat (m + 1)} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hwild : IsWild Q0) (sdQ : SpectralData Q0) {B' : Mat (m + 1)}
    {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks Q0 = relabel π B') {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o) :
    ∃ zp zm : Fin (m + 1) → ℝ, IsPerronVec B' o sdQ.ρ zp ∧ IsPerronVec B' o sdQ.ρ⁻¹ zm ∧
      zp ≠ 0 ∧ zm ≠ 0 ∧ NormPV B' o zp zm := by
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew hup hks ho
  exact DerivedModel.exists_normPair hskew hup hconn hwild sdQ 0 hL.1

end QuiverMutation
