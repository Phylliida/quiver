import QuiverMutation.WalkT

/-!
# Transport, genericity and the descent without representation theory

Ports of `Transport.transport`, `Genericity.lean` and `DescentSeed.lean` to the combinatorial
transjective component: `u = tu`; genericity and finiteness of inversion sets of `φ_u` come from
Theorem 2 (`axis_chamber`), Lemma `perron`(c) from `ellP_yp_pos_comb`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

/-- **Lemma `axis`(b), genericity** (Corollary 2.1). -/
theorem phiU_generic' (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {u : ℝ} (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u) :
    Generic B (phiU sd u) :=
  (axis_chamber hskew hup hconn hwild sd hu hugen).choose_spec.choose_spec.2.2.2.2.2

/-- **Lemma `axis`(b), finite inversion set** (Corollary 2.1). -/
theorem invSet_phiU_finite' (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {u : ℝ} (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u) :
    (InvSet B (phiU sd u)).Finite := by
  obtain ⟨k, w, -, -, hw, -, hP, -⟩ := axis_chamber hskew hup hconn hwild sd hu hugen
  obtain ⟨N, hN, hNw, hwN⟩ := hw.1.exists_inv (isCartanLike_cartan hskew)
  refine (invW_finite hskew hN).subset ?_
  rintro v ⟨hv, hφ⟩
  refine ⟨hv, fun hn => ?_⟩
  have hmem : v ∈ PosSys B (phiU sd u) := by
    rw [hP]
    exact ⟨N *ᵥ v, ⟨hN.isRealRoot hv.1, hn⟩, by rw [mulVec_mulVec, hwN, one_mulVec]⟩
  linarith [hmem.2]

namespace TF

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
  have hpp := ellP_yp_pos_comb hskew hup hconn hwild sd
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





/-- **Lemma `transport`(c).** Among `n + 1` distinct positive rationals there is `s` with
`u(s) = A/s²` (`A > 0`) not in `u(T)`. -/
theorem exists_generic_s (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {A : ℝ} (hA : 0 < A) (S : Finset ℚ) (hS : S.card = n + 1) (hSpos : ∀ s ∈ S, 0 < s) :
    ∃ s ∈ S, ∀ x : ℤ × Fin n, tu sd x ≠ A / ((s : ℝ) ^ 2) := by
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  -- pigeonhole on the orbit index
  obtain ⟨s, hs, s', hs', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S.attach) (t := (Finset.univ : Finset (Fin n)))
    (f := fun s => (f s.1 s.2).2) (by simp [hS]) (fun _ _ => Finset.mem_univ _)
  set x := f s.1 s.2
  set x' := f s'.1 s'.2
  have h1 := hf s.1 s.2
  have h2 := hf s'.1 s'.2
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  rw [tu_eq hskew hup sd] at h1 h2
  change sd.ρ ^ (2 * x.1) * tu sd (0, x.2) = _ at h1
  change sd.ρ ^ (2 * x'.1) * tu sd (0, x'.2) = _ at h2
  have hidx : x.2 = x'.2 := heq
  rw [← hidx] at h2
  have hu0 := tu_pos hskew hup sd (0, x.2)
  have hs0 : (0 : ℝ) < s.1 := by exact_mod_cast hSpos _ s.2
  have hs0' : (0 : ℝ) < s'.1 := by exact_mod_cast hSpos _ s'.2
  -- `ρ^{2(x₁ - x'₁)} = s'²/s²`
  have hratio : sd.ρ ^ (2 * (x.1 - x'.1)) = (((s'.1 : ℚ) ^ 2 / (s.1 : ℚ) ^ 2 : ℚ) : ℝ) := by
    have e : sd.ρ ^ (2 * (x.1 - x'.1)) = sd.ρ ^ (2 * x.1) / sd.ρ ^ (2 * x'.1) := by
      rw [mul_sub, zpow_sub₀ hρ0]
    rw [e]
    have hp : sd.ρ ^ (2 * x.1) = A / (s.1 : ℝ) ^ 2 / tu sd (0, x.2) := by
      rw [eq_div_iff hu0.ne']; exact h1
    have hp' : sd.ρ ^ (2 * x'.1) = A / (s'.1 : ℝ) ^ 2 / tu sd (0, x.2) := by
      rw [eq_div_iff hu0.ne']; exact h2
    rw [hp, hp']; push_cast; field_simp
  by_cases hm : x.1 - x'.1 = 0
  · -- then `s² = s'²`, so `s = s'`
    apply hne
    rw [hm, mul_zero, zpow_zero] at hratio
    have : ((s'.1 : ℚ) ^ 2 / (s.1 : ℚ) ^ 2 : ℚ) = 1 := by exact_mod_cast hratio.symm
    have hs0q : (0 : ℚ) < s.1 := hSpos _ s.2
    have hs0q' : (0 : ℚ) < s'.1 := hSpos _ s'.2
    rw [div_eq_one_iff_eq (by positivity)] at this
    have : s'.1 = s.1 := by nlinarith [sq_nonneg (s'.1 - s.1), sq_nonneg (s'.1 + s.1)]
    exact Subtype.ext this.symm
  · exact rho_zpow_ne_rat sd hm _ hratio

/-- **Lemma `transport`(c), counting form.** At most `n` positive rationals `s` have `A/s²` in
`u(T)`. -/
theorem card_nongeneric_le (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {A : ℝ} (hA : 0 < A) (S : Finset ℚ) (hSpos : ∀ s ∈ S, 0 < s) [DecidablePred fun s : ℚ =>
      ∃ x : ℤ × Fin n, tu sd x = A / ((s : ℝ) ^ 2)] :
    (S.filter fun s : ℚ => ∃ x : ℤ × Fin n, tu sd x = A / ((s : ℝ) ^ 2)).card ≤ n := by
  by_contra h
  push Not at h
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show n + 1 ≤
    (S.filter fun s : ℚ => ∃ x : ℤ × Fin n, tu sd x = A / ((s : ℝ) ^ 2)).card by omega)
  obtain ⟨s, hsT, hgen⟩ := exists_generic_s hskew hup sd hA T hTcard
    (fun s hs => hSpos s (Finset.mem_filter.1 (hTsub hs)).1)
  obtain ⟨x, hx⟩ := (Finset.mem_filter.1 (hTsub hsT)).2
  exact hgen x hx





/-- The start of the descent satisfies the invariant on the side of `B⁰`. -/
theorem descent_start_inv (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    DInv B (phiU sd u) (fun a => L *ᵥ normPos ψ (simple a)) := by
  have hS := isCartanLike_cartan hskew
  have hφgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  set Γ0 : Fin n → Vec n := fun a => normPos ψ (simple a)
  -- `L ∘ Γ₀ = (normalized columns of L)`
  have hLnorm : ∀ v, L *ᵥ normPos ψ v = normPos (phiU sd u) (L *ᵥ v) := by
    intro v; unfold normPos
    have : ev ψ v < 0 ↔ ev (phiU sd u) (L *ᵥ v) < 0 := by
      rw [hψ]; constructor
      · intro h'; by_contra h''; push Not at h''; nlinarith
      · intro h'; nlinarith
    by_cases h1 : ev (phiU sd u) (L *ᵥ v) < 0
    · rw [if_pos (this.2 h1), if_pos h1, mulVec_neg]
    · rw [if_neg (fun h2 => h1 (this.1 h2)), if_neg h1]
  show DInv B (phiU sd u) (fun a => L *ᵥ Γ0 a)
  refine ⟨fun a => ?_, ?_, fun k => ?_⟩
  · simp only [Γ0, hLnorm]
    obtain ⟨ε, hε, he⟩ := normPos_eq (phiU sd u) (L *ᵥ simple a)
    refine ⟨by rw [he]; exact smul_pm_isRealRoot hS hε (hroots a), ?_⟩
    rw [ev_normPos]; exact abs_pos.2 (hφgen _ (hroots a))
  · have hdetL : IsUnit L.det := by
      have h1 : U.det = 1 := det_eq_one_of_unitri hU
      rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
        mul_one] at h1
      exact IsUnit.of_mul_eq_one _ h1
    have hcol : colMat (fun a => L *ᵥ Γ0 a) = L * colMat Γ0 := by
      ext r c; simp [colMat, mulVec, dotProduct, mul_apply]
    have hdiag : colMat Γ0 = diagonal fun a => (if ev ψ (simple a) < 0 then -1 else 1 : ℤ) := by
      ext r c
      by_cases h : r = c
      · subst h; simp only [colMat, Γ0, normPos, diagonal_apply_eq, Matrix.of_apply]
        split_ifs <;> simp [simple]
      · rw [diagonal_apply_ne _ h]
        simp only [colMat, Γ0, normPos, Matrix.of_apply]
        split_ifs <;> simp [simple, Pi.single_apply, h]
    rw [hcol, det_mul, hdiag, det_diagonal]
    refine hdetL.mul (isUnit_iff_exists_inv.2 ⟨∏ a, (if ev ψ (simple a) < 0 then -1 else 1 : ℤ), ?_⟩)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => by split_ifs <;> norm_num
  · refine (hgen k).induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun a => ?_
    have : reflMat (cartan B) (L *ᵥ simple a) = reflMat (cartan B) (L *ᵥ Γ0 a) := by
      simp only [Γ0, hLnorm]
      obtain ⟨ε, hε, he⟩ := normPos_eq (phiU sd u) (L *ᵥ simple a)
      rw [he]; rcases hε with rfl | rfl
      · rw [one_smul]
      · rw [neg_one_smul, reflMat_neg]
    rw [this]; exact IsWgen.gen a

/-- **Proposition `descent`.** -/
theorem prop_descent (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    (∀ chain : ℕ → (Fin n → Vec n), chain 0 = (fun a => normPos ψ (simple a)) →
        ¬ ∀ k, DStep (U + Uᵀ) ψ (chain k) (chain (k + 1))) ∧
    ∀ Γ, Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ →
      (∀ Γ', ¬ DStep (U + Uᵀ) ψ Γ Γ') →
      ∃ π : Equiv.Perm (Fin n),
        IsUnitri ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) ∧
        (∀ a b, a < b → ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) a b ≤ 0) ∧
        ∃ (ks : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
          mutateSeq ks B = relabel π0 (quiverOfGram ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π))) := by
  have hS := isCartanLike_cartan hskew
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hφfin := invSet_phiU_finite' hskew hup hconn hwild sd hu hugen
  set Γ0 : Fin n → Vec n := fun a => normPos ψ (simple a)
  have hinv0 : DInv B (phiU sd u) (fun a => L *ᵥ Γ0 a) :=
    descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hterm => ?_⟩
  · -- termination
    exact descent_terminates hskew hφgen hφfin (fun k i => L *ᵥ chain k i)
      (by show DInv B (phiU sd u) (fun i => L *ᵥ chain 0 i); rw [h0]; exact hinv0)
      (fun k => dstep_transport hiso hη hψ (hchain k))
  · -- the image of a reachable state satisfies the invariant
    have hreachInv : ∀ Γ1, Relation.ReflTransGen (DStep (U + Uᵀ) ψ) Γ0 Γ1 →
        DInv B (phiU sd u) (fun a => L *ᵥ Γ1 a) := by
      intro Γ1 h1
      induction h1 with
      | refl => exact hinv0
      | tail _ hstep ih => exact (dstep_transport hiso hη hψ hstep).inv hskew hφgen ih
    have hinvΓ := hreachInv Γ hreach
    have htermB : ∀ Γ'', ¬ DStep (cartan B) (phiU sd u) (fun a => L *ᵥ Γ a) Γ'' := by
      intro Γ'' h
      obtain ⟨Γ', h'⟩ := dstep_lift hiso hη hψ h
      exact hterm Γ' h'
    obtain ⟨w, π, hw, hP, hπ⟩ := descent_terminal hskew hφgen hφfin hinvΓ htermB
    obtain ⟨k, w', hk, -, hw'f, -, hP', -⟩ := axis_chamber hskew hup hconn hwild sd hu hugen
    set σ' := Tuple.sort (secKey k)
    obtain ⟨⟨hw', hG1, hG2, hmut⟩, -⟩ := hw'f.sliceChamber hskew hup hk
    obtain ⟨τ, hτ⟩ := exists_perm_of_simple hskew hw
      (simple_system_unique hskew hw hw' (hP.symm.trans hP'))
    -- `L Γ_{π⁻¹ (τ⁻¹ (σ' a))} = w' e_{σ' a}`
    set π' : Equiv.Perm (Fin n) := σ'.trans (τ.symm.trans π.symm)
    have hLΓ : ∀ a, L *ᵥ Γ (π' a) = w' *ᵥ simple (σ' a) := by
      intro a
      have := hπ (π' a)
      simp only [π', Equiv.trans_apply, Equiv.apply_symm_apply] at this ⊢
      rw [this, hτ, Equiv.apply_symm_apply]
    have hGram : (colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π') =
        (colMat fun a => w' *ᵥ simple (σ' a))ᵀ * companion B * colMat fun a => w' *ᵥ simple (σ' a) := by
      ext a b
      rw [transpose_colMat_mul_mul_apply, transpose_colMat_mul_mul_apply, ← hgram,
        ← bil_mulVec_mulVec]
      simp only [Function.comp_apply, hLΓ]
    exact ⟨π', hGram ▸ hG1, fun a b hab => hGram ▸ hG2 a b hab, hGram ▸ hmut⟩

/-- **Proposition `descent`, terminal form**: a terminal basis `Γ` of the descent is mapped by `L`
to the simple system (in some order) of the chamber of `φ_u`. -/
theorem prop_descent_terminal (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) {Γ : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ)
    (hterm : ∀ Γ', ¬ DStep (U + Uᵀ) ψ Γ Γ') :
    ∃ (w : Mat n) (π : Equiv.Perm (Fin n)), IsW (cartan B) w ∧ PosSys B (phiU sd u) = WPos B w ∧
      ∀ i, L *ᵥ Γ i = w *ᵥ simple (π i) := by
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hφfin := invSet_phiU_finite' hskew hup hconn hwild sd hu hugen
  have hinv0 := descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  have hreachInv : ∀ Γ1, Relation.ReflTransGen (DStep (U + Uᵀ) ψ)
      (fun a => normPos ψ (simple a)) Γ1 → DInv B (phiU sd u) (fun a => L *ᵥ Γ1 a) := by
    intro Γ1 h1
    induction h1 with
    | refl => exact hinv0
    | tail _ hstep ih => exact (dstep_transport hiso hη hψ hstep).inv hskew hφgen ih
  have htermB : ∀ Γ'', ¬ DStep (cartan B) (phiU sd u) (fun a => L *ᵥ Γ a) Γ'' := by
    intro Γ'' h
    obtain ⟨Γ', h'⟩ := dstep_lift hiso hη hψ h
    exact hterm Γ' h'
  exact descent_terminal hskew hφgen hφfin (hreachInv Γ hreach) htermB


end TF

end QuiverMutation
