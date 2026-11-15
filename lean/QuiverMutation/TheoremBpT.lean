import QuiverMutation.TheoremBp
import QuiverMutation.DescentT

/-!
# Theorem B′ without representation theory

Ports of `Q1Axis.standard_axis` and of `TheoremBp.lean` (`walk_conclusion`, `theoremBp`,
`theoremBp_reject`) to the combinatorial transjective component. The derived categories of `Q₀` and
of the slice quiver `Q₁` are no longer used: slice chambers come from Theorem 2 and Lemma 3.2
(`axis_chamber`, `SecFrame.sliceChamber`), positive systems from `slice_pset'`, and the walk and the
descent from `WalkT.lean` and `DescentT.lean`. Remaining input: Speyer–Thomas (through
`seedOrder`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace TF

variable {B : Mat n}

/-- Preprojective classes are positive (without representation theory: Part 1 at the projective
section). -/
lemma tclass_nonneg' (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) {x : ℤ × Fin n} (hx : x.1 ≤ 0) : Nonneg (tclass B x.1 x.2) := by
  have h := ((secFrame_zero hskew hup).tclass_mem hskew hup hconn hwild (isSection_zero B) x).2
    (by simpa using hx)
  obtain ⟨u, hu, hue⟩ := h
  rw [one_mulVec] at hue; rw [hue]; exact hu.2

/-- Preinjective classes are negative. -/
lemma tclass_nonpos' (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) {x : ℤ × Fin n} (hx : 1 ≤ x.1) : Nonneg (-tclass B x.1 x.2) := by
  have hn : tclass B x.1 x.2 ∉ WPos B 1 := fun h =>
    absurd (((secFrame_zero hskew hup).tclass_mem hskew hup hconn hwild (isSection_zero B) x).1 h)
      (by simp only [Pi.zero_apply]; omega)
  rcases wPos_or_neg hskew IsW.one (tclass_isRealRoot hskew hup x.1 x.2) with h | h
  · exact absurd h hn
  · obtain ⟨u, hu, hue⟩ := h
    rw [one_mulVec] at hue; rw [hue]; exact hu.2

/-- **The standard chamber of the slice quiver is an axis chamber.** -/
theorem standard_axis (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {w : Mat n} {σ : Equiv.Perm (Fin n)} (hw : IsW (cartan B) w) {u : ℝ} (hu : 0 < u)
    (hPos : PosSys B (phiU sd u) = WPos B w) {P G : Mat n}
    (hP : ∀ a, P *ᵥ simple a = w *ᵥ simple (σ a)) (hGdef : Pᵀ * companion B * P = G)
    (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (hQconn : IsConnected (quiverOfGram G)) (hQwild : IsWild (quiverOfGram G))
    (sd1 : SpectralData (quiverOfGram G)) :
    ∃ u1 : ℝ, 0 < u1 ∧ ∀ x : ℤ × Fin n, tu sd1 x < u1 ↔ x.1 ≤ 0 := by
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
  have hA : ∀ x : ℤ × Fin n, x.1 ≤ 0 → cp * tu sd1 x < u * cm := by
    intro x hx
    have h := hpos _ (tclass_isRealRoot hQskew hQup x.1 x.2) (tclass_nonneg' hQskew hQup hQconn hQwild hx)
    rw [hphi] at h
    have hq : 0 < ev (qF sd1) (tclass (quiverOfGram G) x.1 x.2) := qF_tclass_pos hQskew hQup sd1 x.1 x.2
    have : cp * tu sd1 x = cp * ev (pF sd1) (tclass (quiverOfGram G) x.1 x.2) / ev (qF sd1) (tclass (quiverOfGram G) x.1 x.2) := by
      simp only [tu, uval]; ring
    rw [this, div_lt_iff₀ hq]; linarith
  have hB : ∀ x : ℤ × Fin n, 1 ≤ x.1 → u * cm < cp * tu sd1 x := by
    intro x hx
    have hnn : Nonneg (-tclass (quiverOfGram G) x.1 x.2) := by
      exact tclass_nonpos' hQskew hQup hQconn hQwild hx
    have h := hpos _ ((tclass_isRealRoot hQskew hQup x.1 x.2).neg (isCartanLike_cartan hQskew)) hnn
    rw [hphi, ev_neg, ev_neg] at h
    have hq : 0 < ev (qF sd1) (tclass (quiverOfGram G) x.1 x.2) := qF_tclass_pos hQskew hQup sd1 x.1 x.2
    have : cp * tu sd1 x = cp * ev (pF sd1) (tclass (quiverOfGram G) x.1 x.2) / ev (qF sd1) (tclass (quiverOfGram G) x.1 x.2) := by
      simp only [tu, uval]; ring
    rw [this, lt_div_iff₀ hq]; linarith
  have i0 : Fin n := ⟨0, pos_of_spectralData sd1⟩
  -- `c₊ > 0`
  have hcp0 : 0 < cp := by
    by_contra h0; push Not at h0
    have h1 := hB (1, i0) le_rfl
    have hu1 := tu_pos hQskew hQup sd1 (1, i0)
    have hneg : u * cm < 0 := lt_of_lt_of_le h1 (mul_nonpos_of_nonpos_of_nonneg h0 hu1.le)
    set c := -(u * cm) / (1 - cp)
    have hc : 0 < c := div_pos (by linarith) (by linarith)
    obtain ⟨M0, hM0⟩ := tlevel_lt hQskew hQup sd1 hc
    set x0 : ℤ × Fin n := (min M0 0, i0)
    have hx0 := hM0 x0 (min_le_left _ _)
    have h2 := hA x0 (min_le_right _ _)
    have h3 : cp * c ≤ cp * tu sd1 x0 := mul_le_mul_of_nonpos_left hx0.le h0
    have h4 : u * cm ≤ cp * c := by
      simp only [c]; rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
    linarith
  -- `c₋ > 0`
  have hcm0 : 0 < cm := by
    have h := hA (0, i0) le_rfl
    have := tu_pos hQskew hQup sd1 (0, i0)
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




variable {B : Mat n}

/-- The walk on the side of `B'` (an order `σ` of a quiver `B'`, transported by `L` into the
derived model of `B`), started at a basis `Γ₀` whose image is the axis chamber at `u₀`, with target
the standard chamber, which is the axis chamber at `u₁`. -/
theorem walk_conclusion (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L B' : Mat n}
    {σ : Equiv.Perm (Fin n)}
    (hiso : Lᵀ * cartan B * L = companionAt B' σ + (companionAt B' σ)ᵀ)
    (hgram : Lᵀ * companion B * L = companionAt B' σ)
    (hcert : ∀ (π : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n), (∀ a, L *ᵥ Γ (π a) = simple a) →
      CertifyOK0 B' σ π Γ)
    {u0 u1 : ℝ} (hu0 : 0 < u0) (hu1 : 0 < u1) (hstd : ∀ x, tu sd x < u1 ↔ x.1 ≤ 0)
    {Γ0 : Fin n → Vec n} (h0 : WState sd (fun i => L *ᵥ Γ0 i) {x | tu sd x < u0})
    {a b : Fin n → ℝ} {ca cb : ℝ} (hca : 0 < ca) (hcb : 0 < cb)
    (ha : ∀ v, ev a v = ca * ev (ellP sd) (L *ᵥ v)) (hb : ∀ v, ev b v = cb * ev (qF sd) (L *ᵥ v)) :
    WalkOK (companionAt B' σ) a b Γ0 ∧ WalkOK (companionAt B' σ) b a Γ0 ∧
      (WalkReaches B' σ a b Γ0 ∨ WalkReaches B' σ b a Γ0) := by
  have hstdset : {x : ℤ × Fin n | tu sd x < u1} = {x | x.1 ≤ 0} := by ext x; exact hstd x
  have hOK : ∀ {a0 b0 a' b' : Fin n → ℝ} {c1 c2 : ℝ}, 0 < c1 → 0 < c2 →
      (∀ v, ev a' v = c1 * ev a0 (L *ᵥ v)) → (∀ v, ev b' v = c2 * ev b0 (L *ᵥ v)) →
      (∀ Γ1, Relation.ReflTransGen (WalkStep (cartan B) a0 b0) (fun i => L *ᵥ Γ0 i) Γ1 →
        ∃ S', WState sd Γ1 S') →
      (∀ Γ1 S', WState sd Γ1 S' → ∃ j, ev b0 (Γ1 j) < 0) →
      WalkOK (companionAt B' σ) a' b' Γ0 := by
    intro a0 b0 a' b' c1 c2 h1 h2 ha' hb' hreach hexit Γ hΓ
    obtain ⟨S', hS'⟩ := hreach _ (frame_reach hiso h1 h2 ha' hb' hΓ)
    refine ⟨gramOK_of_slice hgram (wstate_slice sd hskew hup hconn hwild hS'), ?_⟩
    obtain ⟨Γ1', hs⟩ := walkStep_exists (S := cartan B) (a := a0) (hexit _ _ hS')
    obtain ⟨Γ', hs', -⟩ := walkStep_lift hiso h1 h2 ha' hb' hs
    exact ⟨Γ', hs'⟩
  have hReach : ∀ {a0 b0 a' b' : Fin n → ℝ} {c1 c2 : ℝ}, 0 < c1 → 0 < c2 →
      (∀ v, ev a' v = c1 * ev a0 (L *ᵥ v)) → (∀ v, ev b' v = c2 * ev b0 (L *ᵥ v)) →
      (∃ N : ℕ, ∀ walk1 : ℕ → (Fin n → Vec n), walk1 0 = (fun i => L *ᵥ Γ0 i) →
        (∀ k < N, WalkStep (cartan B) a0 b0 (walk1 k) (walk1 (k + 1))) →
        WState sd (walk1 N) {x | tu sd x < u1}) →
      WalkReaches B' σ a' b' Γ0 := by
    intro a0 b0 a' b' c1 c2 h1 h2 ha' hb' ⟨N, hN⟩
    refine ⟨N, fun walk h0w hw => ?_⟩
    have hst := hN (fun k i => L *ᵥ walk k i) (by simp only [h0w])
      (fun k hk => walkStep_map hiso h1 h2 ha' hb' (hw k hk))
    rw [hstdset] at hst
    obtain ⟨π, hπ⟩ := wstate_standard sd hskew hup hconn hwild hst
    exact ⟨π, hcert π (walk N) hπ⟩
  refine ⟨hOK hca hcb ha hb (fun Γ1 h => walk_inc_reach sd hskew hup hconn hwild i0 h0 h)
      (fun Γ1 S' h => wstate_exit_inc sd hskew hup hconn hwild h),
    hOK hcb hca hb ha (fun Γ1 h => walk_dec_reach sd hskew hup hconn hwild i0 h0 h)
      (fun Γ1 S' h => wstate_exit_dec sd hskew hup hconn hwild h), ?_⟩
  rcases le_or_gt u0 u1 with h01 | h10
  · left
    exact hReach hca hcb ha hb (walk_inc_reaches sd hskew hup hconn hwild i0 hu0 h01 h0)
  · right
    exact hReach hcb hca hb ha (walk_dec_reaches sd hskew hup hconn hwild i0 hu1 h10.le h0)

/-- **Theorem B′** (writeup Theorem `walk`): completeness of the axis walk for quivers mutation
equivalent to a connected wild acyclic quiver `B` (the `Q₀` of the writeup). -/
theorem theoremBp {B' : Mat n} (hskew0 : IsSkew B) (hup0 : UpperLabelled B)
    (hconn0 : IsConnected B) (hwild0 : IsWild B) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B = relabel π B') (sd0 : SpectralData B) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple).charpoly = (coxeter B).charpoly ∧
      ∀ (lp lm x0 : Fin n → ℝ),
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ * (lp ⬝ᵥ x)) →
        (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ⁻¹ * (lm ⬝ᵥ x)) →
        (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B' σ) x0 z) → 0 < chiR (companionAt B' σ) x0 x0 →
        ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
          (∀ chain : ℕ → (Fin n → Vec n),
            chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
            ¬ ∀ k, DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
              (chain k) (chain (k + 1))) ∧
          ∀ Γ0, Relation.ReflTransGen
              (DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
              (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ0 →
            (∀ Γ', ¬ DStep (companionAt B' σ + (companionAt B' σ)ᵀ)
              ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ0 Γ') →
            WalkOK (companionAt B' σ) lp lm Γ0 ∧ WalkOK (companionAt B' σ) lm lp Γ0 ∧
              (WalkReaches B' σ lp lm Γ0 ∨ WalkReaches B' σ lm lp Γ0) := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd0⟩⟩
  -- a generic `u*` for `Q₀`
  set S0 : Finset ℚ := (Finset.range (n + 1)).image (fun k : ℕ => ((k : ℚ) + 1))
  have hS0card : S0.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have hS0pos : ∀ s ∈ S0, 0 < s := by
    intro s hs; simp only [S0, Finset.mem_image] at hs; obtain ⟨k, -, rfl⟩ := hs; positivity
  obtain ⟨s0, hs0S, hs0gen⟩ := exists_generic_s hskew0 hup0 sd0 one_pos S0 hS0card hS0pos
  have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast hS0pos s0 hs0S
  have hustar : (0 : ℝ) < 1 / (s0 : ℝ) ^ 2 := by positivity
  -- the slice chamber at `u*` and its quiver `Q₁`
  obtain ⟨k, w, hk, -, hwf, -, hPos, -⟩ :=
    axis_chamber hskew0 hup0 hconn0 hwild0 sd0 hustar hs0gen
  set σs := Tuple.sort (secKey k)
  obtain ⟨⟨hw, hG1, hG2, ksQ, πQ, hmut⟩, -⟩ := hwf.sliceChamber hskew0 hup0 hk
  set G := (colMat fun a => w *ᵥ simple (σs a))ᵀ * companion B *
    colMat fun a => w *ᵥ simple (σs a) with hGdef
  have hQskew := quiverOfGram_isSkew G
  have hQup := quiverOfGram_upper hG2
  have hQconn := isConnected_of_mutateSeq_eq hconn0 hmut
  have hcompQ := companion_quiverOfGram hG1
  have hcox01 : coxeter B * (colMat fun a => w *ᵥ simple (σs a)) =
      (colMat fun a => w *ᵥ simple (σs a)) * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hG1 rfl
    show reflProd (cartan B) simple * _ = _ * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew0 hup0, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) hG1 rfl
  have hcp01 := charpoly_eq_of_conj hdetP hcox01
  have hpoly01 := coxPoly_eq_of_charpoly hcp01 ℂ
  have hQwild := isWild_of_coxPoly_eq hpoly01 hwild0
  obtain ⟨sd1⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  have hρ01 : sd0.ρ = sd1.ρ := rho_eq_of_coxPoly_eq hpoly01 sd0 sd1
  obtain ⟨u1, hu1, hu1std⟩ := standard_axis hskew0 hup0 sd0 hw hustar hPos
    (fun a => colMat_mulVec_simple _ a) rfl hG1 hG2 hQconn hQwild sd1
  -- `B'` is in the mutation class of `Q₁`
  obtain ⟨ks1, π1, hks1⟩ := (MutEquiv.symm ⟨_, _, hmut⟩).trans (⟨ks, π, hks⟩ : MutEquiv B B')
  -- the seed order of a seed of `Q₁` with exchange matrix `B'`
  have htB : (seedOf (quiverOfGram G) ks1).B = relabel π1 B' := by rw [seedOf_B, hks1]
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hQskew hQup ks1
  set σ := σ0.trans π1
  have hU : companionAt (seedOf (quiverOfGram G) ks1).B σ0 = companionAt B' σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B' σ
  set wv : Fin n → Vec n := fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a)
  set L := colMat wv
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion (quiverOfGram G) * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter (quiverOfGram G) * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hQskew hQup hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B).charpoly := by
    rw [hcp01]; exact (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨σ, hcharp, fun lp lm x0 hlp hlm hx0 hpos S hS hSpos => ?_⟩
  rw [hρ01] at hlp hlm
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    transport hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  -- a generic value of `s` for `Q₁`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  obtain ⟨s, hsS, hsgen⟩ := exists_generic_s hQskew hQup sd1 hA S hS hSpos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  obtain ⟨hu, hψ⟩ := DerivedModel.transport_axis sd1 hκ hlp' hlm' hs0
  have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
    simp only [A]; field_simp
  rw [huA] at hu hψ
  refine ⟨s, hsS, ?_⟩
  set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
  set u0 := A / (s : ℝ) ^ 2
  have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd1 u0) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
  have hroots : ∀ a, IsRealRoot (cartan (quiverOfGram G)) (L *ᵥ simple a) := fun a => by
    rw [colMat_mulVec_simple]; exact hroot0 a
  have hgenL : ∀ k, IsWgen (cartan (quiverOfGram G)) (fun a => L *ᵥ simple a)
      (reflMat (cartan (quiverOfGram G)) (simple k)) := by
    intro k
    obtain ⟨l, hl⟩ := hgen0 k
    rw [hl]
    have : (fun a => L *ᵥ simple a) = fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a) := by
      funext a; exact colMat_mulVec_simple wv a
    rw [this]; exact isWgen_of_list l
  have hiso : Lᵀ * cartan (quiverOfGram G) * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hQskew hQup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  -- the certificate at the standard chamber
  have hcert : ∀ (π' : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n),
      (∀ a, L *ᵥ Γ (π' a) = simple a) → CertifyOK0 B' σ π' Γ := by
    intro π' Γ hΓ
    have hLC : L * colMat (Γ ∘ π') = 1 := by
      have hc : L * colMat (Γ ∘ π') = colMat fun a => L *ᵥ Γ (π' a) := by
        ext r c; simp [colMat, mulVec, dotProduct, mul_apply]
      rw [hc]
      ext r c; simp only [hΓ, colMat, simple, Matrix.of_apply, Pi.single_apply, one_apply]
    have hCL : colMat (Γ ∘ π') * L = 1 := mul_eq_one_comm.1 hLC
    refine ⟨1, wv, Or.inl rfl, fun k => ?_, fun k => realRoot_ne_zero hQskew (hroot0 k),
      fun k => realRoot_nonneg_or_nonpos _ hQskew (hroot0 k), ?_⟩
    · rw [one_smul, ← colMat_mulVec_simple wv k, mulVec_mulVec, hCL, one_mulVec]
    · have := hst0; rw [hU] at this; exact this
  -- the Perron functionals of `Q₁` along `L`
  have hevp : ∀ v, ev lp v = κp * ev (ellP sd1) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, hlp', toReal_mulVec, ev_eq_dotProduct]
  have hevm : ∀ v, ev lm v = (-κm) * ev (qF sd1) (L *ᵥ v) := by
    intro v
    rw [ev_eq_dotProduct, hlm', toReal_mulVec, ev_eq_dotProduct, qF, neg_dotProduct]; ring
  have hgen' : ∀ x, tu sd1 x ≠ u0 := hsgen
  -- the start of the walk is the axis chamber at `u₀`
  have hstart : ∀ Γ1 : Fin n → Vec n, (∃ (w0 : Mat n) (τ0 : Equiv.Perm (Fin n)),
      IsW (cartan (quiverOfGram G)) w0 ∧ PosSys (quiverOfGram G) (phiU sd1 u0) = WPos (quiverOfGram G) w0 ∧
        ∀ i, L *ᵥ Γ1 i = w0 *ᵥ simple (τ0 i)) →
      WState sd1 (fun i => L *ᵥ Γ1 i) {x | tu sd1 x < u0} := by
    rintro Γ1 ⟨w0, τ0, hw0, hP0, hLΓ⟩
    refine ⟨⟨u0, hu, ∅, by simp, by ext x; simp [SJ]⟩, w0, τ0, hw0, ?_, hLΓ⟩
    rw [← hP0, posSys_phiU' hQskew hQup hQconn hQwild sd1 hu hgen']
  rcases lt_or_gt_of_ne hκp with hneg | hposκ
  · -- `κ₊ < 0`: run the descent for `-ψ` and negate
    have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd1 u0) (L *ᵥ v) := by
      intro v; rw [ev_neg_fun, hψv]; ring
    have hη : 0 < -((s : ℝ) * κp) := by nlinarith
    obtain ⟨hterm, -⟩ := prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
      hgenL hη hu hgen' hψ'
    have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
      intro a; rw [hψv]
      exact mul_ne_zero (mul_ne_zero hs0.ne' hκp)
        (phiU_generic' hQskew hQup hQconn hQwild sd1 hu hgen' _ (hroots a))
    have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
      funext a
      unfold normPos
      rw [ev_neg_fun]
      rcases lt_or_gt_of_ne (hψe a) with h | h
      · rw [if_pos h, if_neg (by linarith), neg_neg]
      · rw [if_neg (by linarith), if_pos (by linarith)]
    refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hΓterm => ?_⟩
    · refine hterm (fun k i => -chain k i) ?_ (fun k => dstep_neg (hchain k))
      rw [← hΓ0]; funext a; simp [h0]
    · have hreach' : Relation.ReflTransGen (DStep (U + Uᵀ) (-ψ))
          (fun a => normPos (-ψ) (simple a)) (fun i => -Γ i) := by
        rw [← hΓ0]
        clear hΓterm
        induction hreach with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (dstep_neg hstep)
      have hterm' : ∀ Γ', ¬ DStep (U + Uᵀ) (-ψ) (fun i => -Γ i) Γ' := by
        intro Γ' h
        have := dstep_neg h
        simp only [neg_neg] at this
        exact hΓterm _ this
      have h0 := hstart _ (prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
        hroots hgenL hη hu hgen' hψ' hreach' hterm')
      have hevp' : ∀ v, ev (-lp) v = (-κp) * ev (ellP sd1) (L *ᵥ v) := by
        intro v; rw [ev_neg_fun, hevp]; ring
      have hevm' : ∀ v, ev (-lm) v = κm * ev (qF sd1) (L *ᵥ v) := by
        intro v; rw [ev_neg_fun, hevm]; ring
      have hκm : 0 < κm := by nlinarith
      obtain ⟨h1, h2, h3⟩ := walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert
        hu hu1 hu1std h0 (by linarith : 0 < -κp) hκm hevp' hevm'
      refine ⟨h1.of_neg, h2.of_neg, ?_⟩
      rcases h3 with h | h
      · exact Or.inl h.of_neg
      · exact Or.inr h.of_neg
  · have hη : 0 < (s : ℝ) * κp := mul_pos hs0 hposκ
    obtain ⟨hterm, -⟩ := prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
      hgenL hη hu hgen' hψv
    refine ⟨hterm, fun Γ hreach hΓterm => ?_⟩
    have h0 := hstart _ (prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
      hroots hgenL hη hu hgen' hψv hreach hΓterm)
    have hκm : 0 < -κm := by nlinarith
    exact walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert hu hu1 hu1std h0
      hposκ hκm hevp hevm


/-- The outcome of Theorem B′ at the value `s`: the descent terminates, and every terminal basis
walks to a certificate. -/
def BpGood (B' : Mat n) (σ : Equiv.Perm (Fin n)) (lp lm : Fin n → ℝ) (s : ℚ) : Prop :=
  (∀ chain : ℕ → (Fin n → Vec n),
    chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
    ¬ ∀ k, DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
      (chain k) (chain (k + 1))) ∧
  ∀ Γ0, Relation.ReflTransGen
      (DStep (companionAt B' σ + (companionAt B' σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
      (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ0 →
    (∀ Γ', ¬ DStep (companionAt B' σ + (companionAt B' σ)ᵀ)
      ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ0 Γ') →
    WalkOK (companionAt B' σ) lp lm Γ0 ∧ WalkOK (companionAt B' σ) lm lp Γ0 ∧
      (WalkReaches B' σ lp lm Γ0 ∨ WalkReaches B' σ lm lp Γ0)

open Classical in
/-- **Lemma `reject`**: at a seed order of a slice-quiver seed, at most `n` positive rationals `s`
are bad (the descent does not terminate, or a terminal basis does not walk to a certificate). -/
theorem theoremBp_reject {B' : Mat n} (hskew0 : IsSkew B) (hup0 : UpperLabelled B)
    (hconn0 : IsConnected B) (hwild0 : IsWild B) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B = relabel π B') (sd0 : SpectralData B) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple).charpoly = (coxeter B).charpoly ∧
      ∀ (lp lm x0 : Fin n → ℝ),
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ * (lp ⬝ᵥ x)) →
        (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple) *ᵥ x) =
          sd0.ρ⁻¹ * (lm ⬝ᵥ x)) →
        (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B' σ) x0 z) → 0 < chiR (companionAt B' σ) x0 x0 →
        ∀ S : Finset ℚ, (∀ s ∈ S, 0 < s) →
          (S.filter fun s => ¬ BpGood B' σ lp lm s).card ≤ n := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd0⟩⟩
  -- a generic `u*` for `Q₀`
  set S0 : Finset ℚ := (Finset.range (n + 1)).image (fun k : ℕ => ((k : ℚ) + 1))
  have hS0card : S0.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have hS0pos : ∀ s ∈ S0, 0 < s := by
    intro s hs; simp only [S0, Finset.mem_image] at hs; obtain ⟨k, -, rfl⟩ := hs; positivity
  obtain ⟨s0, hs0S, hs0gen⟩ := exists_generic_s hskew0 hup0 sd0 one_pos S0 hS0card hS0pos
  have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast hS0pos s0 hs0S
  have hustar : (0 : ℝ) < 1 / (s0 : ℝ) ^ 2 := by positivity
  -- the slice chamber at `u*` and its quiver `Q₁`
  obtain ⟨k, w, hk, -, hwf, -, hPos, -⟩ :=
    axis_chamber hskew0 hup0 hconn0 hwild0 sd0 hustar hs0gen
  set σs := Tuple.sort (secKey k)
  obtain ⟨⟨hw, hG1, hG2, ksQ, πQ, hmut⟩, -⟩ := hwf.sliceChamber hskew0 hup0 hk
  set G := (colMat fun a => w *ᵥ simple (σs a))ᵀ * companion B *
    colMat fun a => w *ᵥ simple (σs a) with hGdef
  have hQskew := quiverOfGram_isSkew G
  have hQup := quiverOfGram_upper hG2
  have hQconn := isConnected_of_mutateSeq_eq hconn0 hmut
  have hcompQ := companion_quiverOfGram hG1
  have hcox01 : coxeter B * (colMat fun a => w *ᵥ simple (σs a)) =
      (colMat fun a => w *ᵥ simple (σs a)) * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hG1 rfl
    show reflProd (cartan B) simple * _ = _ * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew0 hup0, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) hG1 rfl
  have hcp01 := charpoly_eq_of_conj hdetP hcox01
  have hpoly01 := coxPoly_eq_of_charpoly hcp01 ℂ
  have hQwild := isWild_of_coxPoly_eq hpoly01 hwild0
  obtain ⟨sd1⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  have hρ01 : sd0.ρ = sd1.ρ := rho_eq_of_coxPoly_eq hpoly01 sd0 sd1
  obtain ⟨u1, hu1, hu1std⟩ := standard_axis hskew0 hup0 sd0 hw hustar hPos
    (fun a => colMat_mulVec_simple _ a) rfl hG1 hG2 hQconn hQwild sd1
  -- `B'` is in the mutation class of `Q₁`
  obtain ⟨ks1, π1, hks1⟩ := (MutEquiv.symm ⟨_, _, hmut⟩).trans (⟨ks, π, hks⟩ : MutEquiv B B')
  -- the seed order of a seed of `Q₁` with exchange matrix `B'`
  have htB : (seedOf (quiverOfGram G) ks1).B = relabel π1 B' := by rw [seedOf_B, hks1]
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hQskew hQup ks1
  set σ := σ0.trans π1
  have hU : companionAt (seedOf (quiverOfGram G) ks1).B σ0 = companionAt B' σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B' σ
  set wv : Fin n → Vec n := fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a)
  set L := colMat wv
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion (quiverOfGram G) * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter (quiverOfGram G) * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hQskew hQup hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B).charpoly := by
    rw [hcp01]; exact (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨σ, hcharp, fun lp lm x0 hlp hlm hx0 hpos S hSpos => ?_⟩
  rw [hρ01] at hlp hlm
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    transport hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  -- a generic value of `s` for `Q₁`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  have hgood : ∀ s ∈ S, (∀ x : ℤ × Fin n, tu sd1 x ≠ A / ((s : ℝ) ^ 2)) →
      BpGood B' σ lp lm s := by
    intro s hsS hsgen
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
    obtain ⟨hu, hψ⟩ := DerivedModel.transport_axis sd1 hκ hlp' hlm' hs0
    have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
      simp only [A]; field_simp
    rw [huA] at hu hψ
    unfold BpGood
    set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
    set u0 := A / (s : ℝ) ^ 2
    have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd1 u0) (L *ᵥ v) := by
      intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
    have hroots : ∀ a, IsRealRoot (cartan (quiverOfGram G)) (L *ᵥ simple a) := fun a => by
      rw [colMat_mulVec_simple]; exact hroot0 a
    have hgenL : ∀ k, IsWgen (cartan (quiverOfGram G)) (fun a => L *ᵥ simple a)
        (reflMat (cartan (quiverOfGram G)) (simple k)) := by
      intro k
      obtain ⟨l, hl⟩ := hgen0 k
      rw [hl]
      have : (fun a => L *ᵥ simple a) = fun a => (seedOf (quiverOfGram G) ks1).cvec (σ0 a) := by
        funext a; exact colMat_mulVec_simple wv a
      rw [this]; exact isWgen_of_list l
    have hiso : Lᵀ * cartan (quiverOfGram G) * L = U + Uᵀ := by
      rw [cartan_eq_companion_add hQskew hQup, Matrix.mul_add, Matrix.add_mul, hgram]
      congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
    -- the certificate at the standard chamber
    have hcert : ∀ (π' : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n),
        (∀ a, L *ᵥ Γ (π' a) = simple a) → CertifyOK0 B' σ π' Γ := by
      intro π' Γ hΓ
      have hLC : L * colMat (Γ ∘ π') = 1 := by
        have hc : L * colMat (Γ ∘ π') = colMat fun a => L *ᵥ Γ (π' a) := by
          ext r c; simp [colMat, mulVec, dotProduct, mul_apply]
        rw [hc]
        ext r c; simp only [hΓ, colMat, simple, Matrix.of_apply, Pi.single_apply, one_apply]
      have hCL : colMat (Γ ∘ π') * L = 1 := mul_eq_one_comm.1 hLC
      refine ⟨1, wv, Or.inl rfl, fun k => ?_, fun k => realRoot_ne_zero hQskew (hroot0 k),
        fun k => realRoot_nonneg_or_nonpos _ hQskew (hroot0 k), ?_⟩
      · rw [one_smul, ← colMat_mulVec_simple wv k, mulVec_mulVec, hCL, one_mulVec]
      · have := hst0; rw [hU] at this; exact this
    -- the Perron functionals of `Q₁` along `L`
    have hevp : ∀ v, ev lp v = κp * ev (ellP sd1) (L *ᵥ v) := by
      intro v; rw [ev_eq_dotProduct, hlp', toReal_mulVec, ev_eq_dotProduct]
    have hevm : ∀ v, ev lm v = (-κm) * ev (qF sd1) (L *ᵥ v) := by
      intro v
      rw [ev_eq_dotProduct, hlm', toReal_mulVec, ev_eq_dotProduct, qF, neg_dotProduct]; ring
    have hgen' : ∀ x, tu sd1 x ≠ u0 := hsgen
    -- the start of the walk is the axis chamber at `u₀`
    have hstart : ∀ Γ1 : Fin n → Vec n, (∃ (w0 : Mat n) (τ0 : Equiv.Perm (Fin n)),
        IsW (cartan (quiverOfGram G)) w0 ∧ PosSys (quiverOfGram G) (phiU sd1 u0) = WPos (quiverOfGram G) w0 ∧
          ∀ i, L *ᵥ Γ1 i = w0 *ᵥ simple (τ0 i)) →
        WState sd1 (fun i => L *ᵥ Γ1 i) {x | tu sd1 x < u0} := by
      rintro Γ1 ⟨w0, τ0, hw0, hP0, hLΓ⟩
      refine ⟨⟨u0, hu, ∅, by simp, by ext x; simp [SJ]⟩, w0, τ0, hw0, ?_, hLΓ⟩
      rw [← hP0, posSys_phiU' hQskew hQup hQconn hQwild sd1 hu hgen']
    rcases lt_or_gt_of_ne hκp with hneg | hposκ
    · -- `κ₊ < 0`: run the descent for `-ψ` and negate
      have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd1 u0) (L *ᵥ v) := by
        intro v; rw [ev_neg_fun, hψv]; ring
      have hη : 0 < -((s : ℝ) * κp) := by nlinarith
      obtain ⟨hterm, -⟩ := prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
        hgenL hη hu hgen' hψ'
      have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
        intro a; rw [hψv]
        exact mul_ne_zero (mul_ne_zero hs0.ne' hκp)
          (phiU_generic' hQskew hQup hQconn hQwild sd1 hu hgen' _ (hroots a))
      have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
        funext a
        unfold normPos
        rw [ev_neg_fun]
        rcases lt_or_gt_of_ne (hψe a) with h | h
        · rw [if_pos h, if_neg (by linarith), neg_neg]
        · rw [if_neg (by linarith), if_pos (by linarith)]
      refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hΓterm => ?_⟩
      · refine hterm (fun k i => -chain k i) ?_ (fun k => dstep_neg (hchain k))
        rw [← hΓ0]; funext a; simp [h0]
      · have hreach' : Relation.ReflTransGen (DStep (U + Uᵀ) (-ψ))
            (fun a => normPos (-ψ) (simple a)) (fun i => -Γ i) := by
          rw [← hΓ0]
          clear hΓterm
          induction hreach with
          | refl => exact .refl
          | tail _ hstep ih => exact ih.tail (dstep_neg hstep)
        have hterm' : ∀ Γ', ¬ DStep (U + Uᵀ) (-ψ) (fun i => -Γ i) Γ' := by
          intro Γ' h
          have := dstep_neg h
          simp only [neg_neg] at this
          exact hΓterm _ this
        have h0 := hstart _ (prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
          hroots hgenL hη hu hgen' hψ' hreach' hterm')
        have hevp' : ∀ v, ev (-lp) v = (-κp) * ev (ellP sd1) (L *ᵥ v) := by
          intro v; rw [ev_neg_fun, hevp]; ring
        have hevm' : ∀ v, ev (-lm) v = κm * ev (qF sd1) (L *ᵥ v) := by
          intro v; rw [ev_neg_fun, hevm]; ring
        have hκm : 0 < κm := by nlinarith
        obtain ⟨h1, h2, h3⟩ := walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert
          hu hu1 hu1std h0 (by linarith : 0 < -κp) hκm hevp' hevm'
        refine ⟨h1.of_neg, h2.of_neg, ?_⟩
        rcases h3 with h | h
        · exact Or.inl h.of_neg
        · exact Or.inr h.of_neg
    · have hη : 0 < (s : ℝ) * κp := mul_pos hs0 hposκ
      obtain ⟨hterm, -⟩ := prop_descent hQskew hQup hQconn hQwild sd1 i0 hgram hUunit hroots
        hgenL hη hu hgen' hψv
      refine ⟨hterm, fun Γ hreach hΓterm => ?_⟩
      have h0 := hstart _ (prop_descent_terminal hQskew hQup hQconn hQwild sd1 i0 hgram hUunit
        hroots hgenL hη hu hgen' hψv hreach hΓterm)
      have hκm : 0 < -κm := by nlinarith
      exact walk_conclusion hQskew hQup hQconn hQwild sd1 i0 hiso hgram hcert hu hu1 hu1std h0
        hposκ hκm hevp hevm
  classical
  refine le_trans (Finset.card_le_card ?_) (card_nongeneric_le hQskew hQup sd1 hA S hSpos)
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  refine ⟨hs.1, ?_⟩
  by_contra hng
  push Not at hng
  exact hs.2 (hgood s hs.1 hng)


end TF

end QuiverMutation
