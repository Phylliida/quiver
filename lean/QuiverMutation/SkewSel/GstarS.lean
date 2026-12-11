import QuiverMutation.SkewSel.SliceChamberS
import QuiverMutation.SkewSel.NuBoundS
import QuiverMutation.Gstar

/-!
# Lemma `gstar`, species form: heights of simple roots on the axis are bounded below

`IsSymz d B`, `B` upper labelled, connected and wild with weights `≤ β`, `0 < d_i ≤ D`, `u` `δ`-good
(`|log u − log u(X)| ≥ δ` on the transjective classes). The chamber of `φ_u = phiUS d sd u` is the slice
chamber of the section `{x : u(x) < u}` (`axis_chamber_secS`) with simple roots `w e_v`, and

  `φ_u(w e_v) / √u ≥ min(δ, 2) · √(KgS n β D · |ℓ⁺·y⁺|)`.

* `heightsS` (Lemma `heights`): every positive root `β` of the chamber has `φ_u(β)/√u ≥ min(δ,2) √|p(β)q(β)|`.
* `frame_eig_dataS`, `nu_transport_geS`: in any Gram frame `L` (`Lᵀ U₀ L = companionS d' Q`, `ΦL = L Φ_Q`,
  `det L = ±1`) with `|Q| ≤ β`, `d' ≤ D`, a nonzero `ν(L e_a) = |ℓ⁺(L e_a) ℓ⁻(L e_a)| / |ℓ⁺·y⁺|` is at least
  `KgS n β D` (Liouville, `K_geS`).
* `gstarS`: the explicit bound, with the section `k` and its frame `w` (`SecFrameS d B k w`).
The slice quiver `relabel σ (secQ B k)` has the same weights `|b_ab|` as `B`, so no trace bound is needed here.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- **Lemma `heights`** (species). -/
theorem heightsS (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
    (sd : SpectralData B) {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tuS d sd x)|) {β : Vec n}
    (hβ : β ∈ PosSys B (phiUS d sd u)) :
    min δ 2 * Real.sqrt |ev (pFS d sd) β * ev (qFS d sd) β| ≤ ev (phiUS d sd u) β / Real.sqrt u := by
  have hF := axisFactsS h hup hconn hwild sd
  obtain ⟨hr, hpos⟩ := hβ
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hT : ∀ x : ℤ × Fin n, Real.sqrt |ev (pFS d sd) (tclassS B x.1 x.2) * ev (qFS d sd) (tclassS B x.1 x.2)| =
      ev (qFS d sd) (tclassS B x.1 x.2) * Real.sqrt (tuS d sd x) := by
    intro x
    have hq : 0 < ev (qFS d sd) (tclassS B x.1 x.2) := qFS_tclassS_pos h hup sd x.1 x.2
    have hpu : ev (pFS d sd) (tclassS B x.1 x.2) = tuS d sd x * ev (qFS d sd) (tclassS B x.1 x.2) := by
      simp only [tuS]; field_simp
    rw [hpu, show tuS d sd x * ev (qFS d sd) (tclassS B x.1 x.2) * ev (qFS d sd) (tclassS B x.1 x.2) =
      tuS d sd x * ev (qFS d sd) (tclassS B x.1 x.2) ^ 2 by ring,
      abs_of_nonneg (by have := tuS_pos h hup sd x; positivity),
      Real.sqrt_mul (tuS_pos h hup sd x).le, Real.sqrt_sq hq.le, mul_comm]
  by_cases hp : ∃ x : ℤ × Fin n, β = tclassS B x.1 x.2
  · obtain ⟨x, rfl⟩ := hp
    have hq : 0 < ev (qFS d sd) (tclassS B x.1 x.2) := qFS_tclassS_pos h hup sd x.1 x.2
    have hφ := ev_phiUS_tclassS h hup sd u x.1 x.2
    rw [hφ] at hpos ⊢
    have hux : tuS d sd x < u := by nlinarith
    have hux0 := tuS_pos h hup sd x
    have hlog : δ ≤ Real.log u - Real.log (tuS d sd x) := by
      have := hgood x
      rwa [abs_of_nonneg (by linarith [Real.log_lt_log hux0 hux])] at this
    have key := le_trans hlog (log_sub_le_div_sqrt hux0 hux.le)
    rw [hT x]
    have hsx := Real.sqrt_pos.2 hux0
    have h1 : δ * Real.sqrt (tuS d sd x) ≤ (u - tuS d sd x) / Real.sqrt u := by
      rw [le_div_iff₀ (mul_pos hsu hsx)] at key
      rw [le_div_iff₀ hsu]; nlinarith
    calc min δ 2 * (ev (qFS d sd) (tclassS B x.1 x.2) * Real.sqrt (tuS d sd x))
        ≤ δ * (ev (qFS d sd) (tclassS B x.1 x.2) * Real.sqrt (tuS d sd x)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ev (qFS d sd) (tclassS B x.1 x.2) * (δ * Real.sqrt (tuS d sd x)) := by ring
      _ ≤ ev (qFS d sd) (tclassS B x.1 x.2) * ((u - tuS d sd x) / Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ = ev (qFS d sd) (tclassS B x.1 x.2) * (u - tuS d sd x) / Real.sqrt u := by ring
  by_cases hn : ∃ x : ℤ × Fin n, β = -tclassS B x.1 x.2
  · obtain ⟨x, rfl⟩ := hn
    have hq : 0 < ev (qFS d sd) (tclassS B x.1 x.2) := qFS_tclassS_pos h hup sd x.1 x.2
    have hφ := ev_phiUS_tclassS h hup sd u x.1 x.2
    rw [ev_neg, hφ] at hpos
    simp only [ev_neg]
    rw [hφ, neg_mul_neg]
    have hux : u < tuS d sd x := by nlinarith
    have hux0 := tuS_pos h hup sd x
    have hlog : δ ≤ Real.log (tuS d sd x) - Real.log u := by
      have := hgood x
      rwa [abs_of_nonpos (by linarith [Real.log_lt_log hu hux]), neg_sub] at this
    have key := le_trans hlog (log_sub_le_div_sqrt hu hux.le)
    rw [hT x]
    have hsx := Real.sqrt_pos.2 hux0
    have h1 : δ * Real.sqrt (tuS d sd x) ≤ (tuS d sd x - u) / Real.sqrt u := by
      rw [le_div_iff₀ (mul_pos hsx hsu)] at key
      rw [le_div_iff₀ hsu]
      have hsq : Real.sqrt (tuS d sd x) * Real.sqrt (tuS d sd x) = tuS d sd x :=
        Real.mul_self_sqrt hux0.le
      nlinarith
    calc min δ 2 * (ev (qFS d sd) (tclassS B x.1 x.2) * Real.sqrt (tuS d sd x))
        ≤ δ * (ev (qFS d sd) (tclassS B x.1 x.2) * Real.sqrt (tuS d sd x)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ev (qFS d sd) (tclassS B x.1 x.2) * (δ * Real.sqrt (tuS d sd x)) := by ring
      _ ≤ ev (qFS d sd) (tclassS B x.1 x.2) * ((tuS d sd x - u) / Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ = -(ev (qFS d sd) (tclassS B x.1 x.2) * (u - tuS d sd x)) / Real.sqrt u := by ring
  -- `β` regular: it is a positive root, and AM-GM applies
  push Not at hp hn
  have hpr : PosRoot B β := by
    refine ⟨hr, ?_⟩
    rcases realRootS_sign h hr with hnn | hnp
    · exact hnn
    · exfalso
      have hpr' : PosRoot B (-β) := ⟨Skew.realRoot_neg h hr, fun i => by simpa using hnp i⟩
      have := ev_phiUS_regular sd hF hu hpr' (fun m a he => hn (m, a) (by rw [← neg_neg β, he]))
        (fun m a he => hp (m, a) (by rw [← neg_neg β, he, neg_neg]))
      rw [ev_neg] at this; linarith
  obtain ⟨hp', hq'⟩ := hF.perron hpr (fun m a => hp (m, a)) (fun m a => hn (m, a))
  rw [ev_phiUS]
  set P := ev (pFS d sd) β
  set Q := ev (qFS d sd) β
  have habs : |P * Q| = (Real.sqrt u * Q) * (-P / Real.sqrt u) := by
    rw [abs_of_neg (mul_neg_of_neg_of_pos hp' hq')]; field_simp
  have hx : 0 ≤ Real.sqrt u * Q := by positivity
  have hy : 0 ≤ -P / Real.sqrt u := div_nonneg (by linarith) hsu.le
  have hamgm : 2 * Real.sqrt |P * Q| ≤ Real.sqrt u * Q + -P / Real.sqrt u := by
    rw [habs, Real.sqrt_mul hx]
    nlinarith [sq_nonneg (Real.sqrt (Real.sqrt u * Q) - Real.sqrt (-P / Real.sqrt u)),
      Real.sq_sqrt hx, Real.sq_sqrt hy]
  have he : (u * Q - P) / Real.sqrt u = Real.sqrt u * Q + -P / Real.sqrt u := by
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    field_simp; nlinarith [hsq]
  rw [he]
  calc min δ 2 * Real.sqrt |P * Q| ≤ 2 * Real.sqrt |P * Q| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
    _ ≤ _ := hamgm

/-- The transported eigen-data of a Gram frame `L`. -/
lemma frame_eig_dataS {d0 d' : Fin n → ℤ} {B0 Q L : Mat n} (h0 : IsSymz d0 B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (hgram : Lᵀ * companionS d0 B0 * L = companionS d' Q) (hdetL : IsUnit L.det)
    (hcox : coxeter B0 * L = L * (coxUnitS Q).val) :
    ∃ y ℓ : Fin n → ℝ, (toReal (coxUnitS Q).val).charpoly.rootMultiplicity sd.ρ = 1 ∧
      toReal (coxUnitS Q).val *ᵥ y = sd.ρ • y ∧ y ≠ 0 ∧
      (toReal (coxUnitS Q).val)ᵀ *ᵥ ℓ = sd.ρ • ℓ ∧ ℓ ≠ 0 ∧ ℓ ⬝ᵥ y = ellPS d0 sd ⬝ᵥ sd.yp ∧
      (∀ a, ℓ a = ev (ellPS d0 sd) (L *ᵥ simple a)) ∧
      ∀ a, (y ᵥ* toReal (companionS d' Q)) a = ev (ellMS d0 sd) (L *ᵥ simple a) := by
  set c := (coxUnitS Q).val
  set Li := (toReal L)⁻¹ with hLi
  have hdetP : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hR1 : toReal L * Li = 1 := mul_nonsing_inv _ hdetP
  have hR2 : Li * toReal L = 1 := nonsing_inv_mul _ hdetP
  have hcR : toReal c = Li * toReal (coxeter B0) * toReal L := by
    have h' := congrArg toReal hcox
    rw [toReal_mul, toReal_mul] at h'
    calc toReal c = Li * (toReal L * toReal c) := by rw [← Matrix.mul_assoc, hR2, Matrix.one_mul]
      _ = _ := by rw [← h', Matrix.mul_assoc]
  set y := Li *ᵥ sd.yp with hy
  set ℓ := ellPS d0 sd ᵥ* toReal L with hℓ
  have hLy : toReal L *ᵥ y = sd.yp := by rw [hy, mulVec_mulVec, hR1, one_mulVec]
  have hsimple : (toReal c).charpoly.rootMultiplicity sd.ρ = 1 := by
    have h1 : (coxeter B0).charpoly = c.charpoly := charpoly_eq_of_conj hdetL hcox
    have h2 : (toReal c).charpoly = coxPoly ℝ B0 := by
      rw [toReal, Matrix.charpoly_map, ← h1]; rfl
    rw [h2]; exact sd.simple
  have hyE : toReal c *ᵥ y = sd.ρ • y := by
    rw [hcR, hy, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hR1,
      Matrix.mul_one, ← mulVec_mulVec, sd.yp_eig, mulVec_smul]
  have hn : 0 < n := pos_of_spectralData sd
  have hy0 : y ≠ 0 := by
    intro h0
    have := hLy; rw [h0, mulVec_zero] at this
    have hp := sd.yp_pos ⟨0, hn⟩
    rw [← this] at hp; simp at hp
  have hEP : ellPS d0 sd ᵥ* toReal (coxeter B0) = sd.ρ • ellPS d0 sd := by
    ext i
    have := ellPS_coxeter h0 hup sd (Pi.single i 1)
    rw [dotProduct_mulVec] at this
    simpa [dotProduct, Pi.single_apply] using this
  have hℓE : (toReal c)ᵀ *ᵥ ℓ = sd.ρ • ℓ := by
    rw [mulVec_transpose, hcR, hℓ, vecMul_vecMul,
      show toReal L * (Li * toReal (coxeter B0) * toReal L) = toReal (coxeter B0) * toReal L by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR1, Matrix.one_mul],
      ← vecMul_vecMul, hEP, smul_vecMul]
  have hℓy : ℓ ⬝ᵥ y = ellPS d0 sd ⬝ᵥ sd.yp := by
    rw [hℓ, ← dotProduct_mulVec, hLy]
  have hpos := (axisFactsS h0 hup hconn hwild sd).ellP_yp
  have hℓ0 : ℓ ≠ 0 := by
    intro h0'; rw [h0', zero_dotProduct] at hℓy; linarith
  have hyU : y ᵥ* toReal (companionS d' Q) = ellMS d0 sd ᵥ* toReal L := by
    have hG : toReal (companionS d' Q) = (toReal L)ᵀ * toReal (companionS d0 B0) * toReal L := by
      rw [← toReal_transpose, ← toReal_mul, ← toReal_mul, hgram]
    rw [hG, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, hLy]
    rfl
  refine ⟨y, ℓ, hsimple, hyE, hy0, hℓE, hℓ0, hℓy, fun a => ?_, fun a => ?_⟩
  · rw [hℓ, Accel.vecMul_toReal_apply]
  · rw [hyU, Accel.vecMul_toReal_apply]

/-- **`ν` in a Gram frame** (species `nuF_transport` + `nu_lower`): a nonzero `ν(L e_a)` is at least
`KgS n β D` when the frame quiver has weights `≤ β` and symmetrizer `≤ D`. -/
theorem nu_transport_geS {d0 d' : Fin n → ℤ} {B0 Q L : Mat n} (h0 : IsSymz d0 B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (hQ : IsSymz d' Q)
    (hgram : Lᵀ * companionS d0 B0 * L = companionS d' Q) (hdetL : IsUnit L.det)
    (hcox : coxeter B0 * L = L * (coxUnitS Q).val) {β D : ℕ} (hβ : ∀ i j, |Q i j| ≤ β)
    (hD : ∀ i, d' i ≤ D) (a : Fin n)
    (hne : ev (ellPS d0 sd) (L *ᵥ simple a) * ev (ellMS d0 sd) (L *ᵥ simple a) ≠ 0) :
    KgS n β D ≤ |ev (ellPS d0 sd) (L *ᵥ simple a) * ev (ellMS d0 sd) (L *ᵥ simple a)| /
      |ellPS d0 sd ⬝ᵥ sd.yp| := by
  obtain ⟨y, ℓ, hsimple, hyE, hy0, hℓE, hℓ0, hℓy, hℓa, hya⟩ :=
    frame_eig_dataS h0 hup hconn hwild sd hgram hdetL hcox
  have hpos := (axisFactsS h0 hup hconn hwild sd).ellP_yp
  have key := K_geS hβ (fun i => ⟨hQ.pos i, hD i⟩) hsimple hyE hy0 hℓE hℓ0 (by rw [hℓy]; exact hpos.ne')
    a a (by rw [hℓa, hya]; exact hne)
  rwa [hℓa, hya, hℓy] at key

/-- **Lemma `gstar`** (species, explicit form). -/
theorem gstarS (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
    (sd : SpectralData B) {β D : ℕ} (hβ : ∀ i j, |B i j| ≤ β) (hD : ∀ i, d i ≤ D)
    {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tuS d sd x)|) :
    ∃ (k : Fin n → ℤ) (w : Mat n), IsSection B k ∧ SecFrameS d B k w ∧
      PosSys B (phiUS d sd u) = WPos B w ∧ ∀ v,
      min δ 2 * Real.sqrt (KgS n β D * |ellPS d sd ⬝ᵥ sd.yp|) ≤
        ev (phiUS d sd u) (w *ᵥ simple v) / Real.sqrt u := by
  have hgen : ∀ x, tuS d sd x ≠ u := by
    intro x h'
    have := hgood x
    rw [h', sub_self, abs_zero] at this; linarith
  obtain ⟨k, w, hk, -, hw, -, hPos, -⟩ := axis_chamber_secS h hup hconn sd hu hgen
  obtain ⟨hgram, hQ, -⟩ := sliceChamberS h hup hk hw
  set σ := Tuple.sort (secKey k)
  set P := colMat fun a => w *ᵥ simple (σ a)
  have hdetP : IsUnit P.det := isUnit_det_of_gramS h rfl hgram
  have hcox : coxeter B * P = P * coxeterAtS (secQ B k) σ :=
    coxeter_conj_of_gramS h hup (secQ_symz h k) hdetP.ne_zero hgram
  have hβQ : ∀ i j, |relabel σ (secQ B k) i j| ≤ β := fun i j => by
    rw [relabel_apply]; unfold secQ; split_ifs <;> simp [abs_neg, hβ]
  refine ⟨k, w, hk, hw, hPos, fun v => ?_⟩
  set a := σ.symm v
  have hPa : P *ᵥ simple a = w *ᵥ simple v := by
    rw [colMat_mulVec_simple]; simp [a]
  have hmem : w *ᵥ simple v ∈ PosSys B (phiUS d sd u) := by
    rw [hPos]
    exact ⟨simple v, ⟨IsRealRoot.simple v, fun i => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
  have hh := heightsS h hup hconn hwild sd hu hδ hgood hmem
  have hroot : IsRealRoot (cartan B) (w *ᵥ simple v) := hw.1.isRealRoot (IsRealRoot.simple v)
  have hne : ev (ellPS d sd) (P *ᵥ simple a) * ev (ellMS d sd) (P *ᵥ simple a) ≠ 0 := by
    rw [hPa]
    exact mul_ne_zero (ell_neS h hup hconn hwild sd hroot) (ellM_neS h hup hconn hwild sd hroot)
  have hlow := nu_transport_geS h hup hconn hwild sd (isSymz_relabel (secQ_symz h k) σ) hgram hdetP hcox
    hβQ (fun i => hD (σ i)) a hne
  rw [hPa] at hlow
  have hE : 0 < |ellPS d sd ⬝ᵥ sd.yp| := abs_pos.2 (axisFactsS h hup hconn hwild sd).ellP_yp.ne'
  have hkey : KgS n β D * |ellPS d sd ⬝ᵥ sd.yp| ≤
      |ev (pFS d sd) (w *ᵥ simple v) * ev (qFS d sd) (w *ᵥ simple v)| := by
    rw [le_div_iff₀ hE] at hlow
    simpa only [pFS, qFS, ev_negS, neg_mul_neg] using hlow
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkey) (le_min hδ.le (by norm_num))

end QuiverMutation.SkewSel
