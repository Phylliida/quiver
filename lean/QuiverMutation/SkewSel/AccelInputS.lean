import QuiverMutation.SkewSel.GstarS
import QuiverMutation.SkewSel.CertStageS
import QuiverMutation.SkewUG.AccelPolyS
import QuiverMutation.CertStage

/-!
# The chamber order and the ACCEL-R entry at a species seed order

Setting: `IsSymz d0 B0` (upper labelled acyclic seed, spectral data `sd`), input `IsSymz d B'` at the order `σ`,
`SeedHypsS d0 d B0 B' σ L` (`Lᵀ U₀ L = companionAtS d B' σ`, `L e_a` real roots generating `W`, `ΦL = LΦ_in`).

* `chamber_orderS` (species `CertStage.chamber_order`): if `L Γ_i = w₀ e_{π i}` for the frame `w₀` of a section
  (`SecFrameS d0 B0 k w₀`), then for the order `π' = sort(secKey k) ⋯ π⁻¹` the Gram matrix `gramAt U_in Γ π'` is
  acyclic (`IsAcyclicGramS`, diagonal `d0 ∘ σ_k`), `det (colMat (Γ ∘ π')) = ±1`, and every
  `P⁻¹ Φ_in^m e_k` is a real root of the Gram quiver: the hypotheses `hG'`, `hdet`, `hroots` of
  `certStageCS_complete`.
* `descent_start_invS`: the signed input basis `L (±e_a)` (`normPos ψ`) is a valid ACCEL-R start (`DInvS`) for
  `φ_u` when `ψ = η φ_u ∘ L` and `φ_u` is generic.
* `accel_input_good_atS` (species `Accel.accel_input_good_at`, relational run of `SkewUG.AccS.accelPolyS'`): with
  the chamber frame `w₀` of `φ_u` as input, the ACCEL-R run from the start state ends at `w₀ Π` within
  `n log₂ Bn + n·ubdS(n, Bn)·(n log₂ Bn + 1)` macro-steps, whenever `|ψ(e_a)| ≤ H ≤ η h Bn` and `h` is a lower bound
  for the heights `φ_u(w₀ e_v)`.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ}

/-- Conjugate Coxeter powers: `Φ₀^m L = L Φ_in^m`. -/
lemma coxPowS_conj {d0 : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)} (h0 : IsSymz d0 B0)
    (hup : UpperLabelled B0) (hcox : coxeter B0 * L = L * coxeterAtS B' σ) (m : ℤ) :
    coxPowS B0 m * L = L * coxPowS (relabel σ B') m := by
  have hs : SemiconjBy L (coxUnitS (relabel σ B')) (coxUnitS B0) := by
    show L * (coxUnitS (relabel σ B')).val = (coxUnitS B0).val * L
    rw [coxUnitS_val_eq h0 hup]; exact hcox.symm
  exact (hs.units_zpow_right m).symm

/-- **The input-frame chamber basis in a triangular order** (species `chamber_order`). -/
theorem chamber_orderS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hd : IsSymz d B') (hprod : ∏ i, d i = ∏ i, d0 i)
    (hS : SeedHypsS d0 d B0 B' σ L) {k : Fin n → ℤ} (hk : IsSection B0 k) {w0 : Mat n}
    (hw0 : SecFrameS d0 B0 k w0) {Γ : Fin n → Vec n} {π : Equiv.Perm (Fin n)}
    (hΓ : ∀ i, L *ᵥ Γ i = w0 *ᵥ simple (π i)) :
    ∃ π' : Equiv.Perm (Fin n),
      IsAcyclicGramS (fun a => gramAt (companionAtS d B' σ) Γ π' a a) (gramAt (companionAtS d B' σ) Γ π') ∧
      IsUnit (colMat (Γ ∘ π')).det ∧
      ∀ (m : ℤ) (k' : Fin n), IsRealRoot (cartan (quiverOfGramS (fun a => gramAt (companionAtS d B' σ) Γ π' a a)
        (gramAt (companionAtS d B' σ) Γ π'))) ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') m *ᵥ simple k')) := by
  set σs := Tuple.sort (secKey k)
  set π' : Equiv.Perm (Fin n) := σs.trans π.symm
  obtain ⟨hsl, hQs, hQup⟩ := sliceChamberS h0 hup hk hw0
  have hLΓ : ∀ a, L *ᵥ (Γ ∘ π') a = w0 *ᵥ simple (σs a) := by
    intro a
    simp only [Function.comp_apply, π', Equiv.trans_apply]
    rw [hΓ, Equiv.apply_symm_apply]
  set P := colMat (Γ ∘ π') with hPdef
  set Psl := colMat fun a => w0 *ᵥ simple (σs a) with hPsl
  have hLP : L * P = Psl := by rw [CertStage.mul_colMat]; congr 1; funext a; exact hLΓ a
  have hG : gramAt (companionAtS d B' σ) Γ π' = companionS (d0 ∘ σs) (relabel σs (secQ B0 k)) := by
    show Pᵀ * companionAtS d B' σ * P = _
    rw [← hS.frame.1, show companionS (d0 ∘ σs) (relabel σs (secQ B0 k)) = companionAtS d0 (secQ B0 k) σs from rfl,
      ← hsl, ← hLP, transpose_mul]
    simp only [Matrix.mul_assoc]
  have hdiag : (fun a => gramAt (companionAtS d B' σ) Γ π' a a) = d0 ∘ σs := by
    funext a; rw [hG]; simp [companionS]
  have hacyc := isAcyclicGramS_companionS hQs hQup
  have hdetP : IsUnit P.det := by
    have hd' := isSymz_relabel hd σ
    refine isUnit_det_of_gramS (d := d0) (B := secQ B0 k) (o := σs) hd' ?_ ?_
    · rw [show (∏ i, (d ∘ σ) i) = ∏ i, d (σ i) from rfl, Equiv.prod_comp σ d, hprod]
    · show Pᵀ * companionAtS d B' σ * P = _
      have := hG; exact this
  refine ⟨π', by rw [hdiag, hG]; exact hacyc, hdetP, fun m k' => ?_⟩
  rw [hdiag, hG, quiverOfGramS_companionS hQs, AdjDescent.cartan_relabel_secQ]
  -- `P⁻¹ x = (w₀⁻¹ L x) ∘ σs`
  obtain ⟨N, hN, hNw, hwN⟩ := SkewUG.AccS.isW_inv hw0.1
  set x := coxPowS (relabel σ B') m *ᵥ simple k'
  have hLx : L *ᵥ x = coxPowS B0 m *ᵥ (L *ᵥ simple k') := by
    simp only [x, mulVec_mulVec, coxPowS_conj h0 hup hS.coxeter m]
  have hyr : IsRealRoot (cartan B0) (N *ᵥ (L *ᵥ x)) := by
    rw [hLx]; exact hN.isRealRoot ((isW_coxPowS h0 hup m).isRealRoot (hS.frame.2.1 k'))
  have hPy : P *ᵥ ((N *ᵥ (L *ᵥ x)) ∘ σs) = x := by
    have h1 : Psl *ᵥ ((N *ᵥ (L *ᵥ x)) ∘ σs) = w0 *ᵥ (N *ᵥ (L *ᵥ x)) := AdjDescent.colMat_frame_mulVec w0 σs _
    have h2 : w0 *ᵥ (N *ᵥ (L *ᵥ x)) = L *ᵥ x := by rw [mulVec_mulVec, hwN, one_mulVec]
    have h3 : L *ᵥ (P *ᵥ ((N *ᵥ (L *ᵥ x)) ∘ σs)) = L *ᵥ x := by rw [mulVec_mulVec, hLP, h1, h2]
    have hinj : ∀ y z : Vec n, L *ᵥ y = L *ᵥ z → y = z := fun y z hyz => by
      have := congrArg (L⁻¹ *ᵥ ·) hyz
      simpa only [mulVec_mulVec, nonsing_inv_mul L hS.det, one_mulVec] using this
    exact hinj _ _ h3
  rw [← hPy, mulVec_mulVec, nonsing_inv_mul P hdetP, one_mulVec]
  exact AdjDescent.isRealRoot_reindex hyr σs

/-- **The signed input basis is a valid ACCEL-R start** (species `TF.descent_start_inv`). -/
theorem descent_start_invS {d0 : Fin n → ℤ} {B0 U L : Mat n} (h0 : IsSymz d0 B0)
    (hT : IsTransportS d0 B0 U L) (hdetL : IsUnit L.det) {φ ψ : Fin n → ℝ} (hgen : Generic B0 φ)
    {η : ℝ} (hη : 0 < η) (hψ : ∀ v : Vec n, ev ψ v = η * ev φ (L *ᵥ v)) :
    SkewUG.AccS.DInvS d0 B0 φ (fun a => L *ᵥ normPos ψ (simple a)) := by
  set ε : Fin n → ℤ := fun a => if ev ψ (simple a) < 0 then -1 else 1 with hεdef
  have hεpm : ∀ a, ε a = 1 ∨ ε a = -1 := fun a => by simp only [ε]; split_ifs <;> simp
  have hΓ : ∀ a, L *ᵥ normPos ψ (simple a) = ε a • (L *ᵥ simple a) := fun a => by
    simp only [normPos, ε]; split_ifs <;> simp [mulVec_neg]
  have hroot : ∀ a, IsRealRoot (cartan B0) (L *ᵥ normPos ψ (simple a)) := fun a => by
    rw [hΓ]; exact SkewUG.AccS.smul_pm_realRoot h0 (hεpm a) (hT.2.1 a)
  refine ⟨fun a => ⟨hroot a, ?_⟩, ?_, fun k => ?_⟩
  · have h1 := ev_normPos ψ (simple a)
    rw [hψ] at h1
    have hne : ev φ (L *ᵥ simple a) ≠ 0 := hgen _ (hT.2.1 a)
    have h2 : ev ψ (simple a) ≠ 0 := by rw [hψ]; exact mul_ne_zero hη.ne' hne
    have h3 : 0 < |ev ψ (simple a)| := abs_pos.2 h2
    rw [← h1] at h3
    exact pos_of_mul_pos_right h3 hη.le
  · have hcol : colMat (fun a => L *ᵥ normPos ψ (simple a)) = L * diagonal ε := by
      ext i j
      simp only [colMat, of_apply, hΓ, Pi.smul_apply, smul_eq_mul, mul_diagonal]
      simp [mulVec, dotProduct, simple, Pi.single_apply, mul_comm]
    rw [hcol, det_mul, det_diagonal]
    refine hdetL.mul (Int.isUnit_iff.2 ?_)
    have : ∀ s : Finset (Fin n), (∏ a ∈ s, ε a) = 1 ∨ (∏ a ∈ s, ε a) = -1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        rcases hεpm a with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2] <;> simp
    exact this Finset.univ
  · have hrefl : ∀ a, reflMatS d0 B0 (L *ᵥ normPos ψ (simple a)) =
        reflMatS d0 B0 (L *ᵥ simple a) := fun a => by
      rw [hΓ]; exact SkewUG.AccS.reflMatS_smul_pm h0 (hεpm a) (hT.2.1 a)
    have hconv : ∀ M, IsWgenS d0 B0 (fun a => L *ᵥ simple a) M →
        IsWgenS d0 B0 (fun a => L *ᵥ normPos ψ (simple a)) M := by
      intro M hM
      induction hM with
      | one => exact .one
      | @mul a M _ ih =>
        show IsWgenS d0 B0 _ (reflMatS d0 B0 (L *ᵥ simple a) * M)
        rw [← hrefl a]; exact .mul a ih
    exact hconv _ (hT.2.2 k)

/-- **ACCEL-R with the chamber frame as input** (species `Accel.accel_input_good_at`, for the relational run
`SkewUG.AccS.sysUGS`). -/
theorem accel_input_good_atS {d0 : Fin n → ℤ} {B0 U L : Mat n} (h0 : IsSymz d0 B0)
    (hT : IsTransportS d0 B0 U L) (hdetL : IsUnit L.det) {φ ψ : Fin n → ℝ} (hgen : Generic B0 φ)
    {w0 : Mat n} (hw0 : IsW (cartan B0) w0) (hP : PosSys B0 φ = WPos B0 w0) {η hh H : ℝ} (hη : 0 < η)
    (hh0 : 0 < hh) (hsimple : ∀ v, hh ≤ ev φ (w0 *ᵥ simple v)) (hψ : ∀ v : Vec n, ev ψ v = η * ev φ (L *ᵥ v))
    (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ} (hBn : H ≤ η * hh * Bn) :
    ∃ (Γ' : SkewUG.AccS.StS d0 B0 φ) (c t e : ℕ) (s : Bool),
      Accel.Call (SkewUG.AccS.sysUGS d0 B0 φ) (fun r => SkewUG.AccS.ubdS r Bn) Finset.univ
        ⟨fun a => L *ᵥ normPos ψ (simple a), descent_start_invS h0 hT hdetL hgen hη hψ⟩ Γ' c t e s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * SkewUG.AccS.ubdS n Bn * (n * Real.logb 2 Bn + 1) := by
  refine SkewUG.AccS.accelPolyS' h0 hgen hw0 hP hh0 hsimple (H0 := H / η) (div_pos hHpos hη) ?_ _ ?_
  · rw [div_le_iff₀ hη]; linarith [mul_comm (η * hh) (Bn : ℝ)]
  · intro a
    show ev φ (L *ᵥ normPos ψ (simple a)) ≤ H / η
    have hs : ev φ (L *ᵥ normPos ψ (simple a)) = |ev φ (L *ᵥ simple a)| := by
      unfold normPos
      rw [hψ]
      split_ifs with hc
      · rw [mulVec_neg, ev_neg, abs_of_neg (neg_of_mul_neg_right hc hη.le)]
      · push Not at hc
        rw [abs_of_nonneg (nonneg_of_mul_nonneg_right hc hη)]
    rw [hs, le_div_iff₀ hη]
    have := hH a
    rw [hψ, abs_mul, abs_of_pos hη] at this
    linarith

end QuiverMutation.SkewSel
