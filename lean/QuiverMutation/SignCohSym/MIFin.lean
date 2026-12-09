import QuiverMutation.SignCohSym.CSD

/-!
# C1, C2 for skew-symmetrizable seeds (copy of `SignCoh/MIFin.lean` with `Ψ_s[e_k]` rescaled by `1/d_k`)

`B` here is the group matrix (the integer skew form `Ω`); `d` are the dilogarithm weights.
* **C1**: `AsS = g_s Ψ⁻¹` and `AbS = Ψ⁻¹ g_s` lie in `G Ω Sk` (no terms on the ray `ℕ e_k`).
* **C2**: the diagonal data of `AbS` (resp. `AsS`) agrees with that of `g_s` at every `v ∈ Sk` with `ω(e_k, v) ≥ 0`
  (resp. `≤ 0`): P3-RESPONSE (3).
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries

variable {n : ℕ} {B : Mat n}

variable (d : Fin n → ℤ) (hB : IsSkew B) (k : Fin n)

/-- `g = csd`. -/
noncomputable abbrev gSS : (OpFam n)ˣ := csdS d hB

/-- `As = g Ψ⁻¹`. -/
noncomputable def AsS : (OpFam n)ˣ := csdS d hB * (PsiS d hB k)⁻¹

/-- `A = Ψ⁻¹ g`. -/
noncomputable def AbS : (OpFam n)ˣ := (PsiS d hB k)⁻¹ * csdS d hB

lemma WS_z0 : WzS d hB (z0 k) = PsiS d hB k :=
  WzS_eq_PsiS d hB (by rw [zval_z0, (lev_eq_zero_iff k).2 ((par_eb_iff k _).2 (by simp))]; rfl)
    (fun a _ ha => (lev_eq_zero_iff k).1 (by rw [zval_z0] at ha; exact_mod_cast ha))

lemma WS_neg_z0 : WzS d hB (-z0 k) = PsiS d hB k :=
  WzS_eq_PsiS d hB (by rw [zval_neg_z0, (lev_eq_zero_iff k).2 ((par_eb_iff k _).2 (by simp))]; rfl)
    (fun a _ ha => (lev_eq_zero_iff k).1 (by rw [zval_neg_z0] at ha; omega))

/-- **C1**: `As ∈ G B Sk`. -/
theorem AsS_mem : AsS d hB k ∈ G B (Sk k) (AddClosed.sk k) := by
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB (z0 k)
    (csdS_mem d hB)
  have hgm1 : gm = 1 := units_eq_one_of_empty (B := B) (G_mono (AddClosed.sall.neg (z0 k)) _
    (fun a ha => by have := ha.2; rw [zval_z0] at this; omega) hgm)
  rw [hgm1, mul_one] at e
  have hW : zeroPart B (Sall n) AddClosed.sall (z0 k) (csdS d hB) = PsiS d hB k := WS_z0 d hB k
  rw [hW] at e
  have : AsS d hB k = gp := by rw [AsS, e]; group
  rw [this]
  exact G_mono (AddClosed.sall.pos (z0 k)) (AddClosed.sk k) (fun a ha => ⟨ha.1, fun hp => by
    have := ha.2; rw [zval_z0, (lev_eq_zero_iff k).2 hp] at this; exact lt_irrefl _ this⟩) hgp

/-- **C1**: `A ∈ G B Sk`. -/
theorem AbS_mem : AbS d hB k ∈ G B (Sk k) (AddClosed.sk k) := by
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB (-z0 k)
    (csdS_mem d hB)
  have hgp1 : gp = 1 := units_eq_one_of_empty (B := B) (G_mono (AddClosed.sall.pos (-z0 k)) _
    (fun a ha => by have := ha.2; rw [zval_neg_z0] at this; omega) hgp)
  rw [hgp1, one_mul] at e
  have hW : zeroPart B (Sall n) AddClosed.sall (-z0 k) (csdS d hB) = PsiS d hB k := WS_neg_z0 d hB k
  rw [hW] at e
  have : AbS d hB k = gm := by rw [AbS, e]; group
  rw [this]
  exact G_mono (AddClosed.sall.neg (-z0 k)) (AddClosed.sk k) (fun a ha => ⟨ha.1, fun hp => by
    have := ha.2; rw [zval_neg_z0, (lev_eq_zero_iff k).2 hp] at this; exact lt_irrefl _ this⟩) hgm

/-! ### C2: the diagonal data of `A` and `As` -/

lemma PsiS_inv_mem_ray : (PsiS d hB k)⁻¹ ∈ G B (raySet (Sall n) (eb k)) ((AddClosed.sall (n := n)).ray (eb k)) :=
  (G B _ _).inv_mem (PsiS_mem_ray d hB k)

lemma parT_zeroPart_AbS {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : 0 ≤ om B (eb k) v) (m : Wt n) :
    parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (AbS d hB k)).val m =
      parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (csdS d hB)).val m := by
  set z := zfun B v
  have hzk : zval z (eb k) = om B (eb k) v := zval_zfun B v (eb k)
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z (csdS_mem d hB)
  set g0 := zeroPart B (Sall n) AddClosed.sall z (csdS d hB)
  have hΨi := PsiS_inv_mem_ray d hB k
  rcases lt_or_eq_of_le hα with hpos | hzero
  · have hΨiP : (PsiS d hB k)⁻¹ ∈ G B (Spos z (Sall n)) (AddClosed.sall.pos z) :=
      G_mono _ _ (ray_sub_side k z (fun x => 0 < x) (fun j hj => by
        rw [hzk]; exact nsmul_pos hpos (by omega))) hΨi
    have hdec : zeroPart B (Sall n) AddClosed.sall z (AbS d hB k) = g0 :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, _, (G _ _ _).mul_mem hΨiP hgp, gm, hgm, by
        rw [AbS, e]; group⟩
    rw [hdec]
  · have hΨZ : PsiS d hB k ∈ G B (Szero z (Sall n)) (AddClosed.sall.zero z) :=
      G_mono _ _ (ray_sub_side k z (fun x => x = 0) (fun j _ => by rw [hzk, ← hzero, smul_zero]))
        (PsiS_mem_ray d hB k)
    have hΨiZ := (G B _ _).inv_mem hΨZ
    have hc := conj_mem_pos AddClosed.sall z hgp hΨZ
    have hdec : zeroPart B (Sall n) AddClosed.sall z (AbS d hB k) = (PsiS d hB k)⁻¹ * g0 :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨(G _ _ _).mul_mem hΨiZ h0, _, hc, gm, hgm, by
        rw [AbS, e]; group⟩
    have hv0 : v ≠ 0 := hv.1
    rw [hdec, Units.val_mul, parT_mul hB AddClosed.sall hv0 hΨiZ h0,
      parT_eq_zero ((AddClosed.sall (n := n)).ray (eb k)) (fun a ha => not_par_of_ray k hv ha) hΨi, zero_add]

lemma parT_zeroPart_AsS {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : om B (eb k) v ≤ 0) (m : Wt n) :
    parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (AsS d hB k)).val m =
      parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (csdS d hB)).val m := by
  set z := zfun B v
  have hzk : zval z (eb k) = om B (eb k) v := zval_zfun B v (eb k)
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z (csdS_mem d hB)
  set g0 := zeroPart B (Sall n) AddClosed.sall z (csdS d hB)
  have hΨi := PsiS_inv_mem_ray d hB k
  rcases lt_or_eq_of_le hα with hneg | hzero
  · have hΨiM : (PsiS d hB k)⁻¹ ∈ G B (Sneg z (Sall n)) (AddClosed.sall.neg z) :=
      G_mono _ _ (ray_sub_side k z (fun x => x < 0) (fun j hj => by
        rw [hzk]; exact nsmul_neg hneg (by omega))) hΨi
    have hdec : zeroPart B (Sall n) AddClosed.sall z (AsS d hB k) = g0 :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, gp, hgp, _, (G _ _ _).mul_mem hgm hΨiM, by
        rw [AsS, e]; group⟩
    rw [hdec]
  · have hΨZ : PsiS d hB k ∈ G B (Szero z (Sall n)) (AddClosed.sall.zero z) :=
      G_mono _ _ (ray_sub_side k z (fun x => x = 0) (fun j _ => by rw [hzk, hzero, smul_zero]))
        (PsiS_mem_ray d hB k)
    have hΨiZ := (G B _ _).inv_mem hΨZ
    have hc := conj_mem_neg AddClosed.sall z hgm hΨiZ
    have hdec : zeroPart B (Sall n) AddClosed.sall z (AsS d hB k) = g0 * (PsiS d hB k)⁻¹ :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨(G _ _ _).mul_mem h0 hΨiZ, gp, hgp, _, hc, by
        rw [AsS, e]; group⟩
    have hv0 : v ≠ 0 := hv.1
    rw [hdec, Units.val_mul, parT_mul hB AddClosed.sall hv0 h0 hΨiZ,
      parT_eq_zero ((AddClosed.sall (n := n)).ray (eb k)) (fun a ha => not_par_of_ray k hv ha) hΨi, add_zero]

/-- **C2** for `A`. -/
theorem ThetaD_AbS {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : 0 ≤ om B (eb k) v) :
    coeff v (ThetaD B (Sk k) (AddClosed.sk k) (AbS d hB k)) = coeff v (ThetaD B (Sall n) AddClosed.sall (csdS d hB)) := by
  have hAS : AbS d hB k ∈ G B (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (AbS_mem d hB k)
  rw [ThetaD_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.sk k) (zero_not_mem_sk k) (sk_sub_sall k)
    (AbS_mem d hB k), coeff_ThetaD, coeff_ThetaD, if_neg hv.1, if_neg hv.1,
    SignCoh.thetaR_eq_of_parT hB k hv hAS (csdS_mem d hB) (parT_zeroPart_AbS d hB k hv hα)]

/-- **C2** for `As`. -/
theorem ThetaD_AsS {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : om B (eb k) v ≤ 0) :
    coeff v (ThetaD B (Sk k) (AddClosed.sk k) (AsS d hB k)) = coeff v (ThetaD B (Sall n) AddClosed.sall (csdS d hB)) := by
  have hAS : AsS d hB k ∈ G B (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (AsS_mem d hB k)
  rw [ThetaD_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.sk k) (zero_not_mem_sk k) (sk_sub_sall k)
    (AsS_mem d hB k), coeff_ThetaD, coeff_ThetaD, if_neg hv.1, if_neg hv.1,
    SignCoh.thetaR_eq_of_parT hB k hv hAS (csdS_mem d hB) (parT_zeroPart_AsS d hB k hv hα)]

end QuiverMutation.SignCohSym
