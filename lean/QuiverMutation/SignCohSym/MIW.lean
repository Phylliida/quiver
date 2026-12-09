import QuiverMutation.SignCohSym.MIU

/-!
# C6 (wall transport) for skew-symmetrizable seeds (copy of `SignCoh/MIW.lean`, plus the logarithmic form)

**Theorem MI (iii)** (P3 §2): with `F = Tang.Fmat k B` the coordinate change `s → s' = μ_k^+ s`:
* `z(e_k) < 0`: `log W_{s'}(z ∘ F) = ρ⁺(log W_s(z))` (`logW_transport_negS`): the same Lie algebra element;
* `z(e_k) > 0`: `log W_s(z) = ρ'(log W_{s'}(z ∘ F'))` with `F' = Tang.Fmat k (μ_k B)` (`logW_transport_posS`); here
  `ρ'` is the coordinate change `s' → μ_k^+ s' = S(s)`, i.e. `W_{s'}(z ∘ S⁻¹) = Ŝ(W_s(z))`.
* the corresponding nontriviality transport `W_transport_negS`, `W_transport_posS` used by the facet induction.
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries

variable {n : ℕ} {B : Mat n} {d : Fin n → ℤ}
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma zval_relMutS_zpr_eb (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (z : Fin n → Γ) :
    zval ((relMutS hB hd k B2 hB2).zpr z) (eb k) = -zval z (eb k) := by
  rw [zval_eb, zval_eb]
  show ∑ i, Tang.Fmat k B i k • z i = _
  simp only [Fmat_apply_col_k, ite_smul, neg_smul, one_smul, zero_smul]
  simp


lemma WzS_congr {B1 B2 : Mat n} (h : B1 = B2) (h1 : IsSkew B1) (h2 : IsSkew B2) (z : Fin n → Γ) :
    WzS d h1 z = WzS d h2 z := by
  subst h; rfl

lemma PsiS_mem_side (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (z : Fin n → Γ) (side : Γ → Prop)
    (hside : ∀ (j : ℕ), 0 < j → side (j • zval z (eb k))) (hS : AddClosed {a | a ∈ Sall n ∧ side (zval z a)}) :
    PsiS d hB k ∈ G (Om d B) {a | a ∈ Sall n ∧ side (zval z a)} hS :=
  G_mono _ _ (ray_sub_side k z side hside) (PsiS_mem_ray d hB k)

/-- `z(e_k) < 0`: the wall element is the middle factor of `A_s = g_s Ψ⁻¹`. -/
theorem WzS_eq_zeroPart_AsS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (z : Fin n → Γ) (hz : zval z (eb k) < 0) :
    WzS d hB z = zeroPart (Om d B) (Sall n) AddClosed.sall z (AsS d hB k) := by
  have hAs : AsS d hB k ∈ G (Om d B) (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (AsS_mem d hB k)
  obtain ⟨h0, ap, hap, am, ham, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z hAs
  have hΨ : PsiS d hB k ∈ G (Om d B) (Sneg z (Sall n)) (AddClosed.sall.neg z) :=
    PsiS_mem_side hB hd k z (fun x => x < 0) (fun j hj => nsmul_neg hz (by omega)) _
  refine zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, ap, hap, _, (G _ _ _).mul_mem ham hΨ, ?_⟩
  rw [← mul_assoc, ← e, AsS, inv_mul_cancel_right]

/-- `z(e_k) > 0`: the wall element is the middle factor of `A = Ψ⁻¹ g_s`. -/
theorem WzS_eq_zeroPart_AbS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (z : Fin n → Γ) (hz : 0 < zval z (eb k)) :
    WzS d hB z = zeroPart (Om d B) (Sall n) AddClosed.sall z (AbS d hB k) := by
  have hAb : AbS d hB k ∈ G (Om d B) (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (AbS_mem d hB k)
  obtain ⟨h0, ap, hap, am, ham, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z hAb
  have hΨ : PsiS d hB k ∈ G (Om d B) (Spos z (Sall n)) (AddClosed.sall.pos z) :=
    PsiS_mem_side hB hd k z (fun x => 0 < x) (fun j hj => nsmul_pos hz (by omega)) _
  refine zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, _, (G _ _ _).mul_mem hΨ hap, am, ham, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_assoc ap, ← e, AbS, mul_inv_cancel_left]


/-- **C6, `z(e_k) < 0`**: `W_s(z) = 1 ↔ W_{μ_k s}(z ∘ F_k) = 1`. -/
theorem W_transport_negS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (z : Fin n → Γ) (hz : zval z (eb k) < 0) :
    WzS d hB z = 1 ↔ WzS d (skew_mut hB hd k) ((RpS hB hd k).zpr z) = 1 := by
  have hB' := skew_mut hB hd k
  set R := RpS hB hd k with hRdef
  have hTC : coneP B k ⊆ R.C := fun a ha => ha.2
  have hx := AsS_mem_coneP hB hd k
  have hx0 := zeroPart_mem (AddClosed.coneP B k) zero_not_mem_coneP hB z hx
  have hx0' : zeroPart (Om d B) (coneP B k) (AddClosed.coneP B k) z (AsS d hB k) ∈ G R.B (coneP B k)
      (AddClosed.coneP B k) := G_mono _ _ (fun a ha => ha.1) hx0
  have e1 : R.rho hB hB' (AddClosed.coneP B k) hx0' = zeroPart (Om d (mutate k B)) (R.pre (coneP B k))
      (R.addClosed_pre (AddClosed.coneP B k)) (R.zpr z) (R.rho hB hB' (AddClosed.coneP B k) hx) :=
    R.zeroPart_rho hB hB' (AddClosed.coneP B k) hTC zero_not_mem_coneP z hx
  have hy : AbS d hB' k ∈ G (Om d (mutate k B)) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) :=
    G_mono _ _ (coneM_sub_preS hB hd k _ rfl) (AbS_mem_coneM hB' hd k)
  have hpreSk : R.pre (coneP B k) ⊆ Sk k := pre_coneP_sub_skS hB hd k _ rfl
  have e2 : zeroPart (Om d (mutate k B)) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) (R.zpr z)
      (R.rho hB hB' (AddClosed.coneP B k) hx) = WzS d hB' (R.zpr z) := by
    rw [rho_AsS hB hd k, zeroPart_mono AddClosed.sall zero_not_mem_sall hB' (R.addClosed_pre (AddClosed.coneP B k))
      (R.zero_not_mem_pre _)
      (fun a ha => sk_sub_sall k (hpreSk ha)) (R.zpr z) hy, WzS_eq_zeroPart_AbS hB' hd k (R.zpr z)
      (by rw [hRdef, RpS, zval_relMutS_zpr_eb]; exact neg_pos.2 hz)]
  rw [e2] at e1
  rw [← e1, rho_eq_one_iff R hB hB' (AddClosed.coneP B k) hTC hx0',
    WzS_eq_zeroPart_AsS hB hd k z hz, ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.coneP B k)
      zero_not_mem_coneP (fun a ha => sk_sub_sall k ha.1) z hx]

/-- **C6, `z(e_k) > 0`**: `W_s(z) = 1 ↔ W_{μ_k s}(z ∘ F'_k) = 1` (`F'_k = Tang.Fmat k (μ_k B)`). -/
theorem W_transport_posS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (z : Fin n → Γ) (hz : 0 < zval z (eb k)) :
    WzS d hB z = 1 ↔ WzS d (skew_mut hB hd k) ((RpS (skew_mut hB hd k) hd k).zpr z) = 1 := by
  have hB' := skew_mut hB hd k
  have h := W_transport_negS hB' hd k ((RpS hB' hd k).zpr z) (by
    rw [RpS, zval_relMutS_zpr_eb]; exact neg_neg_of_pos hz)
  rw [RelData.zpr_zpr, WzS_congr (congrArg (Om d) (mutate_mutate k B)) _ hB] at h
  exact h.symm


/-- **Theorem MI (iii), `z(e_k) < 0`** (P3 §2): `log W_s(z)` is supported in the common cone
`N⁺_s ∩ N⁺_{μ_k^+ s}` and, written in the coordinates of `s' = μ_k^+ s`, it is `log W_{s'}(z)`
(`z ∘ F` is the functional `z` in `s'`-coordinates). -/
theorem logW_transport_negS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (z : Fin n → Γ)
    (hz : zval z (eb k) < 0) :
    SuppIn (coneP B k) (logG (Om d B) (WzS d hB z).val) ∧
      logG (Om d (mutate k B)) (WzS d (skew_mut hB hd k) ((RpS hB hd k).zpr z)).val =
        (RpS hB hd k).rel (logG (Om d B) (WzS d hB z).val) := by
  have hB' := skew_mut hB hd k
  set R := RpS hB hd k with hRdef
  have hTC : coneP B k ⊆ R.C := fun a ha => ha.2
  have hx := AsS_mem_coneP hB hd k
  have hx0 := zeroPart_mem (AddClosed.coneP B k) zero_not_mem_coneP hB z hx
  have hx0' : zeroPart (Om d B) (coneP B k) (AddClosed.coneP B k) z (AsS d hB k) ∈ G R.B (coneP B k)
      (AddClosed.coneP B k) := G_mono _ _ (fun a ha => ha.1) hx0
  have e1 : R.rho hB hB' (AddClosed.coneP B k) hx0' = zeroPart (Om d (mutate k B)) (R.pre (coneP B k))
      (R.addClosed_pre (AddClosed.coneP B k)) (R.zpr z) (R.rho hB hB' (AddClosed.coneP B k) hx) :=
    R.zeroPart_rho hB hB' (AddClosed.coneP B k) hTC zero_not_mem_coneP z hx
  have hy : AbS d hB' k ∈ G (Om d (mutate k B)) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) :=
    G_mono _ _ (coneM_sub_preS hB hd k _ rfl) (AbS_mem_coneM hB' hd k)
  have hpreSk : R.pre (coneP B k) ⊆ Sk k := pre_coneP_sub_skS hB hd k _ rfl
  have e2 : zeroPart (Om d (mutate k B)) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) (R.zpr z)
      (R.rho hB hB' (AddClosed.coneP B k) hx) = WzS d hB' (R.zpr z) := by
    rw [rho_AsS hB hd k, zeroPart_mono AddClosed.sall zero_not_mem_sall hB' (R.addClosed_pre (AddClosed.coneP B k))
      (R.zero_not_mem_pre _)
      (fun a ha => sk_sub_sall k (hpreSk ha)) (R.zpr z) hy, WzS_eq_zeroPart_AbS hB' hd k (R.zpr z)
      (by rw [hRdef, RpS, zval_relMutS_zpr_eb]; exact neg_pos.2 hz)]
  rw [e2] at e1
  have hW : WzS d hB z = zeroPart (Om d B) (coneP B k) (AddClosed.coneP B k) z (AsS d hB k) := by
    rw [WzS_eq_zeroPart_AsS hB hd k z hz, ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.coneP B k)
      zero_not_mem_coneP (fun a ha => sk_sub_sall k ha.1) z hx]
  refine ⟨?_, ?_⟩
  · rw [hW]; exact (log_exists hB (AddClosed.coneP B k) hx0').2.1
  · have := R.logG_rho hB hB' (AddClosed.coneP B k) hx0'
    rw [← e1, hW]; exact this

/-- **Theorem MI (iii), `z(e_k) > 0`** (P3 §2): with `F' = Tang.Fmat k (μ_k B)` and `ρ'` the coordinate change
`s' → μ_k^+ s' = S(s)` (`S a = a + α(a) e_k`), `log W_s(z) = ρ'(log W_{s'}(z ∘ F'))`, i.e.
`W_{s'}(z ∘ S⁻¹) = Ŝ(W_s(z))`. -/
theorem logW_transport_posS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (z : Fin n → Γ)
    (hz : 0 < zval z (eb k)) :
    logG (Om d B) (WzS d hB z).val =
      (RpS (skew_mut hB hd k) hd k).rel
        (logG (Om d (mutate k B)) (WzS d (skew_mut hB hd k) ((RpS (skew_mut hB hd k) hd k).zpr z)).val) := by
  have hB' := skew_mut hB hd k
  have h := (logW_transport_negS hB' hd k ((RpS hB' hd k).zpr z) (by
    rw [RpS, zval_relMutS_zpr_eb]; exact neg_neg_of_pos hz)).2
  rw [RelData.zpr_zpr, WzS_congr (congrArg (Om d) (mutate_mutate k B)) _ hB] at h
  have hmm : Om d (mutate k (mutate k B)) = Om d B := congrArg (Om d) (mutate_mutate k B)
  rw [← h, hmm]

end QuiverMutation.SignCohSym
