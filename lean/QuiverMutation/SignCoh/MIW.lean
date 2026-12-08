import QuiverMutation.SignCoh.MIU

/-!
# Mutation invariance, C6: transport of wall elements (sc/MI.md §C6)

For `z(e_k) < 0`: `W_s(z) = (A_s)_0^z` and `W_{μ_k s}(z ∘ F_k) = Y_0^{z∘F_k} = ρ⁺((A_s)_0^z)` (`F_k = Tang.Fmat k B`),
so `W_s(z) = 1 ↔ W_{μ_k s}(z ∘ F_k) = 1`. For `z(e_k) > 0` apply this to `(μ_k B, k)`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset Matrix

variable {n : ℕ} {B : Mat n}
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma zval_eb (z : Fin n → Γ) (k : Fin n) : zval z (eb k) = z k := by
  simp only [zval, eb, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma Fmat_apply_col_k (k i : Fin n) : Tang.Fmat k B i k = if i = k then -1 else 0 := by
  simp only [Tang.Fmat, Matrix.add_apply, Matrix.one_apply, Tang.rowE]
  split_ifs <;> simp_all

lemma zval_relMut_zpr_eb (hB : IsSkew B) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (z : Fin n → Γ) :
    zval ((relMut hB k B2 hB2).zpr z) (eb k) = -zval z (eb k) := by
  rw [zval_eb, zval_eb]
  show ∑ i, Tang.Fmat k B i k • z i = _
  simp only [Fmat_apply_col_k, ite_smul, neg_smul, one_smul, zero_smul]
  simp

lemma RelData.zpr_zpr (R : RelData n) (z : Fin n → Γ) : R.zpr (R.zpr z) = z := by
  funext j
  simp only [RelData.zpr, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ i, (R.E i j * R.E l i) • z l = (R.E * R.E) l j • z l := fun l => by
    rw [← Finset.sum_smul, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [h, R.hE2, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

lemma Wz_congr {B1 B2 : Mat n} (h : B1 = B2) (h1 : IsSkew B1) (h2 : IsSkew B2) (z : Fin n → Γ) :
    Wz h1 z = Wz h2 z := by
  subst h; rfl

lemma PsiK_mem_side (hB : IsSkew B) (k : Fin n) (z : Fin n → Γ) (side : Γ → Prop)
    (hside : ∀ (j : ℕ), 0 < j → side (j • zval z (eb k))) (hS : AddClosed {a | a ∈ Sall n ∧ side (zval z a)}) :
    PsiK hB k ∈ G B {a | a ∈ Sall n ∧ side (zval z a)} hS :=
  G_mono _ _ (ray_sub_side k z side hside) (PsiK_mem_ray hB k)

/-- `z(e_k) < 0`: the wall element is the middle factor of `A_s = g_s Ψ⁻¹`. -/
theorem Wz_eq_zeroPart_As (hB : IsSkew B) (k : Fin n) (z : Fin n → Γ) (hz : zval z (eb k) < 0) :
    Wz hB z = zeroPart B (Sall n) AddClosed.sall z (As hB k) := by
  have hAs : As hB k ∈ G B (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (As_mem hB k)
  obtain ⟨h0, ap, hap, am, ham, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z hAs
  have hΨ : PsiK hB k ∈ G B (Sneg z (Sall n)) (AddClosed.sall.neg z) :=
    PsiK_mem_side hB k z (fun x => x < 0) (fun j hj => nsmul_neg hz (by omega)) _
  refine zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, ap, hap, _, (G _ _ _).mul_mem ham hΨ, ?_⟩
  rw [← mul_assoc, ← e, As, inv_mul_cancel_right]

/-- `z(e_k) > 0`: the wall element is the middle factor of `A = Ψ⁻¹ g_s`. -/
theorem Wz_eq_zeroPart_Ab (hB : IsSkew B) (k : Fin n) (z : Fin n → Γ) (hz : 0 < zval z (eb k)) :
    Wz hB z = zeroPart B (Sall n) AddClosed.sall z (Ab hB k) := by
  have hAb : Ab hB k ∈ G B (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (Ab_mem hB k)
  obtain ⟨h0, ap, hap, am, ham, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z hAb
  have hΨ : PsiK hB k ∈ G B (Spos z (Sall n)) (AddClosed.sall.pos z) :=
    PsiK_mem_side hB k z (fun x => 0 < x) (fun j hj => nsmul_pos hz (by omega)) _
  refine zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, _, (G _ _ _).mul_mem hΨ hap, am, ham, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_assoc ap, ← e, Ab, mul_inv_cancel_left]

lemma logG_one (hB : IsSkew B) : logG B (1 : (OpFam n)ˣ).val = 0 := by
  have h := logG_expG hB (AddClosed.sall (n := n)) (h := 0) (by simp) (fun a _ h => absurd rfl h)
  rwa [expG_zero] at h

/-- `ρ` detects the identity. -/
lemma rho_eq_one_iff (R : RelData n) (hB : IsSkew R.B) (hB' : IsSkew R.B') {T : Set (Fin n →₀ ℕ)}
    (hT : AddClosed T) (hTC : T ⊆ R.C) {x : (OpFam n)ˣ} (hx : x ∈ G R.B T hT) :
    R.rho hB hB' hT hx = 1 ↔ x = 1 := by
  obtain ⟨h0, hs, he⟩ := log_exists hB hT hx
  constructor
  · intro h
    have h1 := R.logG_rho hB hB' hT hx
    rw [h, logG_one hB'] at h1
    have h2 : logG R.B x.val = 0 := by
      rw [← R.rel_rel (R.csupp_of_suppIn hTC' hs), ← h1, R.rel_zero]
    apply Units.ext
    rw [← he, h2, expG_zero]; rfl
  · rintro rfl
    apply Units.ext
    rw [RelData.rho_val, logG_one hB, R.rel_zero, expG_zero]; rfl
where hTC' : T ⊆ R.C := hTC

/-- **C6, `z(e_k) < 0`**: `W_s(z) = 1 ↔ W_{μ_k s}(z ∘ F_k) = 1`. -/
theorem W_transport_neg (hB : IsSkew B) (k : Fin n) (z : Fin n → Γ) (hz : zval z (eb k) < 0) :
    Wz hB z = 1 ↔ Wz (mutate_isSkew (k := k) hB) ((Rp hB k).zpr z) = 1 := by
  have hB' := mutate_isSkew (k := k) hB
  set R := Rp hB k with hRdef
  have hTC : coneP B k ⊆ R.C := fun a ha => ha.2
  have hx := As_mem_coneP hB k
  have hx0 := zeroPart_mem (AddClosed.coneP B k) zero_not_mem_coneP hB z hx
  have hx0' : zeroPart B (coneP B k) (AddClosed.coneP B k) z (As hB k) ∈ G R.B (coneP B k)
      (AddClosed.coneP B k) := G_mono _ _ (fun a ha => ha.1) hx0
  have e1 : R.rho hB hB' (AddClosed.coneP B k) hx0' = zeroPart (mutate k B) (R.pre (coneP B k))
      (R.addClosed_pre (AddClosed.coneP B k)) (R.zpr z) (R.rho hB hB' (AddClosed.coneP B k) hx) :=
    R.zeroPart_rho hB hB' (AddClosed.coneP B k) hTC zero_not_mem_coneP z hx
  have hy : Ab hB' k ∈ G (mutate k B) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) :=
    G_mono _ _ (coneM_sub_pre hB k _ rfl) (Ab_mem_coneM hB' k)
  have hpreSk : R.pre (coneP B k) ⊆ Sk k := pre_coneP_sub_sk hB k _ rfl
  have e2 : zeroPart (mutate k B) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) (R.zpr z)
      (R.rho hB hB' (AddClosed.coneP B k) hx) = Wz hB' (R.zpr z) := by
    rw [rho_As hB k, zeroPart_mono AddClosed.sall zero_not_mem_sall hB' (R.addClosed_pre (AddClosed.coneP B k))
      (R.zero_not_mem_pre _)
      (fun a ha => sk_sub_sall k (hpreSk ha)) (R.zpr z) hy, Wz_eq_zeroPart_Ab hB' k (R.zpr z)
      (by rw [hRdef, Rp, zval_relMut_zpr_eb]; exact neg_pos.2 hz)]
  rw [e2] at e1
  rw [← e1, rho_eq_one_iff R hB hB' (AddClosed.coneP B k) hTC hx0',
    Wz_eq_zeroPart_As hB k z hz, ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.coneP B k)
      zero_not_mem_coneP (fun a ha => sk_sub_sall k ha.1) z hx]

/-- **C6, `z(e_k) > 0`**: `W_s(z) = 1 ↔ W_{μ_k s}(z ∘ F'_k) = 1` (`F'_k = Tang.Fmat k (μ_k B)`). -/
theorem W_transport_pos (hB : IsSkew B) (k : Fin n) (z : Fin n → Γ) (hz : 0 < zval z (eb k)) :
    Wz hB z = 1 ↔ Wz (mutate_isSkew (k := k) hB) ((Rp (mutate_isSkew (k := k) hB) k).zpr z) = 1 := by
  have hB' := mutate_isSkew (k := k) hB
  have h := W_transport_neg hB' k ((Rp hB' k).zpr z) (by
    rw [Rp, zval_relMut_zpr_eb]; exact neg_neg_of_pos hz)
  rw [RelData.zpr_zpr, Wz_congr (mutate_mutate k B) _ hB] at h
  exact h.symm

end QuiverMutation.SignCoh
