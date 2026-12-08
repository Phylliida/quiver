import QuiverMutation.SignCoh.MIRel

/-!
# Mutation invariance, part 1: `A = Ψ⁻¹ g` and `As = g Ψ⁻¹` (MI.md C1–C3, MI-LEAN.md §4)

Fix a skew `B` and `k`. `Sk` = nonzero exponents not parallel to `e_k`; `lev a = Σ_{i≠k} a_i`;
`α(a) = ω(e_k, a)`. With `g = csd`, `Ψ = Ψ[e_k]`:
* C1 `As_mem`, `A_mem`: `A, As ∈ G B Sk`;
* C2 `ThetaD_A`, `ThetaD_As`: the diagonal data of `A` (resp. `As`) agree with those of `g` at exponents with
  `α ≥ 0` (resp. `α ≤ 0`).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n}

/-- Nonzero exponents not parallel to `e_k`. -/
def Sk (k : Fin n) : Set (Fin n →₀ ℕ) := {a | a ≠ 0 ∧ ¬ Par (eb k) a}

lemma AddClosed.sk (k : Fin n) : AddClosed (Sk k) := fun a b ha hb =>
  ⟨RelData.add_ne_zero' ha.1, fun h => ha.2 (par_of_le h le_self_add)⟩

lemma zero_not_mem_sk (k : Fin n) : (0 : Fin n →₀ ℕ) ∉ Sk k := fun h => h.1 rfl

lemma sk_sub_sall (k : Fin n) : Sk k ⊆ Sall n := fun _ ha => ha.1

/-- The level `Σ_{i ≠ k} a_i`. -/
noncomputable def lev (k : Fin n) : (Fin n →₀ ℕ) →+ ℕ := Finsupp.weight (fun i => if i = k then 0 else 1)

lemma lev_apply (k : Fin n) (a : Fin n →₀ ℕ) : lev k a = ∑ i, (if i = k then 0 else 1) * a i := by
  classical
  simp [lev, Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm]

lemma par_eb_of_lev_zero {k : Fin n} {a : Fin n →₀ ℕ} (h : lev k a = 0) : Par (eb k) a := by
  classical
  rw [par_eb_iff]
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hi)]
    rw [lev_apply] at h
    have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
    simpa [hi] using this

lemma one_le_lev {k : Fin n} {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) : 1 ≤ lev k a := by
  by_contra h
  exact ha.2 (par_eb_of_lev_zero (by omega))

/-- `z0 = (1, …, 1, 0_k, 1, …)`, so that `zval z0 = lev`. -/
def z0 (k : Fin n) : Fin n → ℤ := fun i => if i = k then 0 else 1

lemma zval_z0 (k : Fin n) (a : Fin n →₀ ℕ) : zval (z0 k) a = lev k a := by
  rw [zval, lev_apply]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [z0, nsmul_eq_mul]; split_ifs <;> simp

lemma zval_neg_z0 (k : Fin n) (a : Fin n →₀ ℕ) : zval (-z0 k) a = -(lev k a : ℤ) := by
  rw [← zval_z0]; simp [zval, Finset.sum_neg_distrib]

variable (hB : IsSkew B) (k : Fin n)

/-- `g = csd`. -/
noncomputable abbrev gS : (OpFam n)ˣ := csd hB

/-- `As = g Ψ⁻¹`. -/
noncomputable def As : (OpFam n)ˣ := csd hB * (PsiK hB k)⁻¹

/-- `A = Ψ⁻¹ g`. -/
noncomputable def Ab : (OpFam n)ˣ := (PsiK hB k)⁻¹ * csd hB

lemma lev_eq_zero_iff {a : Fin n →₀ ℕ} : lev k a = 0 ↔ Par (eb k) a := by
  refine ⟨par_eb_of_lev_zero, fun h => ?_⟩
  classical
  rw [par_eb_iff] at h
  rw [lev_apply, h]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = k
  · simp [hi]
  · simp [hi, Finsupp.single_apply, Ne.symm hi]

lemma W_z0 : Wz hB (z0 k) = PsiK hB k :=
  Wz_eq_PsiK hB (by rw [zval_z0, (lev_eq_zero_iff k).2 ((par_eb_iff k _).2 (by simp))]; rfl)
    (fun a _ ha => (lev_eq_zero_iff k).1 (by rw [zval_z0] at ha; exact_mod_cast ha))

lemma W_neg_z0 : Wz hB (-z0 k) = PsiK hB k :=
  Wz_eq_PsiK hB (by rw [zval_neg_z0, (lev_eq_zero_iff k).2 ((par_eb_iff k _).2 (by simp))]; rfl)
    (fun a _ ha => (lev_eq_zero_iff k).1 (by rw [zval_neg_z0] at ha; omega))

/-- **C1**: `As ∈ G B Sk`. -/
theorem As_mem : As hB k ∈ G B (Sk k) (AddClosed.sk k) := by
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB (z0 k)
    (csd_mem hB)
  have hgm1 : gm = 1 := units_eq_one_of_empty (B := B) (G_mono (AddClosed.sall.neg (z0 k)) _
    (fun a ha => by have := ha.2; rw [zval_z0] at this; omega) hgm)
  rw [hgm1, mul_one] at e
  have hW : zeroPart B (Sall n) AddClosed.sall (z0 k) (csd hB) = PsiK hB k := W_z0 hB k
  rw [hW] at e
  have : As hB k = gp := by rw [As, e]; group
  rw [this]
  exact G_mono (AddClosed.sall.pos (z0 k)) (AddClosed.sk k) (fun a ha => ⟨ha.1, fun hp => by
    have := ha.2; rw [zval_z0, (lev_eq_zero_iff k).2 hp] at this; exact lt_irrefl _ this⟩) hgp

/-- **C1**: `A ∈ G B Sk`. -/
theorem Ab_mem : Ab hB k ∈ G B (Sk k) (AddClosed.sk k) := by
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB (-z0 k)
    (csd_mem hB)
  have hgp1 : gp = 1 := units_eq_one_of_empty (B := B) (G_mono (AddClosed.sall.pos (-z0 k)) _
    (fun a ha => by have := ha.2; rw [zval_neg_z0] at this; omega) hgp)
  rw [hgp1, one_mul] at e
  have hW : zeroPart B (Sall n) AddClosed.sall (-z0 k) (csd hB) = PsiK hB k := W_neg_z0 hB k
  rw [hW] at e
  have : Ab hB k = gm := by rw [Ab, e]; group
  rw [this]
  exact G_mono (AddClosed.sall.neg (-z0 k)) (AddClosed.sk k) (fun a ha => ⟨ha.1, fun hp => by
    have := ha.2; rw [zval_neg_z0, (lev_eq_zero_iff k).2 hp] at this; exact lt_irrefl _ this⟩) hgm

/-! ### C2: the diagonal data of `A` and `As` -/

lemma par_symm {v a : Fin n →₀ ℕ} (h : Par v a) : Par a v := fun i j => by have := h j i; linarith

lemma par_trans {v w a : Fin n →₀ ℕ} (hv : Par v a) (hw : Par w a) (ha : a ≠ 0) : Par v w := by
  obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
    by_contra h; push_neg at h; exact ha (Finsupp.ext h)
  intro i j
  have hl' : ((a l : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hl
  have h1 := hv l j; have h2 := hv l i; have h3 := hw l j; have h4 := hw l i
  have : ((a l : ℤ) * a l) * ((w i : ℤ) * v j) = ((a l : ℤ) * a l) * ((w j : ℤ) * v i) := by
    have e1 : ((a l : ℤ) * a l) * ((w i : ℤ) * v j) = ((a l : ℤ) * w i) * ((a l : ℤ) * v j) := by ring
    have e2 : ((a l : ℤ) * a l) * ((w j : ℤ) * v i) = ((a l : ℤ) * w j) * ((a l : ℤ) * v i) := by ring
    rw [e1, e2]
    rw [show ((a l : ℤ) * w i) = a i * w l by linarith, show ((a l : ℤ) * v j) = a j * v l by linarith,
      show ((a l : ℤ) * w j) = a j * w l by linarith, show ((a l : ℤ) * v i) = a i * v l by linarith]
    ring
  exact mul_left_cancel₀ (mul_ne_zero hl' hl') this

lemma zval_par_eb {Γ : Type*} [AddCommGroup Γ] (z : Fin n → Γ) {a : Fin n →₀ ℕ} (ha : Par (eb k) a) :
    zval z a = a k • zval z (eb k) := by
  rw [par_eb_iff] at ha
  conv_lhs => rw [ha]
  simp only [zval, eb, Finsupp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
  simp [smul_ite]

lemma not_par_of_ray {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) {a : Fin n →₀ ℕ} (ha : a ∈ raySet (Sall n) (eb k)) :
    ¬ Par v a := fun h => hv.2 (par_symm (par_trans h ha.2.2 ha.2.1))

lemma PsiK_inv_mem_ray : (PsiK hB k)⁻¹ ∈ G B (raySet (Sall n) (eb k)) ((AddClosed.sall (n := n)).ray (eb k)) :=
  (G B _ _).inv_mem (PsiK_mem_ray hB k)

lemma ray_sub_side {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (z : Fin n → Γ)
    (side : Γ → Prop) (hside : ∀ (j : ℕ), 0 < j → side (j • zval z (eb k))) :
    ∀ a ∈ raySet (Sall n) (eb k), a ∈ Sall n ∧ side (zval z a) := by
  intro a ha
  refine ⟨ha.1, ?_⟩
  rw [zval_par_eb k z ha.2.2]
  refine hside _ ?_
  have hpar := ha.2.2
  rw [par_eb_iff] at hpar
  rcases Nat.eq_zero_or_pos (a k) with h0 | h0
  · exact absurd (by rw [hpar, h0]; simp) ha.2.1
  · exact h0

lemma parT_zeroPart_Ab {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : 0 ≤ om B (eb k) v) (m : Wt n) :
    parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (Ab hB k)).val m =
      parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (csd hB)).val m := by
  set z := zfun B v
  have hzk : zval z (eb k) = om B (eb k) v := zval_zfun B v (eb k)
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z (csd_mem hB)
  set g0 := zeroPart B (Sall n) AddClosed.sall z (csd hB)
  have hΨi := PsiK_inv_mem_ray hB k
  rcases lt_or_eq_of_le hα with hpos | hzero
  · have hΨiP : (PsiK hB k)⁻¹ ∈ G B (Spos z (Sall n)) (AddClosed.sall.pos z) :=
      G_mono _ _ (ray_sub_side k z (fun x => 0 < x) (fun j hj => by
        rw [hzk]; exact nsmul_pos hpos (by omega))) hΨi
    have hdec : zeroPart B (Sall n) AddClosed.sall z (Ab hB k) = g0 :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, _, (G _ _ _).mul_mem hΨiP hgp, gm, hgm, by
        rw [Ab, e]; group⟩
    rw [hdec]
  · have hΨZ : PsiK hB k ∈ G B (Szero z (Sall n)) (AddClosed.sall.zero z) :=
      G_mono _ _ (ray_sub_side k z (fun x => x = 0) (fun j _ => by rw [hzk, ← hzero, smul_zero]))
        (PsiK_mem_ray hB k)
    have hΨiZ := (G B _ _).inv_mem hΨZ
    have hc := conj_mem_pos AddClosed.sall z hgp hΨZ
    have hdec : zeroPart B (Sall n) AddClosed.sall z (Ab hB k) = (PsiK hB k)⁻¹ * g0 :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨(G _ _ _).mul_mem hΨiZ h0, _, hc, gm, hgm, by
        rw [Ab, e]; group⟩
    have hv0 : v ≠ 0 := hv.1
    rw [hdec, Units.val_mul, parT_mul hB AddClosed.sall hv0 hΨiZ h0,
      parT_eq_zero ((AddClosed.sall (n := n)).ray (eb k)) (fun a ha => not_par_of_ray k hv ha) hΨi, zero_add]

lemma parT_zeroPart_As {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : om B (eb k) v ≤ 0) (m : Wt n) :
    parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (As hB k)).val m =
      parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) (csd hB)).val m := by
  set z := zfun B v
  have hzk : zval z (eb k) = om B (eb k) v := zval_zfun B v (eb k)
  obtain ⟨h0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB z (csd_mem hB)
  set g0 := zeroPart B (Sall n) AddClosed.sall z (csd hB)
  have hΨi := PsiK_inv_mem_ray hB k
  rcases lt_or_eq_of_le hα with hneg | hzero
  · have hΨiM : (PsiK hB k)⁻¹ ∈ G B (Sneg z (Sall n)) (AddClosed.sall.neg z) :=
      G_mono _ _ (ray_sub_side k z (fun x => x < 0) (fun j hj => by
        rw [hzk]; exact nsmul_neg hneg (by omega))) hΨi
    have hdec : zeroPart B (Sall n) AddClosed.sall z (As hB k) = g0 :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨h0, gp, hgp, _, (G _ _ _).mul_mem hgm hΨiM, by
        rw [As, e]; group⟩
    rw [hdec]
  · have hΨZ : PsiK hB k ∈ G B (Szero z (Sall n)) (AddClosed.sall.zero z) :=
      G_mono _ _ (ray_sub_side k z (fun x => x = 0) (fun j _ => by rw [hzk, hzero, smul_zero]))
        (PsiK_mem_ray hB k)
    have hΨiZ := (G B _ _).inv_mem hΨZ
    have hc := conj_mem_neg AddClosed.sall z hgm hΨiZ
    have hdec : zeroPart B (Sall n) AddClosed.sall z (As hB k) = g0 * (PsiK hB k)⁻¹ :=
      zeroPart_eq AddClosed.sall zero_not_mem_sall z ⟨(G _ _ _).mul_mem h0 hΨiZ, gp, hgp, _, hc, by
        rw [As, e]; group⟩
    have hv0 : v ≠ 0 := hv.1
    rw [hdec, Units.val_mul, parT_mul hB AddClosed.sall hv0 h0 hΨiZ,
      parT_eq_zero ((AddClosed.sall (n := n)).ray (eb k)) (fun a ha => not_par_of_ray k hv ha) hΨi, add_zero]

include hB in
/-- From equal parallel parts of the middle factors to equal diagonal coefficients. -/
lemma thetaR_eq_of_parT {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) {x y : (OpFam n)ˣ} (hx : x ∈ G B (Sall n) AddClosed.sall)
    (hy : y ∈ G B (Sall n) AddClosed.sall)
    (h : ∀ m, parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) x).val m =
      parT v (zeroPart B (Sall n) AddClosed.sall (zfun B v) y).val m) :
    thetaR B (Sall n) AddClosed.sall v x = thetaR B (Sall n) AddClosed.sall v y := by
  have hv0 : v ≠ 0 := hv.1
  rw [thetaR, thetaR, psiR_eq_of AddClosed.sall zero_not_mem_sall hB hv0 hy
    (psiR_spec AddClosed.sall zero_not_mem_sall hB hv0 hx).1
    (fun m => by rw [(psiR_spec AddClosed.sall zero_not_mem_sall hB hv0 hx).2, h])]

/-- **C2** for `A`. -/
theorem ThetaD_Ab {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : 0 ≤ om B (eb k) v) :
    coeff v (ThetaD B (Sk k) (AddClosed.sk k) (Ab hB k)) = coeff v (ThetaD B (Sall n) AddClosed.sall (csd hB)) := by
  have hAS : Ab hB k ∈ G B (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (Ab_mem hB k)
  rw [ThetaD_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.sk k) (zero_not_mem_sk k) (sk_sub_sall k)
    (Ab_mem hB k), coeff_ThetaD, coeff_ThetaD, if_neg hv.1, if_neg hv.1,
    thetaR_eq_of_parT hB k hv hAS (csd_mem hB) (parT_zeroPart_Ab hB k hv hα)]

/-- **C2** for `As`. -/
theorem ThetaD_As {v : Fin n →₀ ℕ} (hv : v ∈ Sk k) (hα : om B (eb k) v ≤ 0) :
    coeff v (ThetaD B (Sk k) (AddClosed.sk k) (As hB k)) = coeff v (ThetaD B (Sall n) AddClosed.sall (csd hB)) := by
  have hAS : As hB k ∈ G B (Sall n) AddClosed.sall := G_mono _ _ (sk_sub_sall k) (As_mem hB k)
  rw [ThetaD_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.sk k) (zero_not_mem_sk k) (sk_sub_sall k)
    (As_mem hB k), coeff_ThetaD, coeff_ThetaD, if_neg hv.1, if_neg hv.1,
    thetaR_eq_of_parT hB k hv hAS (csd_mem hB) (parT_zeroPart_As hB k hv hα)]

end QuiverMutation.SignCoh
