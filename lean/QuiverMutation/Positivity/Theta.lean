import QuiverMutation.Positivity.Ext

/-!
# Positivity of the theta series

`thetaF hB0 μ`: the `f`-linear part of `X = liftU(csd B0)⁻¹ · csd(extB B0 μ)` (coefficient of `y^{(a,1)}` in the
leading `f`-degree-1 Hamiltonian of `X`). **`thetaF_nonneg`**: all its coefficients are `≥ 0`.

Proof: for `a`, take `Q ∈ C⁺` generic and `ẑ = (Q, -Q(a))`; the zero part of `X` at `ẑ` is the wall of the extended
CSD at `ẑ` (the lifted `csd B0` is on the positive side), the `f`-linear coefficient at `(a,1)` only sees this
zero part, and it equals the multiplicity `c₁ ∈ ℕ` of the wall (`csd_wall_pos` for `extB B0 μ`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-! ### `κ` of a non-homogeneous exponential -/

lemma hpart_expG_one_gen (B : Mat n) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {h : PS n}
    (hh : DegGe f d h) (m : Wt n) : hpart f d (expG B h m 1) = euler m (hpart f d h) := by
  classical
  ext c
  rw [coeff_hpart, coeff_euler, coeff_hpart]
  split_ifs with hfc
  · have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hfc; omega
    rw [expG, opExp_apply, coeff_dsum, Finset.sum_eq_single 1]
    · simp [ham_apply, wbr_one_right]
    · intro k _ hk1
      rcases Nat.lt_or_ge k 2 with hk | hk
      · have : k = 0 := by omega
        subst this; simp [coeff_one, hc0]
      · rw [coeff_smul]
        have := ham_pow_degGe_f B hh m k c
        by_cases hz : coeff c ((ham B h m ^ k) 1) = 0
        · rw [hz, mul_zero]
        · have := this hz
          exfalso; nlinarith
    · intro h1; exfalso; apply h1; rw [Finset.mem_range]
      have : 1 ≤ tdeg c := one_le_tdeg hc0
      omega
  · rw [mul_zero]

lemma kap_expG_gen (B : Mat n) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {h : PS n} (h0 : coeff 0 h = 0)
    (hh : DegGe f d h) : kap f d (expG B h) = hpart f d h := by
  rw [kap]
  simp_rw [hpart_expG_one_gen B hd hh]
  refine hamOf_euler _ ?_
  rw [coeff_hpart]; split_ifs <;> simp [h0]

lemma kap_eq_hpart_logG {B : Mat n} (hB : IsSkew B) {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T)
    {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) (hTf : ∀ a ∈ T, d ≤ f a) {W : (OpFam n)ˣ}
    (hW : W ∈ G B T hT) : kap f d W.val = hpart f d (logG B W.val) := by
  obtain ⟨h0, hs, he⟩ := log_exists hB hT hW
  conv_lhs => rw [← he]
  exact kap_expG_gen B hd h0 fun a ha => hTf a (hs a (fun h => by rw [h] at ha; exact ha h0) ha)

/-! ### A generic positive functional -/

lemma liouville_pos : 0 < liouvilleNumber 2 := by
  have h := LiouvilleNumber.partialSum_add_remainder (m := 2) one_lt_two 0
  rw [← h]
  have h1 := LiouvilleNumber.remainder_pos (m := 2) one_lt_two 0
  have h2 : 0 ≤ LiouvilleNumber.partialSum 2 0 := by
    simp only [LiouvilleNumber.partialSum]; positivity
  linarith

/-- `Q_i = 1 + T^{i+1}`: positive on `ℕⁿ∖0` and injective on `ℤⁿ`. -/
noncomputable def qpos (n : ℕ) : Fin n → ℝ := fun i => 1 + liouvilleNumber 2 ^ ((i : ℕ) + 1)

lemma qpos_pos (i : Fin n) : 0 < qpos n i := by
  have := liouville_pos; unfold qpos; positivity

lemma zval_qpos_pos {a : Fin n →₀ ℕ} (ha : a ≠ 0) : 0 < zval (qpos n) a := by
  obtain ⟨i, hi⟩ := exists_ne_of_ne_zero ha
  simp only [zval, nsmul_eq_mul]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (by positivity) (qpos_pos j).le)
    ⟨i, Finset.mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (qpos_pos i)⟩

lemma qpos_generic {c : Fin n → ℤ} (hc : zvalZ (qpos n) c = 0) : c = 0 := by
  set u : Fin (n + 1) → ℤ := Fin.cons (∑ i, c i) c
  have hu : ∑ i, (u i : ℝ) * liouvilleNumber 2 ^ (i : ℕ) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [u, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [← hc]; simp only [zvalZ, qpos]; push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 := int_rel_trivial u hu
  funext i
  have := congrFun h0 i.succ
  simpa [u] using this

/-! ### The theta series -/

variable {B0 : Mat n} (hB0 : IsSkew B0) (μ : Fin n → ℤ)

/-- `X = liftU(csd B0)⁻¹ · csd(extB B0 μ)`. -/
noncomputable def thetaX : (OpFam (n + 1))ˣ := (liftU hB0 μ (csd_mem hB0))⁻¹ * csd (isSkew_extB hB0 μ)

lemma thetaX_mem : thetaX hB0 μ ∈ G (extB B0 μ) (Spos (zf (n := n)) (Sall (n + 1))) (AddClosed.sall.pos _) := by
  have hB := isSkew_extB hB0 μ
  obtain ⟨hx, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart AddClosed.sall zero_not_mem_sall hB zf (csd_mem hB)
  have hgm1 : gm = 1 := units_eq_one_of_empty (G_mono _ _ (fun x hx => absurd hx.2
    (not_lt.2 (zf_nonneg x))) hgm)
  rw [hgm1, mul_one, face_ext hB0 μ] at e
  have hx' : liftU hB0 μ (csd_mem hB0) ∈ G (extB B0 μ) (Szero zf (Sall (n + 1))) (AddClosed.sall.zero _) := by
    rw [← face_ext hB0 μ]; exact hx
  have := conj_mem_pos AddClosed.sall zf hgp hx'
  rw [thetaX, e]
  simpa [mul_assoc] using this

/-- The `f`-shift `a ↦ (a, 1)`. -/
noncomputable def fsh (a : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ := pushE liftV a + eb (Fin.last n)

/-- **The theta series** of `μ`: `f`-linear part of `thetaX`. -/
noncomputable def thetaF : PS n := fun a => coeff (fsh a) (kap fdeg 1 (thetaX hB0 μ).val)

lemma coeff_thetaF (a : Fin n →₀ ℕ) : coeff a (thetaF hB0 μ) = coeff (fsh a) (kap fdeg 1 (thetaX hB0 μ).val) :=
  rfl

lemma fsh_cast (a : Fin n →₀ ℕ) (i : Fin n) : fsh a i.castSucc = a i := by
  simp [fsh, pushE_liftV_cast, eb, Finsupp.single_apply, Fin.castSucc_ne_last]

lemma fsh_last (a : Fin n →₀ ℕ) : fsh a (Fin.last n) = 1 := by
  simp [fsh, pushE_liftV_last, eb]

lemma prim_fsh (a : Fin n →₀ ℕ) : IsPrim (fsh a) := by
  refine ⟨fun h => by have := congrArg (fun x => x (Fin.last n)) h; simp [fsh_last] at this,
    fun u _ hpar => ⟨u (Fin.last n), Finsupp.ext fun i => ?_⟩⟩
  have h := hpar i (Fin.last n)
  rw [fsh_last] at h
  simp only [Finsupp.smul_apply, smul_eq_mul]
  push_cast at h
  exact_mod_cast (by linarith : (u i : ℤ) = u (Fin.last n) * fsh a i)

/-- **Positivity of the theta series**: all coefficients of `thetaF hB0 μ` are `≥ 0`. -/
theorem thetaF_nonneg (a : Fin n →₀ ℕ) : 0 ≤ coeff a (thetaF hB0 μ) := by
  classical
  have hB := isSkew_extB hB0 μ
  set v := fsh a with hvdef
  set Q := qpos n
  set zh : Fin (n + 1) → ℝ := Fin.lastCases (-(zval Q a)) Q with hzhdef
  have hzh : ∀ x : Fin (n + 1) →₀ ℕ,
      zval zh x = (∑ i : Fin n, (x i.castSucc : ℝ) * Q i) - (x (Fin.last n) : ℝ) * zval Q a := by
    intro x
    simp only [zval, nsmul_eq_mul, Fin.sum_univ_castSucc, zh, Fin.lastCases_castSucc, Fin.lastCases_last]
    ring
  have hQ : ∀ b : Fin n →₀ ℕ, zval Q b = ∑ i, (b i : ℝ) * Q i := fun b => by simp [zval, nsmul_eq_mul]
  have hQa := hQ a
  have hzv : zval zh v = 0 := by
    rw [hzh, hvdef, fsh_last]; simp only [fsh_cast]; rw [hQa]; ring
  have hv := prim_fsh a
  have hgen : GenZ zh v := by
    intro c hc
    have h1 : zvalZ Q (fun i => c i.castSucc - c (Fin.last n) * a i) = 0 := by
      rw [← hc]; simp only [zvalZ, zh, Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [hQa]; push_cast
      have e : ∀ x, ((c x.castSucc : ℝ) - (c (Fin.last n) : ℝ) * (a x : ℝ)) * Q x =
          (c x.castSucc : ℝ) * Q x - (c (Fin.last n) : ℝ) * ((a x : ℝ) * Q x) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have h2 := qpos_generic h1
    refine ⟨1, c (Fin.last n), one_ne_zero, funext fun i => ?_⟩
    simp only [one_smul, Pi.smul_apply, smul_eq_mul, toL]
    induction i using Fin.lastCases with
    | last => rw [fsh_last]; simp
    | cast i =>
      rw [fsh_cast]
      have := congrFun h2 i
      simp only [Pi.zero_apply] at this
      linarith
  -- decomposition of `X` at `zh`
  have hX := thetaX_mem hB0 μ
  set S' := Spos (zf (n := n)) (Sall (n + 1))
  have hS' : AddClosed S' := AddClosed.sall.pos _
  have hS'0 : (0 : Fin (n + 1) →₀ ℕ) ∉ S' := fun h => h.1 rfl
  have hS'f : ∀ x ∈ S', 1 ≤ fdeg x := by
    intro x hx
    have := hx.2; rw [zval_zf] at this
    show 1 ≤ x (Fin.last n)
    exact_mod_cast this
  obtain ⟨Xp, hXp, X0, hX0, Xm, hXm, eX⟩ := decomp_exists hS' hS'0 zh hB hX
  have mp : Xp ∈ G (extB B0 μ) S' hS' := G_mono _ _ (fun _ h => h.1) hXp
  have m0 : X0 ∈ G (extB B0 μ) S' hS' := G_mono _ _ (fun _ h => h.1) hX0
  have mm : Xm ∈ G (extB B0 μ) S' hS' := G_mono _ _ (fun _ h => h.1) hXm
  have hkap : kap fdeg 1 (thetaX hB0 μ).val = kap fdeg 1 Xp.val + kap fdeg 1 X0.val + kap fdeg 1 Xm.val := by
    rw [eX, Units.val_mul, IsGElt.kap_mul (show IsGElt _ _ _ from (G _ _ hS').mul_mem mp m0) mm hS'f le_rfl,
      Units.val_mul, IsGElt.kap_mul mp m0 hS'f le_rfl]
  have hcp : coeff v (kap fdeg 1 Xp.val) = 0 := by
    by_contra h
    have := ((show IsGElt _ _ _ from hXp).coeff_kap_ne_zero le_rfl h).2.2
    rw [hzv] at this; exact lt_irrefl 0 this
  have hcm : coeff v (kap fdeg 1 Xm.val) = 0 := by
    by_contra h
    have := ((show IsGElt _ _ _ from hXm).coeff_kap_ne_zero le_rfl h).2.2
    rw [hzv] at this; exact lt_irrefl 0 this
  rw [coeff_thetaF, hkap, map_add, map_add, hcp, hcm, zero_add, add_zero]
  -- the zero part is the wall of the extended CSD
  have hL := liftU_mem_im hB0 μ (csd_mem hB0)
  have hLp : liftU hB0 μ (csd_mem hB0) ∈ G (extB B0 μ) (Spos zh (Sall (n + 1))) (AddClosed.sall.pos _) := by
    refine G_mono _ _ ?_ hL
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨(im_sub_face ⟨b, hb, rfl⟩).1, ?_⟩
    rw [hzh, pushE_liftV_last]
    simp only [pushE_liftV_cast, Nat.cast_zero, zero_mul, sub_zero]
    rw [← hQ b]; exact zval_qpos_pos hb
  have hW : Wz hB zh = X0 := by
    refine zeroPart_eq AddClosed.sall zero_not_mem_sall zh
      ⟨G_mono _ _ (fun x (hx : x ∈ Szero zh S') => (⟨hx.1.1, hx.2⟩ : x ∈ Szero zh (Sall (n + 1)))) hX0,
      liftU hB0 μ (csd_mem hB0) * Xp, (G _ _ _).mul_mem hLp
        (G_mono _ _ (fun x (hx : x ∈ Spos zh S') => (⟨hx.1.1, hx.2⟩ : x ∈ Spos zh (Sall (n + 1)))) hXp), Xm,
      G_mono _ _ (fun x (hx : x ∈ Sneg zh S') => (⟨hx.1.1, hx.2⟩ : x ∈ Sneg zh (Sall (n + 1)))) hXm, ?_⟩
    have : csd hB = liftU hB0 μ (csd_mem hB0) * thetaX hB0 μ := by rw [thetaX]; group
    rw [this, eX]; group
  have hP := csd_wall_pos hB hv hgen hzv (tdeg v)
  rw [hW] at hP
  obtain ⟨c, N, hc⟩ := eqUpTo_of_posMod hB (G_mono _ _ (fun _ h => h.1.1) hX0) hP
  rw [kap_eq_hpart_logG hB (hS'.zero zh) le_rfl (fun x hx => hS'f x hx.1) hX0, coeff_hpart,
    if_pos (show fdeg v = 1 from fsh_last a), hc v le_rfl, posRay, map_sum]
  refine Finset.sum_nonneg fun t ht => ?_
  rw [coeff_smul]
  have ht1 := (Finset.mem_Icc.1 ht).1
  by_cases h1 : t = 1
  · subst h1
    have : coeff v (liH (1 • v)) = 1 := by
      rw [one_smul]
      have := coeff_liH_smul hv.1 (t := 1) one_ne_zero
      rw [one_smul] at this; rw [this]; simp [liC]
    rw [this]; positivity
  · rw [coeff_liH_of_not (fun j hj h => ?_), mul_zero]
    have := congrArg (fun x => x (Fin.last n)) h
    simp only [Finsupp.smul_apply, smul_eq_mul, hvdef, fsh_last, mul_one] at this
    have : j * t = 1 := this.symm
    exact h1 (Nat.eq_one_of_mul_eq_one_left this)

end QuiverMutation.Positivity
