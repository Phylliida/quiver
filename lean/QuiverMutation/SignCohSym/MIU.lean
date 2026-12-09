import QuiverMutation.SignCohSym.MIFin2

/-!
# C5 (mutation invariance) for skew-symmetrizable seeds (copy of `SignCoh/MIU.lean`)

`B` is the exchange matrix with symmetrizer `d`; the group matrix is `Om d B`, and `Om d (μ_k B)` for the mutated seed
(`Om_mutate_Fmat`: the basis change `F = Tang.Fmat k B`, `e'_i = e_i + [b_ki]_+ e_k`, `e'_k = -e_k`).
* `relMutS`: the relabeling `s → μ_k s` on the common cone `{a_k ≤ Σ_{i≠k} [b_ki]_+ a_i}`;
* `class_equivS`: P3-PROOF identity (4) on one class `t + ℕ e_k`;
* `mi_uniqueS`, `rho_AsS`: **Theorem MI (ii)**: `log(g_s Ψ⁻¹) = log(Ψ'⁻¹ g_{s'})` in the common cone.
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries Finset Matrix

variable {n : ℕ} {B : Mat n} {d : Fin n → ℤ}

lemma skew_mut (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : IsSkew (Om d (mutate k B)) :=
  ((isSymz_of_skew hd hB).mutate k).skew

/-- The change of coordinates `s → μ_k s` (`B2 = μ_k B`). -/
noncomputable def relMutS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) : RelData n where
  E := Tang.Fmat k B
  B := Om d B
  B' := Om d B2
  C := cMut B k
  hE2 := Tang.Fmat_mul_self k B
  hB' := by rw [hB2]; exact Om_mutate_Fmat (isSymz_of_skew hd hB) k
  hC0 := by simp [cMut, pp]
  hCadd := fun a b ha hb => by
    simp only [cMut, Set.mem_setOf_eq, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, pp_add] at *
    linarith
  hCnn := fun a ha i => by
    rw [Fmat_mulVec]
    split_ifs with hi
    · rw [← pp_eq_sum]; simp only [toL]; have : (a k : ℤ) ≤ pp B k a := ha; linarith
    · simp [toL]
  hCmap := fun a ha => by
    have ha' : (a k : ℤ) ≤ pp B k a := ha
    set a' := (Finsupp.equivFunOnFinite.symm (fun i => ((Tang.Fmat k B *ᵥ toL a) i).toNat) :
      Fin n →₀ ℕ) with ha'def
    have e : ∀ i, i ≠ k → a' i = a i := fun i hi => by
      simp [ha'def, Fmat_mulVec, hi, toL]
    have hpp : pp B k a' = pp B k a := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · simp
      · rw [e i h]
    have ek : (a' k : ℤ) = pp B k a - a k := by
      have h1 : (Tang.Fmat k B *ᵥ toL a) k = pp B k a - a k := by
        rw [Fmat_mulVec, if_pos rfl, ← pp_eq_sum]; simp only [toL]; ring
      have h2 : a' k = ((Tang.Fmat k B *ᵥ toL a) k).toNat := by simp [ha'def]
      rw [h2, h1, Int.toNat_of_nonneg (by omega)]
    show (a' k : ℤ) ≤ pp B k a'
    rw [hpp, ek]; omega

variable (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B)

lemma relMutS_C : (relMutS hB hd k B2 hB2).C = cMut B k := rfl

lemma relMutS_tau_ne {a : Fin n →₀ ℕ} (ha : a ∈ cMut B k) {i : Fin n} (hi : i ≠ k) :
    (relMutS hB hd k B2 hB2).tau a i = a i := by
  have := congrFun ((relMutS hB hd k B2 hB2).toL_tau ha) i
  simp only [toL] at this
  have h2 : ((relMutS hB hd k B2 hB2).E *ᵥ toL a) i = a i := by
    show (Tang.Fmat k B *ᵥ toL a) i = _
    rw [Fmat_mulVec, if_neg hi]; rfl
  omega

lemma relMutS_tau_k {a : Fin n →₀ ℕ} (ha : a ∈ cMut B k) :
    ((relMutS hB hd k B2 hB2).tau a k : ℤ) = pp B k a - a k := by
  have := congrFun ((relMutS hB hd k B2 hB2).toL_tau ha) k
  simp only [toL] at this
  rw [this]
  show (Tang.Fmat k B *ᵥ toL a) k = _
  rw [Fmat_mulVec, if_pos rfl, ← pp_eq_sum]; simp only [toL]; ring


/-- `τ(t + j e_k) = t + (p⁺(t) - j) e_k`. -/
lemma relMutS_tau_class {t : Fin n →₀ ℕ} (ht : t k = 0) {j : ℕ} (hj : (j : ℤ) ≤ pp B k t) :
    (relMutS hB hd k B2 hB2).tau (t + Finsupp.single k j) =
      t + Finsupp.single k ((pp B k t).toNat - j) := by
  have hm := (mem_cMut_iff k ht j).2 hj
  ext i
  by_cases hi : i = k
  · subst hi
    have := relMutS_tau_k hB hd i B2 hB2 hm
    rw [pp_add_single] at this
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ht, zero_add] at this ⊢
    omega
  · rw [relMutS_tau_ne hB hd k B2 hB2 hm hi]
    simp [Ne.symm hi]


lemma om_add_singleS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (t : Fin n →₀ ℕ) (j : ℕ) :
    om B (eb k) (t + Finsupp.single k j) = om B (eb k) t := by
  rw [om_eb_eq' (diag_of hB hd k) k rfl, om_eb_eq' (diag_of hB hd k) k rfl, pp_add_single, pm_add_single]


lemma cl_PsiS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (F : PS n) {t : Fin n →₀ ℕ} (ht : t k = 0) {c : ℕ}
    (hc : om B (eb k) t = c) : cl k ((PsiS d hB k).val 0 F) t = conv c (cl k F t) := by
  funext j
  rw [cl, coeff_PsiS_zero hB hd k F _ (by rw [om_add_singleS hB hd, hc]), conv_of_sum k ht]

lemma cl_PsiS_inv (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (F : PS n) {t : Fin n →₀ ℕ} (ht : t k = 0) {c : ℕ}
    (hc : -om B (eb k) t = c) : cl k (((PsiS d hB k)⁻¹).val 0 F) t = conv c (cl k F t) := by
  funext j
  rw [cl, coeff_PsiS_inv_zero hB hd k F _ (by rw [om_add_singleS hB hd, hc]), conv_of_sum k ht]


lemma coeff_relMutS_class (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (F : PS n)
    {t : Fin n →₀ ℕ} (ht : t k = 0) (j : ℕ) :
    coeff (t + Finsupp.single k j) ((relMutS hB hd k B2 hB2).rel F) =
      if (j : ℤ) ≤ pp B k t then cl k F t ((pp B k t).toNat - j) else 0 := by
  rw [RelData.coeff_rel, relMutS_C]
  by_cases hj : (j : ℤ) ≤ pp B k t
  · rw [if_pos ((mem_cMut_iff k ht j).2 hj), if_pos hj, relMutS_tau_class hB hd k B2 hB2 ht hj]; rfl
  · rw [if_neg (fun h => hj ((mem_cMut_iff k ht j).1 h)), if_neg hj]


lemma rel_class_iffS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (F G : PS n)
    {t : Fin n →₀ ℕ} (ht : t k = 0) (hG : ∀ j, (pp B k t).toNat < j → cl k G t j = 0) :
    (∀ j, coeff (t + Finsupp.single k j) ((relMutS hB hd k B2 hB2).rel F) = coeff (t + Finsupp.single k j) G) ↔
      (∀ j ≤ (pp B k t).toNat, cl k G t j = cl k F t ((pp B k t).toNat - j)) := by
  have hpp := pp_nonneg B k t
  constructor
  · intro h j hj
    have := h j
    rw [coeff_relMutS_class hB hd k B2 hB2 F ht j, if_pos (by omega)] at this
    exact this.symm
  · intro h j
    rw [coeff_relMutS_class hB hd k B2 hB2 F ht j]
    split_ifs with hj
    · exact (h j (by omega)).symm
    · exact (hG j (by omega)).symm

/-- The four series of the uniqueness proof. -/
noncomputable def sXS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : PS n := logG (Om d B) (AsS d hB k).val
noncomputable def sXtS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : PS n := logG (Om d B) (AbS d hB k).val

/-- `ρ⁺` and `ρ⁻`. -/
noncomputable def RpS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : RelData n := relMutS hB hd k (mutate k B) rfl
noncomputable def RmS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : RelData n :=
  relMutS (skew_mut hB hd k) hd k B (mutate_mutate k B).symm

lemma supp_sXS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : ∀ a, a ≠ 0 → coeff a (sXS hB hd k) ≠ 0 → (a k : ℤ) ≤ pp B k a :=
  fun a ha h => (logG_AsS_supp hB hd k a ha h).2

lemma supp_sXtS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : ∀ a, a ≠ 0 → coeff a (sXtS hB hd k) ≠ 0 → (a k : ℤ) ≤ pm B k a :=
  fun a ha h => (logG_AbS_supp hB hd k a ha h).2

/-- **The class identity**: on the class `t + ℕ e_k`, `ρ⁺(log A_s) = log Y` iff `ρ⁻(log Y') = log A`. -/
theorem class_equivS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) {t : Fin n →₀ ℕ} (ht : t k = 0) :
    (∀ j, coeff (t + Finsupp.single k j) ((RpS hB hd k).rel (sXS hB hd k)) =
        coeff (t + Finsupp.single k j) (sXtS (skew_mut hB hd k) hd k)) ↔
      (∀ j, coeff (t + Finsupp.single k j) ((RmS hB hd k).rel (sXS (skew_mut hB hd k) hd k)) =
        coeff (t + Finsupp.single k j) (sXtS hB hd k)) := by
  have hB' := skew_mut hB hd k
  have hpp := pp_nonneg B k t
  have hpm := pm_nonneg B k t
  have hα := om_eb_eq' (diag_of hB hd k) k rfl t
  -- supports along the class
  have sP : ∀ j, (pm B k t).toNat < j → cl k (sXtS hB hd k) t j = 0 :=
    cl_zero_of k (supp_sXtS hB hd k) ht (pm_add_single k t)
  have sXs : ∀ j, (pp B k t).toNat < j → cl k (sXS hB hd k) t j = 0 :=
    cl_zero_of k (supp_sXS hB hd k) ht (pp_add_single k t)
  have sQ : ∀ j, (pp B k t).toNat < j → cl k (sXtS hB' hd k) t j = 0 :=
    cl_zero_of k (q := pp B k) (fun a ha h => by rw [← pm_mutate]; exact supp_sXtS hB' hd k a ha h) ht
      (pp_add_single k t)
  have sYt : ∀ j, (pm B k t).toNat < j → cl k (sXS hB' hd k) t j = 0 :=
    cl_zero_of k (q := pm B k) (fun a ha h => by rw [← pp_mutate]; exact supp_sXS hB' hd k a ha h) ht
      (pm_add_single k t)
  rw [RpS, rel_class_iffS hB hd k _ rfl _ _ ht sQ, RmS, rel_class_iffS hB' hd k _ _ _ _ ht (by rw [pp_mutate]; exact sP),
    pp_mutate]
  refine class_core _ _ _ _ _ _ sP sYt sXs sQ ?_
  rcases le_or_gt 0 (om B (eb k) t) with h0 | h0
  · refine Or.inl ⟨(om B (eb k) t).toNat, by omega, ?_, ?_⟩
    · rw [sXS, logG_AsS]; exact cl_PsiS hB hd k _ ht (by omega)
    · rw [sXtS, logG_AbS]; exact cl_PsiS_inv hB' hd k _ ht (by rw [om_mutate_eb]; omega)
  · refine Or.inr ⟨(-om B (eb k) t).toNat, by omega, ?_, ?_⟩
    · rw [sXtS, logG_AbS]; exact cl_PsiS_inv hB hd k _ ht (by omega)
    · rw [sXS, logG_AsS]; exact cl_PsiS hB' hd k _ ht (by rw [om_mutate_eb]; omega)


section relMutProps

variable (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B)

lemma relMutS_lev {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) : lev k ((relMutS hB hd k B2 hB2).tau b) = lev k b :=
  lev_congr k fun i hi => relMutS_tau_ne hB hd k B2 hB2 hb hi

lemma relMutS_om {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) :
    om B (eb k) ((relMutS hB hd k B2 hB2).tau b) = om B (eb k) b := by
  rw [om_eb_eq' (diag_of hB hd k) k rfl, om_eb_eq' (diag_of hB hd k) k rfl, pp_congr k (fun i hi => relMutS_tau_ne hB hd k B2 hB2 hb hi),
    pm_congr k (fun i hi => relMutS_tau_ne hB hd k B2 hB2 hb hi)]

lemma pre_coneP_sub_skS : (relMutS hB hd k B2 hB2).pre (coneP B k) ⊆ Sk k := fun a ha => by
  rw [mem_sk_iff, ← relMutS_lev hB hd k B2 hB2 ha.1]; exact one_le_lev ha.2.2.1

lemma coneM_sub_preS : coneM B2 k ⊆ (relMutS hB hd k B2 hB2).pre (coneP B k) := fun a ha => by
  subst hB2
  have haC : a ∈ cMut B k := by have := ha.2; rw [pm_mutate] at this; exact this
  refine ⟨haC, ha.1.1, ?_, ?_⟩
  · rw [mem_sk_iff, relMutS_lev hB hd k _ rfl haC]; exact one_le_lev ha.1
  · rw [relMutS_tau_k hB hd k _ rfl haC, pp_congr k (fun i hi => relMutS_tau_ne hB hd k _ rfl haC hi)]
    simp

lemma rel_lowLS {F G : PS n} {L : ℕ}
    (hlow : ∀ b, lev k b < L → coeff b ((relMutS hB hd k B2 hB2).rel F) = coeff b G) :
    (relMutS hB hd k B2 hB2).rel (lowL k L F) = lowL k L G := by
  ext b
  rw [RelData.coeff_rel, coeff_lowL]
  by_cases hbC : b ∈ cMut B k
  · rw [relMutS_C, if_pos hbC, coeff_lowL, relMutS_lev hB hd k B2 hB2 hbC]
    split_ifs with hl
    · rw [← hlow b hl, RelData.coeff_rel, relMutS_C, if_pos hbC]
    · rfl
  · rw [relMutS_C, if_neg hbC, coeff_lowL]
    split_ifs with hl
    · rw [← hlow b hl, RelData.coeff_rel, relMutS_C, if_neg hbC]
    · rfl

lemma relMutS_tau_ray {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) (hα : om B (eb k) b ≤ 0) {i : Fin n}
    (hi : b = Finsupp.single i (b i) ∧ b i ≠ 0) : (relMutS hB hd k B2 hB2).tau b = b := by
  by_cases hik : i = k
  · subst hik
    have h1 : (b i : ℤ) ≤ pp B i b := hb
    rw [hi.1, pp_single_k] at h1
    simp at h1; exact absurd h1 hi.2
  · have hbk : b k = 0 := by rw [hi.1]; simp [Finsupp.single_apply, hik]
    have hpp : pp B k b = 0 := by
      have hα' : om B (eb k) b = B k i * b i := by
        rw [om_eb, Finset.sum_eq_single i]
        · intro j _ hj; rw [hi.1]; simp [Finsupp.single_apply, Ne.symm hj]
        · simp
      have hBki : B k i ≤ 0 := by
        rw [hα'] at hα
        have : (0 : ℤ) < b i := by have := hi.2; omega
        nlinarith
      rw [hi.1, pp]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hik, pos, hBki]
      · simp [Finsupp.single_apply, Ne.symm hj]
    ext j
    by_cases hj : j = k
    · subst hj
      have := relMutS_tau_k hB hd j B2 hB2 hb
      rw [hpp, hbk] at this; simp at this; rw [this, hbk]
    · exact relMutS_tau_ne hB hd k B2 hB2 hb hj

lemma coeff_csdThetaS_eq_zero_of {b : Fin n →₀ ℕ} (h : ∀ i, ¬ (b = Finsupp.single i (b i) ∧ b i ≠ 0)) :
    coeff b (csdThetaS d) = 0 := by
  rw [coeff_csdThetaS]
  exact sum_eq_zero fun i _ => by rw [coeff_dH, coeff_dilogH, if_neg (h i), mul_zero]

lemma csdS_class {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) (hα : om B (eb k) b ≤ 0) :
    coeff b (csdThetaS d) = coeff ((relMutS hB hd k B2 hB2).tau b) (csdThetaS d) := by
  set R := relMutS hB hd k B2 hB2
  by_cases he : R.tau b = b
  · rw [he]
  have h1 : ∀ i, ¬ (b = Finsupp.single i (b i) ∧ b i ≠ 0) := fun i hi =>
    he (relMutS_tau_ray hB hd k B2 hB2 hb hα hi)
  have h2 : ∀ i, ¬ (R.tau b = Finsupp.single i (R.tau b i) ∧ R.tau b i ≠ 0) := fun i hi => by
    have hτC : R.tau b ∈ cMut B k := R.tau_mem hb
    have := relMutS_tau_ray hB hd k B2 hB2 hτC (by rw [relMutS_om hB hd k B2 hB2 hb]; exact hα) hi
    rw [R.tau_tau hb] at this
    exact he this.symm
  rw [coeff_csdThetaS_eq_zero_of h1, coeff_csdThetaS_eq_zero_of h2]

end relMutProps

/-! ### The level step through `ρ⁺` on classes with `α ≤ 0` -/

theorem mstepS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) {L : ℕ} (hL : 1 ≤ L)
    (hlow : ∀ b, lev k b < L →
      coeff b ((RpS hB hd k).rel (sXS hB hd k)) = coeff b (sXtS (skew_mut hB hd k) hd k))
    {b : Fin n →₀ ℕ} (hb : lev k b = L) (hα : om B (eb k) b ≤ 0) :
    coeff b ((RpS hB hd k).rel (sXS hB hd k)) = coeff b (sXtS (skew_mut hB hd k) hd k) := by
  have hB' := skew_mut hB hd k
  have hb0 : b ≠ 0 := ne_zero_of_lev k hb hL
  by_cases hbC : b ∉ cMut B k
  · rw [RpS, RelData.coeff_rel_of_not_mem _ _ hbC]
    symm; by_contra hne
    have := supp_sXtS hB' hd k b hb0 hne
    rw [pm_mutate] at this; exact hbC this
  push_neg at hbC
  set R := RpS hB hd k with hRdef
  have hRC : R.C = cMut B k := rfl
  have hbC' : b ∈ R.C := hbC
  rw [RelData.coeff_rel_of_mem _ _ hbC']
  have hTC : coneP B k ⊆ R.C := fun a ha => ha.2
  have hx : AsS d hB k ∈ G (Om d B) (coneP B k) (AddClosed.coneP B k) := AsS_mem_coneP hB hd k
  have hT1 : ∀ a ∈ coneP B k, 1 ≤ lev k a := fun a ha => one_le_lev ha.1
  have hτL : lev k (R.tau b) = L := by rw [hRdef, RpS, relMutS_lev hB hd k _ rfl hbC, hb]
  have e1 := logG_top hB k (AddClosed.coneP B k) zero_not_mem_coneP hT1 hx hL hτL
  have hy : AbS d hB' k ∈ G (Om d (mutate k B)) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) :=
    G_mono _ _ (coneM_sub_preS hB hd k _ rfl) (AbS_mem_coneM hB' hd k)
  have hpreSk : R.pre (coneP B k) ⊆ Sk k := pre_coneP_sub_skS hB hd k _ rfl
  have hT1' : ∀ a ∈ R.pre (coneP B k), 1 ≤ lev k a := fun a ha => one_le_lev (hpreSk ha)
  have e2 := logG_top hB' k (R.addClosed_pre (AddClosed.coneP B k)) (R.zero_not_mem_pre _) hT1' hy hL hb
  set z := expU hB (AddClosed.coneP B k) (lowL_coeff0 k L (log_exists hB (AddClosed.coneP B k) hx).1)
    (lowL_supp k L (log_exists hB (AddClosed.coneP B k) hx).2.1) with hzdef
  have hz : z ∈ G (Om d B) (coneP B k) (AddClosed.coneP B k) := expU_mem hB _ _ _
  have hρz : R.rho hB hB' (AddClosed.coneP B k) hz =
      expU hB' (R.addClosed_pre (AddClosed.coneP B k))
        (lowL_coeff0 k L (log_exists hB' (R.addClosed_pre (AddClosed.coneP B k)) hy).1)
        (lowL_supp k L (log_exists hB' (R.addClosed_pre (AddClosed.coneP B k)) hy).2.1) := by
    apply Units.ext
    show expG (Om d (mutate k B)) ((relMutS hB hd k (mutate k B) rfl).rel
        (logG (Om d B) (expG (Om d B) (lowL k L (logG (Om d B) (AsS d hB k).val))))) =
      expG (Om d (mutate k B)) (lowL k L (logG (Om d (mutate k B)) (AbS d hB' k).val))
    rw [logG_expG hB (AddClosed.coneP B k) (lowL_coeff0 k L (log_exists hB (AddClosed.coneP B k) hx).1)
        (lowL_supp k L (log_exists hB (AddClosed.coneP B k) hx).2.1)]
    exact congrArg (expG (Om d (mutate k B))) (rel_lowLS hB hd k _ rfl (F := logG (Om d B) (AsS d hB k).val)
      (G := logG (Om d (mutate k B)) (AbS d hB' k).val) hlow)
  have e3 : coeff b (ThetaD (Om d (mutate k B)) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k))
      (R.rho hB hB' (AddClosed.coneP B k) hz)) = coeff (R.tau b) (ThetaD (Om d B) (coneP B k) (AddClosed.coneP B k) z) :=
    R.ThetaD_rho hB hB' (AddClosed.coneP B k) hTC zero_not_mem_coneP hz hbC'
  rw [hρz] at e3
  have hbSk : b ∈ Sk k := (mem_sk_iff k).2 (by omega)
  have hτSk : R.tau b ∈ Sk k := (mem_sk_iff k).2 (by omega)
  have e4 : coeff b (ThetaD (Om d (mutate k B)) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k))
      (AbS d hB' k)) = coeff b (csdThetaS d) := by
    rw [ThetaD_mono (AddClosed.sk k) (zero_not_mem_sk k) hB' (R.addClosed_pre (AddClosed.coneP B k))
      (R.zero_not_mem_pre _) hpreSk hy,
      ThetaD_AbS d hB' k hbSk (om_Om_nonneg hd (by rw [om_mutate_eb]; omega)), csdS_thetaD]
  have e5 : coeff (R.tau b) (ThetaD (Om d B) (coneP B k) (AddClosed.coneP B k) (AsS d hB k)) =
      coeff (R.tau b) (csdThetaS d) := by
    rw [ThetaD_mono (AddClosed.sk k) (zero_not_mem_sk k) hB (AddClosed.coneP B k) zero_not_mem_coneP
      coneP_sub_sk hx, ThetaD_AsS d hB k hτSk (om_Om_nonpos hd (by rw [hRdef, RpS, relMutS_om hB hd k _ rfl hbC]; exact hα)),
      csdS_thetaD]
  rw [sXS, e1, sXtS, e2, e3, e4, e5, csdS_class hB hd k _ rfl hbC hα]
  rfl

theorem mstepS' (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (hB2s : IsSkew (Om d B2)) {L : ℕ}
    (hL : 1 ≤ L)
    (hlow : ∀ b, lev k b < L → coeff b ((relMutS hB hd k B2 hB2).rel (sXS hB hd k)) = coeff b (sXtS hB2s hd k))
    {b : Fin n →₀ ℕ} (hb : lev k b = L) (hα : om B (eb k) b ≤ 0) :
    coeff b ((relMutS hB hd k B2 hB2).rel (sXS hB hd k)) = coeff b (sXtS hB2s hd k) := by
  subst hB2; exact mstepS hB hd k hL hlow hb hα


/-- **C5**, levelwise. -/
theorem mi_unique_ltS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : ∀ L, ∀ b, lev k b < L →
    coeff b ((RpS hB hd k).rel (sXS hB hd k)) = coeff b (sXtS (skew_mut hB hd k) hd k) := by
  have hB' := skew_mut hB hd k
  intro L
  induction L with
  | zero => intro b hb; omega
  | succ L ih =>
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hlt | hL
    · exact ih b hlt
    rcases Nat.eq_zero_or_pos L with h0 | hL1
    · subst h0
      rw [sXtS, coeff_logG_lev0 hB' k (AbS_mem d hB' k) hL]
      by_cases hbC : b ∈ cMut B k
      · rw [RpS, RelData.coeff_rel_of_mem _ _ hbC]
        exact coeff_logG_lev0 hB k (AsS_mem d hB k) (by rw [relMutS_lev hB hd k _ rfl hbC, hL])
      · exact RelData.coeff_rel_of_not_mem _ _ hbC
    have hlowm : ∀ a, lev k a < L →
        coeff a ((RmS hB hd k).rel (sXS hB' hd k)) = coeff a (sXtS hB hd k) := by
      intro a ha
      have hcls := (class_equivS hB hd k (class_base_k k a)).1 (fun j => ih _ (by
        rw [lev_add_single, lev_sub_single]; omega))
      have := hcls (a k)
      rwa [class_decomp] at this
    rcases le_or_gt (om B (eb k) b) 0 with hα | hα
    · exact mstepS hB hd k hL1 ih hL hα
    · have hcls := (class_equivS hB hd k (class_base_k k b)).2 (fun j =>
        mstepS' hB' hd k B (mutate_mutate k B).symm hB hL1 hlowm
          (by rw [lev_add_single, lev_sub_single, hL])
          (by rw [om_mutate_eb, om_add_singleS hB hd, om_sub_single' (diag_of hB hd k)]; omega))
      have := hcls (b k)
      rwa [class_decomp] at this

/-- **C5 (U)**: `ρ⁺(log A_s) = log Y`. -/
theorem mi_uniqueS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) :
    (RpS hB hd k).rel (sXS hB hd k) = sXtS (skew_mut hB hd k) hd k :=
  MvPowerSeries.ext fun b => mi_unique_ltS hB hd k _ b (Nat.lt_succ_self _)

/-- **C5 (U)** for the units: `ρ⁺(A_s) = Y`, i.e. `ρ⁺(g_s Ψ⁻¹) = Ψ'⁻¹ g_{s'}`. -/
theorem rho_AsS (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) :
    (RpS hB hd k).rho hB (skew_mut hB hd k) (AddClosed.coneP B k) (AsS_mem_coneP hB hd k) =
      AbS d (skew_mut hB hd k) k := by
  apply Units.ext
  rw [RelData.rho_val]
  show expG (Om d (mutate k B)) ((RpS hB hd k).rel (sXS hB hd k)) = _
  rw [mi_uniqueS]
  exact (log_exists (skew_mut hB hd k) (AddClosed.sk k) (AbS_mem d (skew_mut hB hd k) k)).2.2


end QuiverMutation.SignCohSym
