import QuiverMutation.SignCohSym.MIFin

/-!
# C3 (cone lemma) for skew-symmetrizable seeds (copy of `SignCoh/MIFin2.lean`)

Here `B` is the exchange matrix with symmetrizer `d` (`hB : IsSkew (Om d B)`, `hd : d > 0`), the group matrix is
`Om d B`, and `α(a) = om B (eb k) a = Σ_j b_kj a_j = ω(e_k, a)/d_k ∈ ℤ` (P3-PROOF (2): the class multiplier of
`Ad Ψ_s[e_k]` is `(1+u)^α`).
* `logG_AbS_supp`: `log(Ψ⁻¹ g_s)` is supported in `{a ∈ Sk : a_k ≤ Σ_{i≠k} [-b_ki]_+ a_i}` (= `N⁺_s ∩ N⁺_{μ_k^- s}`);
* `logG_AsS_supp`: `log(g_s Ψ⁻¹)` is supported in `{a ∈ Sk : a_k ≤ Σ_{i≠k} [b_ki]_+ a_i}` (= `N⁺_s ∩ N⁺_{μ_k^+ s}`).
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries Finset

variable {n : ℕ} {B : Mat n} {d : Fin n → ℤ}

lemma diag_of (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n) : B k k = 0 :=
  (isSymz_of_skew hd hB).diag k

lemma om_eb_eq' {k : Fin n} (hkk : B k k = 0) (k' : Fin n) (hk : k' = k) (a : Fin n →₀ ℕ) :
    om B (eb k') a = pp B k' a - pm B k' a := by
  subst hk
  rw [om_eb, pp, pm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · subst h; simp [hkk]
  · rw [← sub_mul]; congr 1; simp only [pos]; omega

lemma om_sub_single' {k : Fin n} (hkk : B k k = 0) (a : Fin n →₀ ℕ) (j : ℕ) :
    om B (eb k) (a - Finsupp.single k j) = om B (eb k) a := by
  rw [om_eb_eq' hkk k rfl, om_eb_eq' hkk k rfl, pp_sub_single, pm_sub_single]

lemma om_Om_eb (k : Fin n) (a : Fin n →₀ ℕ) : om (Om d B) (eb k) a = d k * om B (eb k) a := by
  rw [om_eb, om_eb, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Om_apply]; ring

lemma om_Om_nonneg (hd : ∀ i, 0 < d i) {k : Fin n} {a : Fin n →₀ ℕ} (h : 0 ≤ om B (eb k) a) :
    0 ≤ om (Om d B) (eb k) a := by
  rw [om_Om_eb]; exact mul_nonneg (hd k).le h

lemma om_Om_nonpos (hd : ∀ i, 0 < d i) {k : Fin n} {a : Fin n →₀ ℕ} (h : om B (eb k) a ≤ 0) :
    om (Om d B) (eb k) a ≤ 0 := by
  rw [om_Om_eb]; exact mul_nonpos_of_nonneg_of_nonpos (hd k).le h

variable (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) (k : Fin n)

include hB hd in
lemma coeff_PsiS_zero (F : PS n) (b : Fin n →₀ ℕ) {c : ℕ} (hc : om B (eb k) b = c) :
    coeff b ((PsiS d hB k).val 0 F) =
      ∑ i ∈ range (b k + 1), coeff (b - Finsupp.single k i) F * (c.choose i : ℚ) := by
  have hΨ : IsGElt (Om d B) _ (PsiS d hB k).val := PsiS_mem_ray d hB k
  rw [hΨ.coeff_apply, sum_antidiagonal_ray k b]
  · refine sum_congr rfl fun i hi => ?_
    have hm : (d k : ℚ)⁻¹ * (((0 + bsh (Om d B) (b - Finsupp.single k i)) k : ℤ) : ℚ) = (c : ℚ) := by
      rw [zero_add, bsh_apply_k, om_Om_eb, om_sub_single' (diag_of hB hd k), hc]
      have : (d k : ℚ) ≠ 0 := by exact_mod_cast (hd k).ne'
      push_cast; field_simp
    rw [U_PsiS_nat d hB k _ hm, coeff_one_add_pow]
    simp
  · intro p _ hp
    by_cases h0 : p.2 = 0
    · exact absurd (by rw [h0]; simp) hp
    have hs := hΨ.supp (0 + bsh (Om d B) p.1) p.2 h0
    by_contra hne
    have hmem := hs (right_ne_zero_of_mul hne)
    exact hp ((par_eb_iff k _).1 hmem.2.2)

include hB hd in
lemma coeff_PsiS_inv_zero (F : PS n) (b : Fin n →₀ ℕ) {c : ℕ} (hc : -om B (eb k) b = c) :
    coeff b (((PsiS d hB k)⁻¹).val 0 F) =
      ∑ i ∈ range (b k + 1), coeff (b - Finsupp.single k i) F * (c.choose i : ℚ) := by
  have hΨ : IsGElt (Om d B) _ ((PsiS d hB k)⁻¹).val := PsiS_inv_mem_ray d hB k
  rw [hΨ.coeff_apply, sum_antidiagonal_ray k b]
  · refine sum_congr rfl fun i hi => ?_
    have hm : -((d k : ℚ)⁻¹ * (((0 + bsh (Om d B) (b - Finsupp.single k i)) k : ℤ) : ℚ)) = (c : ℚ) := by
      rw [zero_add, bsh_apply_k, om_Om_eb, om_sub_single' (diag_of hB hd k)]
      have : (d k : ℚ) ≠ 0 := by exact_mod_cast (hd k).ne'
      have hc' : (-(om B (eb k) b) : ℚ) = c := by exact_mod_cast hc
      rw [← hc']; push_cast; field_simp
    rw [U_PsiS_inv d hB k _ hm, coeff_one_add_pow]
    simp
  · intro p _ hp
    by_cases h0 : p.2 = 0
    · exact absurd (by rw [h0]; simp) hp
    have hs := hΨ.supp (0 + bsh (Om d B) p.1) p.2 h0
    by_contra hne
    have hmem := hs (right_ne_zero_of_mul hne)
    exact hp ((par_eb_iff k _).1 hmem.2.2)

/-! ### The diagonal data of `csd` -/

lemma coeff_csdThetaS_eq_zero {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hak : a k ≠ 0) : coeff a (csdThetaS d) = 0 := by
  rw [coeff_csdThetaS]
  refine sum_eq_zero fun i _ => ?_
  rw [coeff_dH, coeff_dilogH, if_neg, mul_zero]
  rintro ⟨h1, h2⟩
  by_cases hik : i = k
  · subst hik; exact ha.2 ((par_eb_iff i a).2 h1)
  · apply hak; rw [h1]; simp [Finsupp.single_apply, hik]

include hB in
lemma coeff_thetaD_csdS_eq_zero {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hak : a k ≠ 0) :
    coeff a (ThetaD (Om d B) (Sall n) AddClosed.sall (csdS d hB)) = 0 := by
  rw [csdS_thetaD]; exact coeff_csdThetaS_eq_zero k ha hak

/-! ### Class steps: `Ψ_0` raises the `k`-coordinate bound by `α` -/

include hB hd in
lemma PsiS_class_zero {F : PS n} {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hP : a ∉ coneP B k) {c : ℕ}
    (hc : om B (eb k) a = c)
    (hF : ∀ i, i ≤ a k → a - Finsupp.single k i ∉ coneM B k → coeff (a - Finsupp.single k i) F = 0) :
    coeff a ((PsiS d hB k).val 0 F) = 0 := by
  rw [coeff_PsiS_zero hB hd k F a hc]
  refine sum_eq_zero fun i hi => ?_
  have hik : i ≤ a k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  by_cases hic : c < i
  · rw [Nat.choose_eq_zero_of_lt hic]; simp
  · rw [hF i hik ?_, zero_mul]
    rintro ⟨_, hm⟩
    have hak : ¬ ((a k : ℤ) ≤ pp B k a) := fun h => hP ⟨ha, h⟩
    rw [sub_single_k, pm_sub_single, Nat.cast_sub hik] at hm
    have := om_eb_eq' (diag_of hB hd k) k rfl a
    omega

include hB hd in
lemma PsiSinv_class_zero {F : PS n} {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hM : a ∉ coneM B k) {c : ℕ}
    (hc : -om B (eb k) a = c)
    (hF : ∀ i, i ≤ a k → a - Finsupp.single k i ∉ coneP B k → coeff (a - Finsupp.single k i) F = 0) :
    coeff a (((PsiS d hB k)⁻¹).val 0 F) = 0 := by
  rw [coeff_PsiS_inv_zero hB hd k F a hc]
  refine sum_eq_zero fun i hi => ?_
  have hik : i ≤ a k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  by_cases hic : c < i
  · rw [Nat.choose_eq_zero_of_lt hic]; simp
  · rw [hF i hik ?_, zero_mul]
    rintro ⟨_, hm⟩
    have hak : ¬ ((a k : ℤ) ≤ pm B k a) := fun h => hM ⟨ha, h⟩
    rw [sub_single_k, pp_sub_single, Nat.cast_sub hik] at hm
    have := om_eb_eq' (diag_of hB hd k) k rfl a
    omega

/-! ### C3 -/


lemma logG_AsS : logG (Om d B) (AsS d hB k).val = (PsiS d hB k).val 0 (logG (Om d B) (AbS d hB k).val) := by
  have e : AsS d hB k = PsiS d hB k * AbS d hB k * (PsiS d hB k)⁻¹ := by rw [AsS, AbS]; group
  rw [e]
  exact logG_conj AddClosed.sall hB (PsiS_mem_sall d hB k) (G_mono _ _ (sk_sub_sall k) (AbS_mem d hB k))

lemma logG_AbS : logG (Om d B) (AbS d hB k).val = ((PsiS d hB k)⁻¹).val 0 (logG (Om d B) (AsS d hB k).val) := by
  have e : AbS d hB k = (PsiS d hB k)⁻¹ * AsS d hB k * (PsiS d hB k)⁻¹⁻¹ := by rw [AsS, AbS]; group
  rw [e]
  exact logG_conj AddClosed.sall hB ((G (Om d B) _ _).inv_mem (PsiS_mem_sall d hB k))
    (G_mono _ _ (sk_sub_sall k) (AsS_mem d hB k))

include hd in
/-- **C3** (levelwise statement). -/
theorem cone_supp_ltS (L : ℕ) : ∀ a, lev k a < L →
    (coeff a (logG (Om d B) (AbS d hB k).val) ≠ 0 → a ∈ coneM B k) ∧
      (coeff a (logG (Om d B) (AsS d hB k).val) ≠ 0 → a ∈ coneP B k) := by
  have sA := (log_exists hB (AddClosed.sk k) (AbS_mem d hB k)).2.1
  have sS := (log_exists hB (AddClosed.sk k) (AsS_mem d hB k)).2.1
  have zA := (log_exists hB (AddClosed.sk k) (AbS_mem d hB k)).1
  have zS := (log_exists hB (AddClosed.sk k) (AsS_mem d hB k)).1
  induction L with
  | zero => intro a ha; omega
  | succ L ih =>
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt | hL
    · exact ih a hlt
    rcases Nat.eq_zero_or_pos L with hL0 | hL1
    · -- level 0: nothing in `Sk`
      subst hL0
      have hnot : ∀ F : PS n, SuppIn (Sk k) F → coeff 0 F = 0 → coeff a F = 0 := fun F hF hF0 => by
        by_cases ha0 : a = 0
        · rw [ha0]; exact hF0
        by_contra hne
        have := one_le_lev (hF a ha0 hne); omega
      exact ⟨fun h => absurd (hnot _ sA zA) h, fun h => absurd (hnot _ sS zS) h⟩
    have hi : ∀ b, lev k b = L → 0 ≤ om B (eb k) b → coeff b (logG (Om d B) (AbS d hB k).val) ≠ 0 →
        b ∈ coneM B k := by
      intro b hbL hbα hne
      by_contra hbM
      have hbS : b ∈ Sk k := sA b (ne_zero_of_lev k hbL hL1) hne
      have hbk : b k ≠ 0 := k_pos_of_not_cone k (pm_nonneg B k b) (fun h => hbM ⟨hbS, h⟩)
      rw [logG_coeff_eq_thetaD hB k (AddClosed.coneM B k) zero_not_mem_coneM coneM_sub_sk (AbS_mem d hB k)
        hL1 (fun c hc => (ih c hc).1) hbL hbM, ThetaD_AbS d hB k hbS (om_Om_nonneg hd hbα),
        coeff_thetaD_csdS_eq_zero hB k hbS hbk] at hne
      exact hne rfl
    have hii : ∀ b, lev k b = L → om B (eb k) b ≤ 0 → coeff b (logG (Om d B) (AsS d hB k).val) ≠ 0 →
        b ∈ coneP B k := by
      intro b hbL hbα hne
      by_contra hbP
      have hbS : b ∈ Sk k := sS b (ne_zero_of_lev k hbL hL1) hne
      have hbk : b k ≠ 0 := k_pos_of_not_cone k (pp_nonneg B k b) (fun h => hbP ⟨hbS, h⟩)
      rw [logG_coeff_eq_thetaD hB k (AddClosed.coneP B k) zero_not_mem_coneP coneP_sub_sk (AsS_mem d hB k)
        hL1 (fun c hc => (ih c hc).2) hbL hbP, ThetaD_AsS d hB k hbS (om_Om_nonpos hd hbα),
        coeff_thetaD_csdS_eq_zero hB k hbS hbk] at hne
      exact hne rfl
    have ha0 := ne_zero_of_lev k hL hL1
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · rcases le_or_gt 0 (om B (eb k) a) with hα | hα
      · exact hi a hL hα hne
      by_contra haM
      have haS : a ∈ Sk k := sA a ha0 hne
      rw [logG_AbS] at hne
      refine hne (PsiSinv_class_zero hB hd k haS haM (c := (-om B (eb k) a).toNat) (by omega) fun i _ hiP => ?_)
      by_contra hne'
      exact hiP (hii _ (by rw [lev_sub_single, hL]) (by rw [om_sub_single' (diag_of hB hd k)]; omega) hne')
    · rcases le_or_gt (om B (eb k) a) 0 with hα | hα
      · exact hii a hL hα hne
      by_contra haP
      have haS : a ∈ Sk k := sS a ha0 hne
      rw [logG_AsS] at hne
      refine hne (PsiS_class_zero hB hd k haS haP (c := (om B (eb k) a).toNat) (by omega) fun i _ hiM => ?_)
      by_contra hne'
      exact hiM (hi _ (by rw [lev_sub_single, hL]) (by rw [om_sub_single' (diag_of hB hd k)]; omega) hne')

include hd in
/-- **C3**: `log A` is supported in `coneM`. -/
theorem logG_AbS_supp : SuppIn (coneM B k) (logG (Om d B) (AbS d hB k).val) := fun a _ h =>
  (cone_supp_ltS hB hd k (lev k a + 1) a (Nat.lt_succ_self _)).1 h

include hd in
/-- **C3**: `log A_s` is supported in `coneP`. -/
theorem logG_AsS_supp : SuppIn (coneP B k) (logG (Om d B) (AsS d hB k).val) := fun a _ h =>
  (cone_supp_ltS hB hd k (lev k a + 1) a (Nat.lt_succ_self _)).2 h

include hd in
theorem AbS_mem_coneM : AbS d hB k ∈ G (Om d B) (coneM B k) (AddClosed.coneM B k) :=
  mem_of_logG_supp hB (AddClosed.sk k) (AddClosed.coneM B k) (AbS_mem d hB k) (logG_AbS_supp hB hd k)

include hd in
theorem AsS_mem_coneP : AsS d hB k ∈ G (Om d B) (coneP B k) (AddClosed.coneP B k) :=
  mem_of_logG_supp hB (AddClosed.sk k) (AddClosed.coneP B k) (AsS_mem d hB k) (logG_AsS_supp hB hd k)

end QuiverMutation.SignCohSym
