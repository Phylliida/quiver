import QuiverMutation.SignCoh.MIPsi

/-!
# Relabeling along a change of seed (MI-LEAN.md §3)

Data (`RelData`): an integer matrix `E` with `E² = 1`, matrices `B, B'` with `B' = Eᵀ B E`, and a cone `C ⊆ ℕⁿ`
(containing `0`, closed under `+`) mapped to itself by `a ↦ E a`. Then `τ a = E a` is an additive involution of `C`
preserving `ω` (`om_tau`), and `Rel F = F ∘ τ` (on `C`) is multiplicative on series supported in `C`, compatible with
brackets, Euler derivations, and exponentials of Hamiltonians (with weights `m ↦ Eᵀ m`).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset Matrix

variable {n : ℕ}

/-- The data of a relabeling. -/
structure RelData (n : ℕ) where
  E : Matrix (Fin n) (Fin n) ℤ
  B : Mat n
  B' : Mat n
  C : Set (Fin n →₀ ℕ)
  hE2 : E * E = 1
  hB' : B' = Eᵀ * B * E
  hC0 : (0 : Fin n →₀ ℕ) ∈ C
  hCadd : ∀ a b, a ∈ C → b ∈ C → a + b ∈ C
  hCnn : ∀ a ∈ C, ∀ i, 0 ≤ (E *ᵥ toL a) i
  hCmap : ∀ a ∈ C, Finsupp.equivFunOnFinite.symm (fun i => ((E *ᵥ toL a) i).toNat) ∈ C

/-- The middle factor depends only on the values of the functional on `T`. -/
lemma zeroPart_congr_z {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {B : Mat n}
    (hB : IsSkew B) {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    {z₁ z₂ : Fin n → Γ} (hz : ∀ a ∈ T, zval z₁ a = zval z₂ a) {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) :
    zeroPart B T hT z₁ x = zeroPart B T hT z₂ x := by
  obtain ⟨h0, xp, hxp, xm, hxm, e⟩ := isZeroPart_zeroPart hT hT0 hB z₁ hx
  symm
  exact zeroPart_eq hT hT0 z₂ ⟨G_mono (hT.zero z₁) (hT.zero z₂) (fun a ha => ⟨ha.1, by rw [← hz a ha.1]; exact ha.2⟩) h0,
    xp, G_mono (hT.pos z₁) (hT.pos z₂) (fun a ha => ⟨ha.1, by rw [← hz a ha.1]; exact ha.2⟩) hxp,
    xm, G_mono (hT.neg z₁) (hT.neg z₂) (fun a ha => ⟨ha.1, by rw [← hz a ha.1]; exact ha.2⟩) hxm, e⟩

namespace RelData

variable (R : RelData n)

/-- The relabeling of exponents. -/
noncomputable def tau (a : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => ((R.E *ᵥ toL a) i).toNat)

lemma toL_tau {a : Fin n →₀ ℕ} (ha : a ∈ R.C) : toL (R.tau a) = R.E *ᵥ toL a := by
  ext i; simp [tau, toL, Int.toNat_of_nonneg (R.hCnn a ha i)]

lemma tau_mem {a : Fin n →₀ ℕ} (ha : a ∈ R.C) : R.tau a ∈ R.C := R.hCmap a ha

lemma toL_injective : Function.Injective (toL (n := n)) := fun a b h => by
  ext i; have := congrFun h i; simpa [toL] using this

lemma tau_tau {a : Fin n →₀ ℕ} (ha : a ∈ R.C) : R.tau (R.tau a) = a := by
  apply toL_injective
  rw [R.toL_tau (R.tau_mem ha), R.toL_tau ha, mulVec_mulVec, R.hE2, one_mulVec]

lemma tau_add {a b : Fin n →₀ ℕ} (ha : a ∈ R.C) (hb : b ∈ R.C) : R.tau (a + b) = R.tau a + R.tau b := by
  apply toL_injective
  rw [R.toL_tau (R.hCadd a b ha hb), toL_add, toL_add, R.toL_tau ha, R.toL_tau hb, mulVec_add]

lemma tau_zero : R.tau 0 = 0 := by
  apply toL_injective; rw [R.toL_tau R.hC0]; simp

lemma tau_injective {a b : Fin n →₀ ℕ} (ha : a ∈ R.C) (hb : b ∈ R.C) (h : R.tau a = R.tau b) : a = b := by
  rw [← R.tau_tau ha, ← R.tau_tau hb, h]

lemma om_eq_dot (B : Mat n) (a b : Fin n →₀ ℕ) : om B a b = toL a ⬝ᵥ (B *ᵥ toL b) := by
  simp only [om, dotProduct, mulVec, toL_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `τ` preserves the skew form. -/
lemma om_tau {a b : Fin n →₀ ℕ} (ha : a ∈ R.C) (hb : b ∈ R.C) : om R.B' (R.tau a) (R.tau b) = om R.B a b := by
  rw [om_eq_dot, om_eq_dot, R.toL_tau ha, R.toL_tau hb, R.hB']
  have h1 : (R.Eᵀ * R.B * R.E) *ᵥ (R.E *ᵥ toL b) = R.Eᵀ *ᵥ (R.B *ᵥ toL b) := by
    rw [← mulVec_mulVec, show R.E *ᵥ R.E *ᵥ toL b = toL b by rw [mulVec_mulVec, R.hE2, one_mulVec],
      ← mulVec_mulVec]
  rw [h1, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, R.hE2, one_mulVec]

/-- The relabeled weight. -/
def wt (m : Wt n) : Wt n := R.Eᵀ *ᵥ m

lemma pair_eq_dot (m : Wt n) (a : Fin n →₀ ℕ) : pair m a = m ⬝ᵥ toL a := by
  simp [pair, dotProduct]

lemma pair_tau (m : Wt n) {a : Fin n →₀ ℕ} (ha : a ∈ R.C) : pair (R.wt m) (R.tau a) = pair m a := by
  rw [pair_eq_dot, pair_eq_dot, R.toL_tau ha, wt, dotProduct_mulVec]
  have : (R.Eᵀ *ᵥ m) ᵥ* R.E = m := by
    rw [← mulVec_transpose, mulVec_mulVec, ← transpose_mul, R.hE2, transpose_one, one_mulVec]
  rw [this]

/-- Series supported in `C`. -/
def CSupp (F : PS n) : Prop := ∀ a, coeff a F ≠ 0 → a ∈ R.C

open Classical in
/-- The relabeling of series. -/
noncomputable def rel (F : PS n) : PS n := fun a => if a ∈ R.C then coeff (R.tau a) F else 0

open Classical in
lemma coeff_rel (F : PS n) (a : Fin n →₀ ℕ) :
    coeff a (R.rel F) = if a ∈ R.C then coeff (R.tau a) F else 0 := by
  rw [coeff_apply]; rfl

lemma coeff_rel_of_mem (F : PS n) {a : Fin n →₀ ℕ} (ha : a ∈ R.C) : coeff a (R.rel F) = coeff (R.tau a) F := by
  classical
  rw [coeff_rel, if_pos ha]

lemma coeff_rel_of_not_mem (F : PS n) {a : Fin n →₀ ℕ} (ha : a ∉ R.C) : coeff a (R.rel F) = 0 := by
  classical
  rw [coeff_rel, if_neg ha]

lemma rel_csupp (F : PS n) : R.CSupp (R.rel F) := fun a ha => by
  by_contra h; exact ha (R.coeff_rel_of_not_mem F h)

lemma rel_rel {F : PS n} (hF : R.CSupp F) : R.rel (R.rel F) = F := by
  ext a
  by_cases ha : a ∈ R.C
  · rw [R.coeff_rel_of_mem _ ha, R.coeff_rel_of_mem _ (R.tau_mem ha), R.tau_tau ha]
  · rw [R.coeff_rel_of_not_mem _ ha]; by_contra h; exact ha (hF a (Ne.symm h))

lemma rel_add (F G : PS n) : R.rel (F + G) = R.rel F + R.rel G := by
  ext a; by_cases ha : a ∈ R.C
  · simp only [map_add, R.coeff_rel_of_mem _ ha]
  · simp only [map_add, R.coeff_rel_of_not_mem _ ha, add_zero]

lemma rel_smul (r : ℚ) (F : PS n) : R.rel (r • F) = r • R.rel F := by
  ext a; by_cases ha : a ∈ R.C
  · simp only [coeff_smul, R.coeff_rel_of_mem _ ha]
  · simp only [coeff_smul, R.coeff_rel_of_not_mem _ ha, mul_zero]

lemma rel_sub (F G : PS n) : R.rel (F - G) = R.rel F - R.rel G := by
  rw [sub_eq_add_neg, R.rel_add, show -G = (-1 : ℚ) • G by simp, R.rel_smul]; simp [sub_eq_add_neg]

lemma tau_ne_zero {a : Fin n →₀ ℕ} (ha : a ∈ R.C) (h0 : a ≠ 0) : R.tau a ≠ 0 := by
  intro h; apply h0; rw [← R.tau_tau ha, h, R.tau_zero]

lemma rel_one : R.rel (1 : PS n) = 1 := by
  classical
  ext a
  by_cases ha : a ∈ R.C
  · rw [R.coeff_rel_of_mem _ ha, coeff_one, coeff_one]
    by_cases h0 : a = 0
    · subst h0; rw [R.tau_zero]
    · rw [if_neg (R.tau_ne_zero ha h0), if_neg h0]
  · rw [R.coeff_rel_of_not_mem _ ha, coeff_one, if_neg]; rintro rfl; exact ha R.hC0

/-- The convolution sums correspond under `τ`. -/
lemma conv_rel (w w' : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → ℚ)
    (hw : ∀ b c, b ∈ R.C → c ∈ R.C → w' (R.tau b) (R.tau c) = w b c) {F G : PS n} (hF : R.CSupp F)
    (hG : R.CSupp G) {c : Fin n →₀ ℕ} (hc : c ∈ R.C) :
    ∑ p ∈ antidiagonal (R.tau c), w p.1 p.2 * (coeff p.1 F * coeff p.2 G) =
      ∑ q ∈ antidiagonal c, w' q.1 q.2 * (coeff q.1 (R.rel F) * coeff q.2 (R.rel G)) := by
  classical
  have hL := (Finset.sum_filter_of_ne (s := antidiagonal (R.tau c))
    (f := fun p => w p.1 p.2 * (coeff p.1 F * coeff p.2 G)) (p := fun p => p.1 ∈ R.C ∧ p.2 ∈ R.C)
    (fun p _ h => by
      refine ⟨by_contra fun h1 => h (by beta_reduce; rw [show coeff p.1 F = 0 by by_contra h2; exact h1 (hF _ h2)]; simp),
        by_contra fun h1 => h (by beta_reduce; rw [show coeff p.2 G = 0 by by_contra h2; exact h1 (hG _ h2)]; simp)⟩)).symm
  have hR := (Finset.sum_filter_of_ne (s := antidiagonal c)
    (f := fun q => w' q.1 q.2 * (coeff q.1 (R.rel F) * coeff q.2 (R.rel G)))
    (p := fun q => q.1 ∈ R.C ∧ q.2 ∈ R.C)
    (fun q _ h => by
      refine ⟨by_contra fun h1 => h (by beta_reduce; rw [R.coeff_rel_of_not_mem _ h1]; simp),
        by_contra fun h1 => h (by beta_reduce; rw [R.coeff_rel_of_not_mem G h1]; simp)⟩)).symm
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => (R.tau p.1, R.tau p.2)) (fun q => (R.tau q.1, R.tau q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_antidiagonal] at hp ⊢
    refine ⟨?_, R.tau_mem hp.2.1, R.tau_mem hp.2.2⟩
    rw [← R.tau_add hp.2.1 hp.2.2, hp.1, R.tau_tau hc]
  · intro q hq
    simp only [mem_filter, mem_antidiagonal] at hq ⊢
    refine ⟨?_, R.tau_mem hq.2.1, R.tau_mem hq.2.2⟩
    rw [← R.tau_add hq.2.1 hq.2.2, hq.1]
  · intro p hp
    simp only [mem_coe, mem_filter] at hp
    simp [R.tau_tau hp.2.1, R.tau_tau hp.2.2]
  · intro q hq
    simp only [mem_coe, mem_filter] at hq
    simp [R.tau_tau hq.2.1, R.tau_tau hq.2.2]
  · intro p hp
    simp only [mem_filter] at hp
    rw [R.coeff_rel_of_mem _ (R.tau_mem hp.2.1), R.coeff_rel_of_mem _ (R.tau_mem hp.2.2),
      R.tau_tau hp.2.1, R.tau_tau hp.2.2, hw _ _ hp.2.1 hp.2.2]

lemma coeff_mul_eq_sum_w (F G : PS n) (c : Fin n →₀ ℕ) :
    coeff c (F * G) = ∑ p ∈ antidiagonal c, (fun _ _ => (1 : ℚ)) p.1 p.2 * (coeff p.1 F * coeff p.2 G) := by
  classical
  rw [coeff_mul]; simp

lemma rel_mul {F G : PS n} (hF : R.CSupp F) (hG : R.CSupp G) : R.rel (F * G) = R.rel F * R.rel G := by
  classical
  ext c
  by_cases hc : c ∈ R.C
  · rw [R.coeff_rel_of_mem _ hc, coeff_mul_eq_sum_w, coeff_mul_eq_sum_w,
      R.conv_rel (fun _ _ => (1 : ℚ)) (fun _ _ => (1 : ℚ)) (fun _ _ _ _ => rfl) hF hG hc]
  · rw [R.coeff_rel_of_not_mem _ hc, coeff_mul]
    symm
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mem_antidiagonal] at hq
    by_cases h1 : q.1 ∈ R.C
    · by_cases h2 : q.2 ∈ R.C
      · exact absurd (hq ▸ R.hCadd _ _ h1 h2) hc
      · rw [R.coeff_rel_of_not_mem G h2, mul_zero]
    · rw [R.coeff_rel_of_not_mem F h1, zero_mul]

lemma csupp_mul {F G : PS n} (hF : R.CSupp F) (hG : R.CSupp G) : R.CSupp (F * G) := fun c hc => by
  classical
  rw [coeff_mul] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  rw [← hp]; exact R.hCadd _ _ (hF _ (left_ne_zero_of_mul hne)) (hG _ (right_ne_zero_of_mul hne))

lemma csupp_wbr (B : Mat n) (m m' : Wt n) {F G : PS n} (hF : R.CSupp F) (hG : R.CSupp G) :
    R.CSupp (wbr B m m' F G) := fun c hc => by
  rw [coeff_wbr] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  have hne' := right_ne_zero_of_mul hne
  rw [← hp]; exact R.hCadd _ _ (hF _ (left_ne_zero_of_mul hne')) (hG _ (right_ne_zero_of_mul hne'))

lemma rel_wbr (m m' : Wt n) {F G : PS n} (hF : R.CSupp F) (hG : R.CSupp G) :
    R.rel (wbr R.B m m' F G) = wbr R.B' (R.wt m) (R.wt m') (R.rel F) (R.rel G) := by
  ext c
  by_cases hc : c ∈ R.C
  · rw [R.coeff_rel_of_mem _ hc, coeff_wbr, coeff_wbr]
    exact R.conv_rel (fun b c => ((om R.B b c + pair m' b - pair m c : ℤ) : ℚ))
      (fun b c => ((om R.B' b c + pair (R.wt m') b - pair (R.wt m) c : ℤ) : ℚ))
      (fun b c hb hc => by simp only [R.om_tau hb hc, R.pair_tau _ hb, R.pair_tau _ hc]) hF hG hc
  · rw [R.coeff_rel_of_not_mem _ hc]
    symm
    by_contra h
    exact hc (R.csupp_wbr R.B' _ _ (R.rel_csupp F) (R.rel_csupp G) c h)

/-- `rel` commutes with coefficientwise sums. -/
lemma rel_dsum {X : ℕ → PS n} (hX : ∀ j, DegGe tdeg j (X j)) (hRX : ∀ j, DegGe tdeg j (R.rel (X j))) :
    R.rel (dsum X) = dsum fun j => R.rel (X j) := by
  ext c
  by_cases hc : c ∈ R.C
  · rw [R.coeff_rel_of_mem _ hc, coeff_dsum, coeff_dsum]
    set M := max (tdeg c) (tdeg (R.tau c))
    have h1 : ∑ j ∈ range (tdeg (R.tau c) + 1), coeff (R.tau c) (X j) =
        ∑ j ∈ range (M + 1), coeff (R.tau c) (X j) := by
      refine Finset.sum_subset (range_subset_range.2 (by omega)) fun j hj hj' => ?_
      by_contra hne; have := hX j _ hne; simp only [mem_range] at hj'; omega
    have h2 : ∑ j ∈ range (tdeg c + 1), coeff c (R.rel (X j)) =
        ∑ j ∈ range (M + 1), coeff c (R.rel (X j)) := by
      refine Finset.sum_subset (range_subset_range.2 (by omega)) fun j hj hj' => ?_
      by_contra hne; have := hRX j _ hne; simp only [mem_range] at hj'; omega
    rw [h1, h2]
    exact Finset.sum_congr rfl fun j _ => (R.coeff_rel_of_mem _ hc).symm
  · rw [R.coeff_rel_of_not_mem _ hc, coeff_dsum]
    symm; refine Finset.sum_eq_zero fun j _ => R.coeff_rel_of_not_mem _ hc

lemma wt_zero : R.wt 0 = 0 := by simp [wt]

lemma rel_zero : R.rel (0 : PS n) = 0 := by
  ext a; by_cases ha : a ∈ R.C
  · rw [R.coeff_rel_of_mem _ ha]; simp
  · rw [R.coeff_rel_of_not_mem _ ha]; simp

lemma csupp_ham {h F : PS n} (hh : R.CSupp h) (hF : R.CSupp F) (m : Wt n) : R.CSupp (ham R.B h m F) :=
  R.csupp_wbr R.B 0 m hh hF

lemma rel_ham {h F : PS n} (hh : R.CSupp h) (hF : R.CSupp F) (m : Wt n) :
    R.rel (ham R.B h m F) = ham R.B' (R.rel h) (R.wt m) (R.rel F) := by
  rw [ham_apply, ham_apply, R.rel_wbr 0 m hh hF, R.wt_zero]

lemma coeff_zero_rel (F : PS n) : coeff 0 (R.rel F) = coeff 0 F := by
  rw [R.coeff_rel_of_mem _ R.hC0, R.tau_zero]

lemma rel_opExp_ham {h F : PS n} (h0 : coeff 0 h = 0) (hh : R.CSupp h) (hF : R.CSupp F) (m : Wt n) :
    R.rel (opExp (ham R.B h m) F) = opExp (ham R.B' (R.rel h) (R.wt m)) (R.rel F) := by
  have hpow : ∀ j, (ham R.B' (R.rel h) (R.wt m) ^ j) (R.rel F) = R.rel ((ham R.B h m ^ j) F) ∧
      R.CSupp ((ham R.B h m ^ j) F) := by
    intro j
    induction j with
    | zero => exact ⟨by simp, by simpa using hF⟩
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih.1, pow_succ', Module.End.mul_apply, R.rel_ham hh ih.2]
      exact ⟨rfl, R.csupp_ham hh ih.2 m⟩
  have hr := ham_isRaise R.B (degGe_one_of_coeff_zero h0) m
  have hr' := ham_isRaise R.B' (degGe_one_of_coeff_zero (by rw [R.coeff_zero_rel, h0])) (R.wt m)
  rw [opExp_apply, opExp_apply, R.rel_dsum (fun j => (hr.pow_degGe j F).smul _)]
  · congr 1; ext1 j; rw [R.rel_smul, (hpow j).1]
  · intro j; rw [R.rel_smul, ← (hpow j).1]; exact (hr'.pow_degGe j _).smul _

lemma csupp_pow {F : PS n} (hF : R.CSupp F) (j : ℕ) : R.CSupp (F ^ j) := by
  induction j with
  | zero => intro a ha; classical
            by_contra h; apply ha; rw [pow_zero, coeff_one, if_neg]; rintro rfl; exact h R.hC0
  | succ j ih => rw [pow_succ]; exact R.csupp_mul ih hF

lemma rel_pow {F : PS n} (hF : R.CSupp F) (j : ℕ) : R.rel (F ^ j) = R.rel F ^ j := by
  induction j with
  | zero => simp [R.rel_one]
  | succ j ih => rw [pow_succ, R.rel_mul (R.csupp_pow hF j) hF, ih, pow_succ]

lemma rel_degGe_one {F : PS n} (hF : DegGe tdeg 1 F) : DegGe tdeg 1 (R.rel F) := fun a ha => by
  by_contra hlt
  have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
  subst this; rw [R.coeff_zero_rel] at ha; exact ha (coeff_zero_of_degGe_one hF)

lemma rel_logS {U : PS n} (hU : R.CSupp U) (hU1 : DegGe tdeg 1 (U - 1)) : R.rel (logS U) = logS (R.rel U) := by
  have hU1' : R.CSupp (U - 1) := fun a ha => by
    classical
    by_contra h
    have h0 : a ≠ 0 := fun (e : a = 0) => h (e ▸ R.hC0)
    apply ha
    rw [map_sub, coeff_one, if_neg h0, sub_zero]
    by_contra h2; exact h (hU a h2)
  have hR1 : DegGe tdeg 1 (R.rel U - 1) := by
    rw [← R.rel_one, ← R.rel_sub]; exact R.rel_degGe_one hU1
  rw [SignCoh.logS, SignCoh.logS, R.rel_dsum]
  · congr 1; ext1 j
    split_ifs
    · exact R.rel_zero
    · rw [R.rel_smul, R.rel_pow hU1', R.rel_sub, R.rel_one]
  · intro j; split_ifs
    · exact DegGe.zero
    · exact ((hU1.pow j).smul _).mono (by simp)
  · intro j; split_ifs
    · rw [R.rel_zero]; exact DegGe.zero
    · rw [R.rel_smul, R.rel_pow hU1', R.rel_sub, R.rel_one]
      exact ((hR1.pow j).smul _).mono (by simp)

/-! ### Supports and the group map `ρ` -/

/-- The nonzero part of the cone. -/
def CS : Set (Fin n →₀ ℕ) := {a | a ∈ R.C ∧ a ≠ 0}

/-- The relabeled support set. -/
def pre (T : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) := {a | a ∈ R.C ∧ a ≠ 0 ∧ R.tau a ∈ T}

lemma add_ne_zero' {a b : Fin n →₀ ℕ} (ha : a ≠ 0) : a + b ≠ 0 := fun h => ha (by
  ext i; have := congrArg (· i) h; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega)

lemma addClosed_pre {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) : AddClosed (R.pre T) := fun a b ha hb =>
  ⟨R.hCadd a b ha.1 hb.1, add_ne_zero' ha.2.1, by rw [R.tau_add ha.1 hb.1]; exact hT _ _ ha.2.2 hb.2.2⟩

lemma pre_mono {T T' : Set (Fin n →₀ ℕ)} (h : T ⊆ T') : R.pre T ⊆ R.pre T' :=
  fun a ha => ⟨ha.1, ha.2.1, h ha.2.2⟩

lemma csupp_of_suppIn {T : Set (Fin n →₀ ℕ)} (hTC : T ⊆ R.C) {F : PS n} (hF : SuppIn T F) : R.CSupp F :=
  fun a ha => by
    by_cases h0 : a = 0
    · subst h0; exact R.hC0
    · exact hTC (hF a h0 ha)

lemma suppIn_rel {T : Set (Fin n →₀ ℕ)} {F : PS n} (hF : SuppIn T F) : SuppIn (R.pre T) (R.rel F) :=
  fun a ha hc => by
    by_cases haC : a ∈ R.C
    · rw [R.coeff_rel_of_mem _ haC] at hc
      exact ⟨haC, ha, hF _ (R.tau_ne_zero haC ha) hc⟩
    · exact absurd (R.coeff_rel_of_not_mem _ haC) hc

lemma wt_wt (m : Wt n) : R.wt (R.wt m) = m := by
  rw [wt, wt, mulVec_mulVec, ← transpose_mul, R.hE2, transpose_one, one_mulVec]

variable (hB : IsSkew R.B) (hB' : IsSkew R.B')

/-- The relabeled group element `ρ(x) = exp {Rel(log x), ·}`. -/
noncomputable def rho {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {x : (OpFam n)ˣ} (hx : x ∈ G R.B T hT) :
    (OpFam n)ˣ :=
  expU hB' (R.addClosed_pre hT) (by rw [R.coeff_zero_rel]; exact (log_exists hB hT hx).1)
    (R.suppIn_rel (log_exists hB hT hx).2.1)

lemma rho_val {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {x : (OpFam n)ˣ} (hx : x ∈ G R.B T hT) :
    (R.rho hB hB' hT hx).val = expG R.B' (R.rel (logG R.B x.val)) := rfl

lemma rho_mem {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {x : (OpFam n)ˣ} (hx : x ∈ G R.B T hT) :
    R.rho hB hB' hT hx ∈ G R.B' (R.pre T) (R.addClosed_pre hT) :=
  expU_mem hB' (R.addClosed_pre hT) _ _

lemma logG_rho {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {x : (OpFam n)ˣ} (hx : x ∈ G R.B T hT) :
    logG R.B' (R.rho hB hB' hT hx).val = R.rel (logG R.B x.val) := by
  rw [rho_val]
  exact logG_expG hB' (R.addClosed_pre hT) (by rw [R.coeff_zero_rel]; exact (log_exists hB hT hx).1)
    (R.suppIn_rel (log_exists hB hT hx).2.1)

/-- `ρ(x)` acts on relabeled series as `x` does. -/
lemma rho_apply_rel {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) {x : (OpFam n)ˣ}
    (hx : x ∈ G R.B T hT) (m : Wt n) {F : PS n} (hF : R.CSupp F) :
    (R.rho hB hB' hT hx).val (R.wt m) (R.rel F) = R.rel (x.val m F) := by
  obtain ⟨h0, hs, he⟩ := log_exists hB hT hx
  rw [rho_val]
  conv_rhs => rw [← he]
  exact (R.rel_opExp_ham h0 (R.csupp_of_suppIn hTC hs) hF m).symm

lemma csupp_U {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) {x : (OpFam n)ˣ}
    (hx : x ∈ G R.B T hT) (m : Wt n) {F : PS n} (hF : R.CSupp F) : R.CSupp (x.val m F) := by
  intro c hc
  obtain ⟨b, e, hbe, hb, he⟩ := (show IsGElt _ _ _ from hx).exists_of_coeff m F hc
  rw [← hbe]
  rcases he with he | he
  · rw [he, add_zero]; exact hF b hb
  · exact R.hCadd _ _ (hF b hb) (hTC he)

lemma csupp_one : R.CSupp (1 : PS n) := fun a ha => by
  classical
  by_contra h; apply ha; rw [coeff_one, if_neg]; rintro rfl; exact h R.hC0

lemma rho_U {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) {x : (OpFam n)ˣ}
    (hx : x ∈ G R.B T hT) (m : Wt n) : (R.rho hB hB' hT hx).val (R.wt m) 1 = R.rel (x.val m 1) := by
  have := R.rho_apply_rel hB hB' hT hTC hx m (F := 1) R.csupp_one
  rwa [R.rel_one] at this

lemma rho_mul {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) {x y : (OpFam n)ˣ}
    (hx : x ∈ G R.B T hT) (hy : y ∈ G R.B T hT) :
    R.rho hB hB' hT ((G R.B T hT).mul_mem hx hy) = R.rho hB hB' hT hx * R.rho hB hB' hT hy := by
  apply Units.ext
  refine IsGElt.ext (R.rho_mem hB hB' hT _) ((G _ _ _).mul_mem (R.rho_mem hB hB' hT hx)
    (R.rho_mem hB hB' hT hy)) fun m' => ?_
  obtain ⟨m, rfl⟩ : ∃ m, m' = R.wt m := ⟨R.wt m', (R.wt_wt m').symm⟩
  rw [R.rho_U hB hB' hT hTC _]
  show _ = (R.rho hB hB' hT hx).val (R.wt m) ((R.rho hB hB' hT hy).val (R.wt m) 1)
  rw [R.rho_U hB hB' hT hTC hy, R.rho_apply_rel hB hB' hT hTC hx _ (R.csupp_U hT hTC hy _ R.csupp_one)]
  rfl

lemma rho_mem_sub {T T' : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT' : AddClosed T') {x : (OpFam n)ˣ}
    (hx : x ∈ G R.B T hT) (hx' : x ∈ G R.B T' hT') :
    R.rho hB hB' hT hx ∈ G R.B' (R.pre T') (R.addClosed_pre hT') := by
  have hl := log_exists hB hT' hx'
  exact isGElt_expG R.B' hB' (R.addClosed_pre hT') (by rw [R.coeff_zero_rel]; exact hl.1)
    (R.suppIn_rel hl.2.1)

lemma rho_congr {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {x y : (OpFam n)ˣ} (hx : x ∈ G R.B T hT)
    (hy : y ∈ G R.B T hT) (hxy : x = y) : R.rho hB hB' hT hx = R.rho hB hB' hT hy := by
  subst hxy; rfl

/-! ### Parallelism -/

lemma par_iff_vecMulVec (v a : Fin n →₀ ℕ) : Par v a ↔ vecMulVec (toL a) (toL v) = vecMulVec (toL v) (toL a) := by
  constructor
  · intro h; ext i j; simp only [vecMulVec_apply, toL_apply]; rw [h i j]; ring
  · intro h i j; have := congrFun (congrFun h i) j
    simp only [vecMulVec_apply, toL_apply] at this; linarith

lemma par_tau {v a : Fin n →₀ ℕ} (hv : v ∈ R.C) (ha : a ∈ R.C) : Par (R.tau v) a ↔ Par v (R.tau a) := by
  rw [par_iff_vecMulVec, par_iff_vecMulVec, R.toL_tau hv, R.toL_tau ha]
  have key : ∀ x y : Fin n → ℤ, R.E * vecMulVec x y * R.Eᵀ = vecMulVec (R.E *ᵥ x) (R.E *ᵥ y) := by
    intro x y
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  constructor
  · intro h
    have := congrArg (fun M => R.E * M * R.Eᵀ) h
    simp only [key, mulVec_mulVec, R.hE2, one_mulVec] at this
    exact this
  · intro h
    have := congrArg (fun M => R.E * M * R.Eᵀ) h
    simp only [key, mulVec_mulVec, R.hE2, one_mulVec] at this
    exact this

lemma projR_rel {v : Fin n →₀ ℕ} (hv : v ∈ R.C) (F : PS n) :
    projR (R.tau v) (R.rel F) = R.rel (projR v F) := by
  classical
  ext a
  by_cases ha : a ∈ R.C
  · rw [coeff_projR, R.coeff_rel_of_mem _ ha, R.coeff_rel_of_mem _ ha, coeff_projR, R.par_tau hv ha]
    have h0 : a ≠ 0 ↔ R.tau a ≠ 0 :=
      ⟨R.tau_ne_zero ha, fun h e => h (by rw [e, R.tau_zero])⟩
    simp only [h0]
  · rw [coeff_projR, R.coeff_rel_of_not_mem _ ha, R.coeff_rel_of_not_mem _ ha]; simp

/-! ### Decompositions and `ψ` -/

/-- The functional in the new coordinates. -/
def zpr {Γ : Type*} [AddCommGroup Γ] (z : Fin n → Γ) : Fin n → Γ := fun j => ∑ i, R.E i j • z i

lemma zval_zpr {Γ : Type*} [AddCommGroup Γ] (z : Fin n → Γ) {a : Fin n →₀ ℕ} (ha : a ∈ R.C) :
    zval (R.zpr z) a = zval z (R.tau a) := by
  have h : ∀ i, (((R.tau a) i : ℕ) : ℤ) = ∑ j, R.E i j * a j := by
    intro i
    have := congrFun (R.toL_tau ha) i
    simp only [toL_apply, mulVec, dotProduct] at this
    exact this
  simp only [zval, zpr, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, h i, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← natCast_zsmul, smul_smul, mul_comm]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma zero_not_mem_pre (T : Set (Fin n →₀ ℕ)) : (0 : Fin n →₀ ℕ) ∉ R.pre T := fun h => h.2.1 rfl

lemma zeroPart_rho {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    (z : Fin n → Γ) {x : (OpFam n)ˣ} (hx : x ∈ G R.B T hT) :
    R.rho hB hB' hT (G_mono _ hT (fun a ha => ha.1) (zeroPart_mem hT hT0 hB z hx)) =
      zeroPart R.B' (R.pre T) (R.addClosed_pre hT) (R.zpr z) (R.rho hB hB' hT hx) := by
  obtain ⟨h0, xp, hxp, xm, hxm, e⟩ := isZeroPart_zeroPart hT hT0 hB z hx
  have hxpT : xp ∈ G R.B T hT := G_mono _ hT (fun a ha => ha.1) hxp
  have hx0T : zeroPart R.B T hT z x ∈ G R.B T hT := G_mono _ hT (fun a ha => ha.1) h0
  have hxmT : xm ∈ G R.B T hT := G_mono _ hT (fun a ha => ha.1) hxm
  have hdec : R.rho hB hB' hT hx = R.rho hB hB' hT hxpT * R.rho hB hB' hT hx0T * R.rho hB hB' hT hxmT := by
    rw [R.rho_congr hB hB' hT hx ((G _ _ _).mul_mem ((G _ _ _).mul_mem hxpT hx0T) hxmT) e,
      R.rho_mul hB hB' hT hTC ((G _ _ _).mul_mem hxpT hx0T) hxmT, R.rho_mul hB hB' hT hTC hxpT hx0T]
  symm
  refine zeroPart_eq (R.addClosed_pre hT) (R.zero_not_mem_pre T) (R.zpr z) ⟨?_, _, ?_, _, ?_, hdec⟩
  · exact G_mono (R.addClosed_pre (hT.zero z)) ((R.addClosed_pre hT).zero (R.zpr z))
      (fun a ha => ⟨⟨ha.1, ha.2.1, ha.2.2.1⟩, by rw [R.zval_zpr z ha.1]; exact ha.2.2.2⟩)
      (R.rho_mem_sub hB hB' hT (hT.zero z) hx0T h0)
  · exact G_mono (R.addClosed_pre (hT.pos z)) ((R.addClosed_pre hT).pos (R.zpr z))
      (fun a ha => ⟨⟨ha.1, ha.2.1, ha.2.2.1⟩, by rw [R.zval_zpr z ha.1]; exact ha.2.2.2⟩)
      (R.rho_mem_sub hB hB' hT (hT.pos z) hxpT hxp)
  · exact G_mono (R.addClosed_pre (hT.neg z)) ((R.addClosed_pre hT).neg (R.zpr z))
      (fun a ha => ⟨⟨ha.1, ha.2.1, ha.2.2.1⟩, by rw [R.zval_zpr z ha.1]; exact ha.2.2.2⟩)
      (R.rho_mem_sub hB hB' hT (hT.neg z) hxmT hxm)

lemma parT_rho {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) {y : (OpFam n)ˣ}
    (hy : y ∈ G R.B T hT) {v : Fin n →₀ ℕ} (hv : v ∈ R.C) (m : Wt n) :
    parT (R.tau v) (R.rho hB hB' hT hy).val (R.wt m) = R.rel (parT v y.val m) := by
  have hU1 : DegGe tdeg 1 (y.val m 1 - 1) := by
    simpa using ((show IsGElt _ _ _ from hy).unip m 0 1 (DegGe.of_zero 1)).neg
  rw [parT, parT, R.rho_U hB hB' hT hTC hy, ← R.rel_logS (R.csupp_U hT hTC hy m R.csupp_one) hU1,
    R.projR_rel hv]

lemma tau_mem_ray {T : Set (Fin n →₀ ℕ)} {v : Fin n →₀ ℕ} (hv : v ∈ R.C) :
    R.pre (raySet T v) ⊆ raySet (R.pre T) (R.tau v) :=
  fun a ha => ⟨⟨ha.1, ha.2.1, ha.2.2.1⟩, ha.2.1, (R.par_tau hv ha.1).2 ha.2.2.2.2⟩

/-- **`ψ` commutes with relabeling.** -/
lemma psiR_rho {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    {y : (OpFam n)ˣ} (hy : y ∈ G R.B T hT) {v : Fin n →₀ ℕ} (hvC : v ∈ R.C) (hv : v ≠ 0) :
    R.rho hB hB' hT (G_mono _ hT (fun a ha => ha.1) (psiR_spec hT hT0 hB hv hy).1) =
      psiR R.B' (R.pre T) (R.addClosed_pre hT) (R.tau v) (R.rho hB hB' hT hy) := by
  have hpsiT : psiR R.B T hT v y ∈ G R.B T hT := G_mono _ hT (fun a ha => ha.1) (psiR_spec hT hT0 hB hv hy).1
  have hτv : R.tau v ≠ 0 := R.tau_ne_zero hvC hv
  refine psiR_eq_of (R.addClosed_pre hT) (R.zero_not_mem_pre T) hB' hτv (R.rho_mem hB hB' hT hy)
    (G_mono _ _ (R.tau_mem_ray hvC) (R.rho_mem_sub hB hB' hT (hT.ray v) hpsiT (psiR_spec hT hT0 hB hv hy).1))
    fun m' => ?_
  obtain ⟨m, rfl⟩ : ∃ m, m' = R.wt m := ⟨R.wt m', (R.wt_wt m').symm⟩
  have hg0 : zeroPart R.B T hT (zfun R.B v) y ∈ G R.B T hT :=
    G_mono _ hT (fun a ha => ha.1) (zeroPart_mem hT hT0 hB _ hy)
  rw [R.parT_rho hB hB' hT hTC hpsiT hvC, (psiR_spec hT hT0 hB hv hy).2, ← R.parT_rho hB hB' hT hTC hg0 hvC,
    R.zeroPart_rho hB hB' hT hTC hT0 (zfun R.B v) hy,
    zeroPart_congr_z hB' (R.addClosed_pre hT) (R.zero_not_mem_pre T) (z₂ := zfun R.B' (R.tau v))
      (fun a ha => by
        rw [R.zval_zpr _ ha.1, zval_zfun, zval_zfun, ← R.om_tau (R.tau_mem ha.1) hvC, R.tau_tau ha.1])
      (R.rho_mem hB hB' hT hy)]

lemma thetaR_rho {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    {y : (OpFam n)ˣ} (hy : y ∈ G R.B T hT) {v : Fin n →₀ ℕ} (hvC : v ∈ R.C) (hv : v ≠ 0) :
    thetaR R.B' (R.pre T) (R.addClosed_pre hT) (R.tau v) (R.rho hB hB' hT hy) = R.rel (thetaR R.B T hT v y) := by
  rw [thetaR, ← R.psiR_rho hB hB' hT hTC hT0 hy hvC hv, R.logG_rho]; rfl

/-- **The diagonal data commute with relabeling.** -/
theorem ThetaD_rho {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hTC : T ⊆ R.C) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    {y : (OpFam n)ˣ} (hy : y ∈ G R.B T hT) {a : Fin n →₀ ℕ} (haC : a ∈ R.C) :
    coeff a (ThetaD R.B' (R.pre T) (R.addClosed_pre hT) (R.rho hB hB' hT hy)) =
      coeff (R.tau a) (ThetaD R.B T hT y) := by
  rw [coeff_ThetaD, coeff_ThetaD]
  by_cases ha : a = 0
  · subst ha; rw [R.tau_zero, if_pos rfl, if_pos rfl]
  · have hτa : R.tau a ≠ 0 := R.tau_ne_zero haC ha
    rw [if_neg ha, if_neg hτa]
    have := R.thetaR_rho hB hB' hT hTC hT0 hy (R.tau_mem haC) hτa
    rw [R.tau_tau haC] at this
    rw [this, R.coeff_rel_of_mem _ haC]

end RelData

end QuiverMutation.SignCoh
