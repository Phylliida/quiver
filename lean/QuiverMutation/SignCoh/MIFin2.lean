import QuiverMutation.SignCoh.MIFin

/-!
# Mutation invariance, C3: cone finiteness (sc/MI.md §C3, sc/MI-LEAN.md §4)

`p⁺(a) = Σ_{i≠k} [B_ki]_+ a_i`, `p⁻(a) = Σ_{i≠k} [-B_ki]_+ a_i` (so `α(a) = ω(e_k,a) = p⁺(a) - p⁻(a)`),
`coneP = {a ∈ Sk : a_k ≤ p⁺(a)}`, `coneM = {a ∈ Sk : a_k ≤ p⁻(a)}`. Main results: `Ab ∈ G B coneM`,
`As ∈ G B coneP` (level induction in log coordinates; `Ad_Ψ` multiplies a class by `(1+u)^α`).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n}

/-! ### `p⁺`, `p⁻`, cones -/

/-- `p⁺(a) = Σ_{i≠k} [B_ki]_+ a_i`. -/
def pp (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) : ℤ := ∑ i, (if i = k then 0 else pos (B k i)) * a i

/-- `p⁻(a) = Σ_{i≠k} [-B_ki]_+ a_i`. -/
def pm (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) : ℤ := ∑ i, (if i = k then 0 else pos (-B k i)) * a i

lemma pp_add (B : Mat n) (k : Fin n) (a b : Fin n →₀ ℕ) : pp B k (a + b) = pp B k a + pp B k b := by
  simp only [pp, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]

lemma pm_add (B : Mat n) (k : Fin n) (a b : Fin n →₀ ℕ) : pm B k (a + b) = pm B k a + pm B k b := by
  simp only [pm, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]

lemma pos_nonneg' (x : ℤ) : 0 ≤ pos x := le_max_right _ _

lemma pp_nonneg (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) : 0 ≤ pp B k a :=
  sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> simp [pos_nonneg']) (by positivity)

lemma pm_nonneg (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) : 0 ≤ pm B k a :=
  sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> simp [pos_nonneg']) (by positivity)

lemma om_eb (k : Fin n) (a : Fin n →₀ ℕ) : om B (eb k) a = ∑ j, B k j * a j := by
  simp only [om, eb, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma om_eb_eq (hB : IsSkew B) (k : Fin n) (a : Fin n →₀ ℕ) : om B (eb k) a = pp B k a - pm B k a := by
  have hkk : B k k = 0 := by have := hB k k; omega
  rw [om_eb, pp, pm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · subst h; simp [hkk]
  · rw [← sub_mul]; congr 1; simp only [pos]; omega

/-- Subtracting a multiple of `e_k` does not change `p⁺`, `p⁻`, `lev`, `α`. -/
lemma sub_single_apply_ne {k i : Fin n} (h : i ≠ k) (a : Fin n →₀ ℕ) (j : ℕ) :
    (a - Finsupp.single k j) i = a i := by
  simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm h]

lemma pp_sub_single (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) (j : ℕ) :
    pp B k (a - Finsupp.single k j) = pp B k a := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp
  · rw [sub_single_apply_ne h]

lemma pm_sub_single (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) (j : ℕ) :
    pm B k (a - Finsupp.single k j) = pm B k a := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp
  · rw [sub_single_apply_ne h]

lemma lev_sub_single (k : Fin n) (a : Fin n →₀ ℕ) (j : ℕ) : lev k (a - Finsupp.single k j) = lev k a := by
  rw [lev_apply, lev_apply]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp
  · rw [sub_single_apply_ne h]

lemma om_sub_single (hB : IsSkew B) (k : Fin n) (a : Fin n →₀ ℕ) (j : ℕ) :
    om B (eb k) (a - Finsupp.single k j) = om B (eb k) a := by
  rw [om_eb_eq hB, om_eb_eq hB, pp_sub_single, pm_sub_single]

lemma sk_sub_single {k : Fin n} {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (j : ℕ) : a - Finsupp.single k j ∈ Sk k := by
  have hlev := lev_sub_single k a j
  have h1 := one_le_lev ha
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, map_zero] at hlev; omega
  · have := (lev_eq_zero_iff k).2 h; omega

lemma sub_single_k (k : Fin n) (a : Fin n →₀ ℕ) (j : ℕ) : (a - Finsupp.single k j) k = a k - j := by
  simp [Finsupp.tsub_apply]

/-- `coneP = {a ∈ Sk : a_k ≤ p⁺(a)}`. -/
def coneP (B : Mat n) (k : Fin n) : Set (Fin n →₀ ℕ) := {a | a ∈ Sk k ∧ (a k : ℤ) ≤ pp B k a}

/-- `coneM = {a ∈ Sk : a_k ≤ p⁻(a)}`. -/
def coneM (B : Mat n) (k : Fin n) : Set (Fin n →₀ ℕ) := {a | a ∈ Sk k ∧ (a k : ℤ) ≤ pm B k a}

lemma AddClosed.coneP (B : Mat n) (k : Fin n) : AddClosed (coneP B k) := fun a b ha hb =>
  ⟨AddClosed.sk k a b ha.1 hb.1, by
    rw [pp_add]; simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; linarith [ha.2, hb.2]⟩

lemma AddClosed.coneM (B : Mat n) (k : Fin n) : AddClosed (coneM B k) := fun a b ha hb =>
  ⟨AddClosed.sk k a b ha.1 hb.1, by
    rw [pm_add]; simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; linarith [ha.2, hb.2]⟩

lemma coneP_sub_sk {k : Fin n} : coneP B k ⊆ Sk k := fun _ ha => ha.1
lemma coneM_sub_sk {k : Fin n} : coneM B k ⊆ Sk k := fun _ ha => ha.1
lemma zero_not_mem_coneP {k : Fin n} : (0 : Fin n →₀ ℕ) ∉ coneP B k := fun h => zero_not_mem_sk k h.1
lemma zero_not_mem_coneM {k : Fin n} : (0 : Fin n →₀ ℕ) ∉ coneM B k := fun h => zero_not_mem_sk k h.1

/-! ### Sums over antidiagonals with the second component on the `e_k`-ray -/

lemma sum_antidiagonal_ray (k : Fin n) (b : Fin n →₀ ℕ) (F : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℚ)
    (hF : ∀ p ∈ antidiagonal b, p.2 ≠ Finsupp.single k (p.2 k) → F p = 0) :
    ∑ p ∈ antidiagonal b, F p = ∑ i ∈ range (b k + 1), F (b - Finsupp.single k i, Finsupp.single k i) := by
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => (b - Finsupp.single k i, Finsupp.single k i)) ?_ ?_ ?_ ?_
  · intro i hi _
    rw [mem_antidiagonal]
    refine tsub_add_cancel_of_le ?_
    rw [Finsupp.single_le_iff]; exact Nat.lt_succ_iff.1 (mem_range.1 hi)
  · intro i _ _ j _ _ h
    have := congrArg (fun p => p.2 k) h
    simpa using this
  · intro p hp hne
    have h2 : p.2 = Finsupp.single k (p.2 k) := by
      by_contra h; exact hne (hF p hp h)
    have hle : p.2 ≤ b := by rw [← mem_antidiagonal.1 hp]; exact le_add_self
    have h1 : p.1 = b - p.2 := by rw [← mem_antidiagonal.1 hp, add_tsub_cancel_right]
    have hpe : (b - Finsupp.single k (p.2 k), Finsupp.single k (p.2 k)) = p := by
      rw [← h2, ← h1]
    exact ⟨p.2 k, mem_range.2 (Nat.lt_succ_of_le (hle k)), by rw [hpe]; exact hne, hpe⟩
  · intro i _ _; rfl

/-! ### `Ψ_0` and `(Ψ⁻¹)_0` on classes -/

variable (hB : IsSkew B) (k : Fin n)

include hB in
lemma coeff_PsiK_zero (F : PS n) (b : Fin n →₀ ℕ) {c : ℕ} (hc : om B (eb k) b = c) :
    coeff b ((PsiK hB k).val 0 F) =
      ∑ i ∈ range (b k + 1), coeff (b - Finsupp.single k i) F * (c.choose i : ℚ) := by
  have hΨ : IsGElt B _ (PsiK hB k).val := PsiK_mem_ray hB k
  rw [hΨ.coeff_apply, sum_antidiagonal_ray k b]
  · refine sum_congr rfl fun i hi => ?_
    have hm : (0 + bsh B (b - Finsupp.single k i)) k = (c : ℤ) := by
      rw [zero_add, bsh_apply_k, om_sub_single hB, hc]
    rw [U_PsiK_nat hB k _ hm, coeff_one_add_pow]
    simp
  · intro p _ hp
    by_cases h0 : p.2 = 0
    · exact absurd (by rw [h0]; simp) hp
    have hs := hΨ.supp (0 + bsh B p.1) p.2 h0
    by_contra hne
    have hmem := hs (right_ne_zero_of_mul hne)
    exact hp ((par_eb_iff k _).1 hmem.2.2)

include hB in
lemma coeff_PsiK_inv_zero (F : PS n) (b : Fin n →₀ ℕ) {c : ℕ} (hc : -om B (eb k) b = c) :
    coeff b (((PsiK hB k)⁻¹).val 0 F) =
      ∑ i ∈ range (b k + 1), coeff (b - Finsupp.single k i) F * (c.choose i : ℚ) := by
  have hΨ : IsGElt B _ ((PsiK hB k)⁻¹).val := PsiK_inv_mem_ray hB k
  rw [hΨ.coeff_apply, sum_antidiagonal_ray k b]
  · refine sum_congr rfl fun i hi => ?_
    have hm : -(0 + bsh B (b - Finsupp.single k i)) k = (c : ℤ) := by
      rw [zero_add, bsh_apply_k, om_sub_single hB, hc]
    rw [U_PsiK_inv hB k _ hm, coeff_one_add_pow]
    simp
  · intro p _ hp
    by_cases h0 : p.2 = 0
    · exact absurd (by rw [h0]; simp) hp
    have hs := hΨ.supp (0 + bsh B p.1) p.2 h0
    by_contra hne
    have hmem := hs (right_ne_zero_of_mul hne)
    exact hp ((par_eb_iff k _).1 hmem.2.2)

/-! ### Level truncation and the ThetaD formula for top-level coefficients -/

/-- A unit of `G B S` is `expU` of its logarithm. -/
lemma eq_expU_logG {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) {x : (OpFam n)ˣ} (hx : x ∈ G B S hS) :
    x = expU hB hS (log_exists hB hS hx).1 (log_exists hB hS hx).2.1 :=
  Units.ext (log_exists hB hS hx).2.2.symm

include hB in
/-- Membership from the support of the logarithm. -/
lemma mem_of_logG_supp {S T : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hT : AddClosed T) {x : (OpFam n)ˣ}
    (hx : x ∈ G B S hS) (hT' : SuppIn T (logG B x.val)) : x ∈ G B T hT := by
  rw [eq_expU_logG hB hS hx]
  exact expU_mem hB hT (log_exists hB hS hx).1 hT'

lemma one_le_lev_sk : ∀ a ∈ Sk k, 1 ≤ lev k a := fun _ ha => one_le_lev ha

open Classical in
include hB in
/-- If the logarithm of `x ∈ G B Sk` is supported in `T` below level `L`, then at level `L`, outside `T`, its
coefficients are the diagonal ψ-data `ThetaD` of `x`. -/
theorem logG_coeff_eq_thetaD {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    (hTsk : T ⊆ Sk k) {x : (OpFam n)ˣ} (hx : x ∈ G B (Sk k) (AddClosed.sk k)) {L : ℕ} (hL : 1 ≤ L)
    (hlow : ∀ a, lev k a < L → coeff a (logG B x.val) ≠ 0 → a ∈ T) {a : Fin n →₀ ℕ} (ha : lev k a = L)
    (haT : a ∉ T) : coeff a (logG B x.val) = coeff a (ThetaD B (Sk k) (AddClosed.sk k) x) := by
  obtain ⟨hX0, hXs, hXe⟩ := log_exists hB (AddClosed.sk k) hx
  set X := logG B x.val with hXdef
  set h := restr {b | lev k b < L} X with hhdef
  have ch : ∀ b, coeff b h = if lev k b < L then coeff b X else 0 := fun b => by
    rw [hhdef, coeff_restr]; by_cases hl : lev k b < L <;> simp [hl]
  have h0 : coeff 0 h = 0 := by rw [ch]; split_ifs <;> simp [hX0]
  have hhT : SuppIn T h := fun b hb hc => by
    rw [ch] at hc; split_ifs at hc with hl
    · exact hlow b hl hc
    · exact absurd rfl hc
  have hhS : SuppIn (Sk k) h := fun b hb hc => hTsk (hhT b hb hc)
  set δ := X - h with hδdef
  have cδ : ∀ b, coeff b δ = if lev k b < L then 0 else coeff b X := fun b => by
    rw [hδdef, map_sub, ch]; split_ifs <;> simp
  have δ0 : coeff 0 δ = 0 := by rw [cδ]; split_ifs <;> simp [hX0]
  have hδ : SuppIn (Sk k) δ := fun b hb hc => by
    rw [cδ] at hc; split_ifs at hc
    · exact absurd rfl hc
    · exact hXs b hb hc
  have hhδ : h + δ = X := by rw [hδdef]; abel
  have hx0 : coeff 0 (h + δ) = 0 := by rw [hhδ]; exact hX0
  have hxs : SuppIn (Sk k) (h + δ) := by rw [hhδ]; exact hXs
  have hδd : DegGe (lev k) L δ := fun b hb => by
    rw [cδ] at hb; split_ifs at hb with hl
    · exact absurd rfl hb
    · omega
  obtain ⟨hc, hkap⟩ := kap_expU_inv_mul (AddClosed.sk k) hB (one_le_lev_sk k) h0 hhS δ0 hδ hx0 hxs hL hδd
  have hxe : expU hB (AddClosed.sk k) hx0 hxs = x := Units.ext (by
    rw [expU_val]; simp only [hhδ]; exact hXe)
  have hg := expU_mem hB (AddClosed.sk k) h0 hhS
  have hp := thetaD_perturb (AddClosed.sk k) (zero_not_mem_sk k) hB (one_le_lev_sk k) hL hg hc a ha.le
  rw [mul_inv_cancel_left, hkap, hxe, coeff_hpart, if_pos ha] at hp
  have hgT : expU hB (AddClosed.sk k) h0 hhS ∈ G B T hT := expU_mem hB hT h0 hhT
  have ha0 : a ≠ 0 := fun h' => by rw [h', map_zero] at ha; omega
  have hz : coeff a (ThetaD B (Sk k) (AddClosed.sk k) (expU hB (AddClosed.sk k) h0 hhS)) = 0 := by
    rw [← ThetaD_mono (AddClosed.sk k) (zero_not_mem_sk k) hB hT hT0 hTsk hgT]
    by_contra hne
    exact haT ((ThetaD_supp hT hT0 hB hgT).1 a ha0 hne)
  rw [hp, hz, zero_add, cδ, if_neg (by omega)]

/-! ### The diagonal data of `csd` -/

lemma coeff_csdTheta_eq_zero {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hak : a k ≠ 0) : coeff a (csdTheta n) = 0 := by
  rw [csdTheta, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [coeff_dilogH, if_neg]
  rintro ⟨h1, h2⟩
  by_cases hik : i = k
  · subst hik; exact ha.2 ((par_eb_iff i a).2 h1)
  · apply hak; rw [h1]; simp [Finsupp.single_apply, hik]

include hB in
lemma coeff_thetaD_csd_eq_zero {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hak : a k ≠ 0) :
    coeff a (ThetaD B (Sall n) AddClosed.sall (csd hB)) = 0 := by
  rw [csd_thetaD]; exact coeff_csdTheta_eq_zero k ha hak

/-! ### Class steps: `Ψ_0` raises the `k`-coordinate bound by `α` -/

include hB in
lemma PsiK_class_zero {F : PS n} {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hP : a ∉ coneP B k) {c : ℕ}
    (hc : om B (eb k) a = c)
    (hF : ∀ i, i ≤ a k → a - Finsupp.single k i ∉ coneM B k → coeff (a - Finsupp.single k i) F = 0) :
    coeff a ((PsiK hB k).val 0 F) = 0 := by
  rw [coeff_PsiK_zero hB k F a hc]
  refine sum_eq_zero fun i hi => ?_
  have hik : i ≤ a k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  by_cases hic : c < i
  · rw [Nat.choose_eq_zero_of_lt hic]; simp
  · rw [hF i hik ?_, zero_mul]
    rintro ⟨_, hm⟩
    have hak : ¬ ((a k : ℤ) ≤ pp B k a) := fun h => hP ⟨ha, h⟩
    rw [sub_single_k, pm_sub_single, Nat.cast_sub hik] at hm
    have := om_eb_eq hB k a
    omega

include hB in
lemma PsiKinv_class_zero {F : PS n} {a : Fin n →₀ ℕ} (ha : a ∈ Sk k) (hM : a ∉ coneM B k) {c : ℕ}
    (hc : -om B (eb k) a = c)
    (hF : ∀ i, i ≤ a k → a - Finsupp.single k i ∉ coneP B k → coeff (a - Finsupp.single k i) F = 0) :
    coeff a (((PsiK hB k)⁻¹).val 0 F) = 0 := by
  rw [coeff_PsiK_inv_zero hB k F a hc]
  refine sum_eq_zero fun i hi => ?_
  have hik : i ≤ a k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  by_cases hic : c < i
  · rw [Nat.choose_eq_zero_of_lt hic]; simp
  · rw [hF i hik ?_, zero_mul]
    rintro ⟨_, hm⟩
    have hak : ¬ ((a k : ℤ) ≤ pm B k a) := fun h => hM ⟨ha, h⟩
    rw [sub_single_k, pp_sub_single, Nat.cast_sub hik] at hm
    have := om_eb_eq hB k a
    omega

/-! ### C3 -/

lemma PsiK_mem_sall : PsiK hB k ∈ G B (Sall n) AddClosed.sall :=
  G_mono _ _ (fun _ ha => ha.1) (PsiK_mem_ray hB k)

lemma logG_As : logG B (As hB k).val = (PsiK hB k).val 0 (logG B (Ab hB k).val) := by
  have e : As hB k = PsiK hB k * Ab hB k * (PsiK hB k)⁻¹ := by rw [As, Ab]; group
  rw [e]
  exact logG_conj AddClosed.sall hB (PsiK_mem_sall hB k) (G_mono _ _ (sk_sub_sall k) (Ab_mem hB k))

lemma logG_Ab : logG B (Ab hB k).val = ((PsiK hB k)⁻¹).val 0 (logG B (As hB k).val) := by
  have e : Ab hB k = (PsiK hB k)⁻¹ * As hB k * (PsiK hB k)⁻¹⁻¹ := by rw [As, Ab]; group
  rw [e]
  exact logG_conj AddClosed.sall hB ((G B _ _).inv_mem (PsiK_mem_sall hB k))
    (G_mono _ _ (sk_sub_sall k) (As_mem hB k))

lemma ne_zero_of_lev {a : Fin n →₀ ℕ} {L : ℕ} (ha : lev k a = L) (hL : 1 ≤ L) : a ≠ 0 := fun h => by
  rw [h, map_zero] at ha; omega

lemma k_pos_of_not_cone {a : Fin n →₀ ℕ} {p : ℤ} (hp : 0 ≤ p) (h : ¬ ((a k : ℤ) ≤ p)) : a k ≠ 0 := by
  intro h0; rw [h0] at h; exact h (by simpa using hp)

/-- **C3** (levelwise statement). -/
theorem cone_supp_lt (L : ℕ) : ∀ a, lev k a < L →
    (coeff a (logG B (Ab hB k).val) ≠ 0 → a ∈ coneM B k) ∧
      (coeff a (logG B (As hB k).val) ≠ 0 → a ∈ coneP B k) := by
  have sA := (log_exists hB (AddClosed.sk k) (Ab_mem hB k)).2.1
  have sS := (log_exists hB (AddClosed.sk k) (As_mem hB k)).2.1
  have zA := (log_exists hB (AddClosed.sk k) (Ab_mem hB k)).1
  have zS := (log_exists hB (AddClosed.sk k) (As_mem hB k)).1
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
    have hi : ∀ b, lev k b = L → 0 ≤ om B (eb k) b → coeff b (logG B (Ab hB k).val) ≠ 0 →
        b ∈ coneM B k := by
      intro b hbL hbα hne
      by_contra hbM
      have hbS : b ∈ Sk k := sA b (ne_zero_of_lev k hbL hL1) hne
      have hbk : b k ≠ 0 := k_pos_of_not_cone k (pm_nonneg B k b) (fun h => hbM ⟨hbS, h⟩)
      rw [logG_coeff_eq_thetaD hB k (AddClosed.coneM B k) zero_not_mem_coneM coneM_sub_sk (Ab_mem hB k)
        hL1 (fun c hc => (ih c hc).1) hbL hbM, ThetaD_Ab hB k hbS hbα,
        coeff_thetaD_csd_eq_zero hB k hbS hbk] at hne
      exact hne rfl
    have hii : ∀ b, lev k b = L → om B (eb k) b ≤ 0 → coeff b (logG B (As hB k).val) ≠ 0 →
        b ∈ coneP B k := by
      intro b hbL hbα hne
      by_contra hbP
      have hbS : b ∈ Sk k := sS b (ne_zero_of_lev k hbL hL1) hne
      have hbk : b k ≠ 0 := k_pos_of_not_cone k (pp_nonneg B k b) (fun h => hbP ⟨hbS, h⟩)
      rw [logG_coeff_eq_thetaD hB k (AddClosed.coneP B k) zero_not_mem_coneP coneP_sub_sk (As_mem hB k)
        hL1 (fun c hc => (ih c hc).2) hbL hbP, ThetaD_As hB k hbS hbα,
        coeff_thetaD_csd_eq_zero hB k hbS hbk] at hne
      exact hne rfl
    have ha0 := ne_zero_of_lev k hL hL1
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · rcases le_or_gt 0 (om B (eb k) a) with hα | hα
      · exact hi a hL hα hne
      by_contra haM
      have haS : a ∈ Sk k := sA a ha0 hne
      rw [logG_Ab] at hne
      refine hne (PsiKinv_class_zero hB k haS haM (c := (-om B (eb k) a).toNat) (by omega) fun i _ hiP => ?_)
      by_contra hne'
      exact hiP (hii _ (by rw [lev_sub_single, hL]) (by rw [om_sub_single hB]; omega) hne')
    · rcases le_or_gt (om B (eb k) a) 0 with hα | hα
      · exact hii a hL hα hne
      by_contra haP
      have haS : a ∈ Sk k := sS a ha0 hne
      rw [logG_As] at hne
      refine hne (PsiK_class_zero hB k haS haP (c := (om B (eb k) a).toNat) (by omega) fun i _ hiM => ?_)
      by_contra hne'
      exact hiM (hi _ (by rw [lev_sub_single, hL]) (by rw [om_sub_single hB]; omega) hne')

/-- **C3**: `log A` is supported in `coneM`. -/
theorem logG_Ab_supp : SuppIn (coneM B k) (logG B (Ab hB k).val) := fun a _ h =>
  (cone_supp_lt hB k (lev k a + 1) a (Nat.lt_succ_self _)).1 h

/-- **C3**: `log A_s` is supported in `coneP`. -/
theorem logG_As_supp : SuppIn (coneP B k) (logG B (As hB k).val) := fun a _ h =>
  (cone_supp_lt hB k (lev k a + 1) a (Nat.lt_succ_self _)).2 h

theorem Ab_mem_coneM : Ab hB k ∈ G B (coneM B k) (AddClosed.coneM B k) :=
  mem_of_logG_supp hB (AddClosed.sk k) (AddClosed.coneM B k) (Ab_mem hB k) (logG_Ab_supp hB k)

theorem As_mem_coneP : As hB k ∈ G B (coneP B k) (AddClosed.coneP B k) :=
  mem_of_logG_supp hB (AddClosed.sk k) (AddClosed.coneP B k) (As_mem hB k) (logG_As_supp hB k)

end QuiverMutation.SignCoh
