import QuiverMutation.BBH.CompBasic

/-!
# BBH Theorem 4.2 c) for `C < 4`

For `C < 4`, `V(C)` is the disjoint union of the bounded part `B = V(C) ∩ (−2, 2)³` and the four
unbounded parts `U₊₊₊, U₊₋₋, U₋₊₋, U₋₋₊` (entries of absolute value `> 2` with the indicated signs).

* `Upp_preconnected` — `U₊₊₊` is connected (slice branches joined by the curve `(s(t), s(t), t)`,
  `s(t)² = (t² − C)/(t − 2)`, `t > 2`); the other three are its images under sign changes.
* `Bpart_preconnected` — `B` is connected for `0 ≤ C < 4` (ellipse slices joined by
  `(s(t), s(t), t)`, `s(t)² = (C − t²)/(2 − t)`, `|t| ≤ √C`); `B = ∅` for `C < 0`.
* `card_components_lt4` — `V(C)` has `5` connected components for `0 ≤ C < 4` and `4` for `C < 0`.
* `compact_components_lt4` — for `0 ≤ C < 4` the only compact component is `B`; for `C < 0` none.
-/

namespace QuiverMutation.BBH

open Set

variable {C : ℝ}

/-- The bounded part `B`. -/
def Bpart (C : ℝ) : Set R3 := {p | p ∈ VC C ∧ |p.1| < 2 ∧ |p.2.1| < 2 ∧ |p.2.2| < 2}
/-- `U₊₊₊`. -/
def Upp (C : ℝ) : Set R3 := {p | p ∈ VC C ∧ 2 < p.1 ∧ 2 < p.2.1 ∧ 2 < p.2.2}
/-- `U₊₋₋`. -/
def Upm (C : ℝ) : Set R3 := {p | p ∈ VC C ∧ 2 < p.1 ∧ p.2.1 < -2 ∧ p.2.2 < -2}
/-- `U₋₊₋`. -/
def Ump (C : ℝ) : Set R3 := {p | p ∈ VC C ∧ p.1 < -2 ∧ 2 < p.2.1 ∧ p.2.2 < -2}
/-- `U₋₋₊`. -/
def Umm (C : ℝ) : Set R3 := {p | p ∈ VC C ∧ p.1 < -2 ∧ p.2.1 < -2 ∧ 2 < p.2.2}

lemma Upm_eq : Upm C = sgA '' Upp C := by
  ext p; simp only [Upm, Upp, mem_setOf_eq, mem_image, VC]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨sgA p, ⟨by rw [fM_sgA]; exact h0, by simp [sgA]; linarith, by simp [sgA]; linarith,
      by simp [sgA]; linarith⟩, sgA_sgA p⟩
  · rintro ⟨q, ⟨h0, h1, h2, h3⟩, rfl⟩
    exact ⟨by rw [fM_sgA]; exact h0, by simp [sgA]; linarith, by simp [sgA]; linarith,
      by simp [sgA]; linarith⟩

lemma Ump_eq : Ump C = sgB '' Upp C := by
  ext p; simp only [Ump, Upp, mem_setOf_eq, mem_image, VC]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨sgB p, ⟨by rw [fM_sgB]; exact h0, by simp [sgB]; linarith, by simp [sgB]; linarith,
      by simp [sgB]; linarith⟩, sgB_sgB p⟩
  · rintro ⟨q, ⟨h0, h1, h2, h3⟩, rfl⟩
    exact ⟨by rw [fM_sgB]; exact h0, by simp [sgB]; linarith, by simp [sgB]; linarith,
      by simp [sgB]; linarith⟩

lemma Umm_eq : Umm C = sgC '' Upp C := by
  ext p; simp only [Umm, Upp, mem_setOf_eq, mem_image, VC]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨sgC p, ⟨by rw [fM_sgC]; exact h0, by simp [sgC]; linarith, by simp [sgC]; linarith,
      by simp [sgC]; linarith⟩, sgC_sgC p⟩
  · rintro ⟨q, ⟨h0, h1, h2, h3⟩, rfl⟩
    exact ⟨by rw [fM_sgC]; exact h0, by simp [sgC]; linarith, by simp [sgC]; linarith,
      by simp [sgC]; linarith⟩

/-! ### `U₊₊₊` is connected -/

/-- `s(t) = √((t² − C)/(t − 2))`. -/
noncomputable def sU (C t : ℝ) : ℝ := Real.sqrt ((t ^ 2 - C) / (t - 2))

/-- The curve `(s(t), s(t), t)`. -/
noncomputable def gU (C t : ℝ) : R3 := (sU C t, sU C t, t)

lemma gU_mem (hC : C < 4) {t : ℝ} (ht : 2 < t) : gU C t ∈ Upp C := by
  have ht2 : 0 < t - 2 := by linarith
  have hnum : 0 < t ^ 2 - C := by nlinarith
  have hs2 : sU C t ^ 2 = (t ^ 2 - C) / (t - 2) := Real.sq_sqrt (div_pos hnum ht2).le
  have hs : 2 < sU C t := by
    have : 4 < sU C t ^ 2 := by
      rw [hs2, lt_div_iff₀ ht2]; nlinarith [sq_nonneg (t - 2)]
    have h0 : 0 ≤ sU C t := Real.sqrt_nonneg _
    nlinarith
  refine ⟨?_, hs, hs, ht⟩
  simp only [VC, mem_setOf_eq, gU, fM_mk]
  have : sU C t ^ 2 * (t - 2) = t ^ 2 - C := by rw [hs2]; field_simp
  nlinarith

lemma gU_continuousOn : ContinuousOn (gU C) (Ioi 2) := by
  unfold gU sU
  apply ContinuousOn.prodMk
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => by simp only [mem_Ioi] at ht; linarith)).sqrt
  apply ContinuousOn.prodMk
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => by simp only [mem_Ioi] at ht; linarith)).sqrt
  · exact continuousOn_id

lemma gU_slice (hC : C < 4) {t : ℝ} (ht : 2 < t) : gU C t ∈ emb t '' Apos C t := by
  have h := gU_mem hC ht
  refine ⟨(sU C t, sU C t), ⟨emb_mem_VC.1 h.1, ?_, ?_⟩, rfl⟩
  · have := h.2.1; simp only [gU] at this ⊢; linarith
  · have := h.2.1; simp only [gU] at this ⊢; linarith

lemma branch_sub_Upp (hC : C < 4) {z : ℝ} (hz : 2 < z) : emb z '' Apos C z ⊆ Upp C := by
  rintro _ ⟨q, ⟨hq, h1, h2⟩, rfl⟩
  have hV : emb z q ∈ VC C := emb_mem_VC.2 hq
  rcases dichotomy_lt4 hC hV with h | h
  · simp only [emb] at h; have := h.2.2; rw [abs_lt] at this; linarith [this.2]
  · simp only [emb] at h
    refine ⟨hV, ?_, ?_, hz⟩ <;> simp only [emb]
    · rw [abs_of_pos h1] at h; exact h.1
    · rw [abs_of_pos h2] at h; exact h.2.1

lemma Upp_preconnected (hC : C < 4) : IsPreconnected (Upp C) := by
  have hcurve : IsPreconnected (gU C '' Ioi 2) := isPreconnected_Ioi.image _ gU_continuousOn
  have hcsub : gU C '' Ioi 2 ⊆ Upp C := by rintro _ ⟨t, ht, rfl⟩; exact gU_mem hC ht
  apply isPreconnected_of_forall (gU C 3)
  intro y hy
  have hz : 2 < y.2.2 := hy.2.2.2
  have hzC : C < y.2.2 ^ 2 := by nlinarith
  refine ⟨gU C '' Ioi 2 ∪ emb y.2.2 '' Apos C y.2.2, union_subset hcsub (branch_sub_Upp hC hz),
    Or.inl ⟨3, by norm_num, rfl⟩, Or.inr ⟨(y.1, y.2.1), ⟨emb_mem_VC.1 hy.1, by linarith [hy.2.1],
      by linarith [hy.2.2.1]⟩, rfl⟩, ?_⟩
  exact union_preconnected hcurve (emb_image_preconnected _ (branch_preconnected hz hzC))
    ⟨y.2.2, hz, rfl⟩ (gU_slice hC hz)

lemma Upp_nonempty (hC : C < 4) : (Upp C).Nonempty := ⟨_, gU_mem hC (by norm_num : (2 : ℝ) < 3)⟩

/-! ### `B` is connected -/

/-- `s(t) = √((C − t²)/(2 − t))`. -/
noncomputable def sB (C t : ℝ) : ℝ := Real.sqrt ((C - t ^ 2) / (2 - t))

/-- The curve `(s(t), s(t), t)`. -/
noncomputable def gB (C t : ℝ) : R3 := (sB C t, sB C t, t)

lemma sqrt_lt_two (hC : C < 4) : Real.sqrt C < 2 := by
  rcases le_or_gt C 0 with h | h
  · rw [Real.sqrt_eq_zero'.2 h]; norm_num
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt h.le hC

lemma gB_mem (h0 : 0 ≤ C) (hC : C < 4) {t : ℝ} (ht : t ∈ Icc (-Real.sqrt C) (Real.sqrt C)) :
    gB C t ∈ Bpart C := by
  have hsq := sqrt_lt_two hC
  have hsC := Real.sq_sqrt h0
  have ht2 : 0 < 2 - t := by linarith [ht.2]
  have hnum : 0 ≤ C - t ^ 2 := by nlinarith [ht.1, ht.2, Real.sqrt_nonneg C]
  have hs2 : sB C t ^ 2 = (C - t ^ 2) / (2 - t) := Real.sq_sqrt (div_nonneg hnum ht2.le)
  have hs0 : 0 ≤ sB C t := Real.sqrt_nonneg _
  have hs : sB C t < 2 := by
    have : sB C t ^ 2 < 4 := by
      rw [hs2, div_lt_iff₀ ht2]; nlinarith [sq_nonneg (t - 2)]
    nlinarith
  refine ⟨?_, by simp only [gB]; rw [abs_of_nonneg hs0]; exact hs,
    by simp only [gB]; rw [abs_of_nonneg hs0]; exact hs, ?_⟩
  · simp only [VC, mem_setOf_eq, gB, fM_mk]
    have : sB C t ^ 2 * (2 - t) = C - t ^ 2 := by rw [hs2]; field_simp
    nlinarith
  · simp only [gB]; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]

lemma gB_continuousOn (hC : C < 4) : ContinuousOn (gB C) (Icc (-Real.sqrt C) (Real.sqrt C)) := by
  have hsq := sqrt_lt_two hC
  unfold gB sB
  apply ContinuousOn.prodMk
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => by simp only [mem_Icc] at ht; linarith [ht.2])).sqrt
  apply ContinuousOn.prodMk
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => by simp only [mem_Icc] at ht; linarith [ht.2])).sqrt
  · exact continuousOn_id

lemma ellipse_sub_B (hC : C < 4) {z : ℝ} (hz : |z| < 2) : emb z '' VS C z ⊆ Bpart C := by
  rintro _ ⟨q, hq, rfl⟩
  have hV : emb z q ∈ VC C := emb_mem_VC.2 hq
  rcases dichotomy_lt4 hC hV with h | h
  · exact ⟨hV, h⟩
  · simp only [emb] at h; linarith [h.2.2]

lemma Bpart_preconnected (h0 : 0 ≤ C) (hC : C < 4) : IsPreconnected (Bpart C) := by
  have hcurve : IsPreconnected (gB C '' Icc (-Real.sqrt C) (Real.sqrt C)) :=
    isPreconnected_Icc.image _ (gB_continuousOn hC)
  have hcsub : gB C '' Icc (-Real.sqrt C) (Real.sqrt C) ⊆ Bpart C := by
    rintro _ ⟨t, ht, rfl⟩; exact gB_mem h0 hC ht
  have h00 : (0 : ℝ) ∈ Icc (-Real.sqrt C) (Real.sqrt C) :=
    ⟨by linarith [Real.sqrt_nonneg C], Real.sqrt_nonneg C⟩
  apply isPreconnected_of_forall (gB C 0)
  intro y hy
  have hz : |y.2.2| < 2 := hy.2.2.2
  -- `y.2.2² ≤ C`
  have hzC : y.2.2 ∈ Icc (-Real.sqrt C) (Real.sqrt C) := by
    have hlow := slice_lower hz (y.1, y.2.1)
    have hVy : (y.1, y.2.1) ∈ VS C y.2.2 := emb_mem_VC.1 hy.1
    simp only [VS, mem_setOf_eq] at hVy
    rw [hVy] at hlow
    have : y.2.2 ^ 2 ≤ C := by
      have : 0 ≤ (1 - |y.2.2| / 2) * (y.1 ^ 2 + y.2.1 ^ 2) := mul_nonneg (by linarith) (by positivity)
      linarith
    rw [mem_Icc, ← abs_le]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
  have hgz : gB C y.2.2 ∈ emb y.2.2 '' VS C y.2.2 :=
    ⟨(sB C y.2.2, sB C y.2.2), emb_mem_VC.1 (gB_mem h0 hC hzC).1, rfl⟩
  refine ⟨gB C '' Icc (-Real.sqrt C) (Real.sqrt C) ∪ emb y.2.2 '' VS C y.2.2,
    union_subset hcsub (ellipse_sub_B hC hz), Or.inl ⟨0, h00, rfl⟩,
    Or.inr (mem_emb_slice hy.1), ?_⟩
  exact union_preconnected hcurve (emb_image_preconnected _ (ellipse_preconnected hz C))
    ⟨y.2.2, hzC, rfl⟩ hgz

lemma Bpart_nonempty (h0 : 0 ≤ C) (hC : C < 4) : (Bpart C).Nonempty :=
  ⟨_, gB_mem h0 hC ⟨by linarith [Real.sqrt_nonneg C], Real.sqrt_nonneg C⟩⟩

lemma Bpart_empty (hC : C < 0) : Bpart C = ∅ := by
  ext p
  simp only [Bpart, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
  intro hV _ _ hz
  have hlow := slice_lower hz (p.1, p.2.1)
  have hVy : (p.1, p.2.1) ∈ VS C p.2.2 := emb_mem_VC.1 hV
  simp only [VS, mem_setOf_eq] at hVy
  rw [hVy] at hlow
  have : 0 ≤ (1 - |p.2.2| / 2) * (p.1 ^ 2 + p.2.1 ^ 2) := mul_nonneg (by linarith) (by positivity)
  nlinarith [sq_nonneg p.2.2]

/-! ### The label map and the count -/

/-- Membership in the five parts. -/
lemma parts_lt4 (hC : C < 4) {p : R3} (hp : p ∈ VC C) :
    p ∈ Bpart C ∨ p ∈ Upp C ∨ p ∈ Upm C ∨ p ∈ Ump C ∨ p ∈ Umm C := by
  rcases dichotomy_lt4 hC hp with h | h
  · exact Or.inl ⟨hp, h⟩
  · have hpos := xyz_pos hC.le hp ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    obtain ⟨x, y, z⟩ := p
    obtain ⟨hx, hy, hz⟩ := h
    simp only at hx hy hz hpos
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hx; linarith) with hx0 | hx0 <;>
    rcases lt_or_gt_of_ne (show y ≠ 0 by rintro rfl; simp at hy; linarith) with hy0 | hy0 <;>
    rcases lt_or_gt_of_ne (show z ≠ 0 by rintro rfl; simp at hz; linarith) with hz0 | hz0
    · exfalso; have : x * y * z < 0 := by
        have : 0 < x * y := mul_pos_of_neg_of_neg hx0 hy0
        nlinarith
      linarith
    · right; right; right; right
      rw [abs_of_neg hx0] at hx; rw [abs_of_neg hy0] at hy; rw [abs_of_pos hz0] at hz
      exact ⟨hp, by linarith, by linarith, hz⟩
    · right; right; right; left
      rw [abs_of_neg hx0] at hx; rw [abs_of_pos hy0] at hy; rw [abs_of_neg hz0] at hz
      exact ⟨hp, by linarith, hy, by linarith⟩
    · exfalso; have : x * y * z < 0 := by
        have : x * y < 0 := mul_neg_of_neg_of_pos hx0 hy0
        nlinarith
      linarith
    · right; right; left
      rw [abs_of_pos hx0] at hx; rw [abs_of_neg hy0] at hy; rw [abs_of_neg hz0] at hz
      exact ⟨hp, hx, by linarith, by linarith⟩
    · exfalso; have : x * y * z < 0 := by
        have : x * y < 0 := mul_neg_of_pos_of_neg hx0 hy0
        nlinarith
      linarith
    · exfalso; have : x * y * z < 0 := by
        have : 0 < x * y := mul_pos hx0 hy0
        nlinarith
      linarith
    · right; left
      rw [abs_of_pos hx0] at hx; rw [abs_of_pos hy0] at hy; rw [abs_of_pos hz0] at hz
      exact ⟨hp, hx, hy, hz⟩

/-- The five parts. -/
def piece5 (C : ℝ) : Fin 5 → Set R3 := ![Bpart C, Upp C, Upm C, Ump C, Umm C]

/-- The five open sets cutting out the parts from `V(C)`. -/
def open5 : Fin 5 → Set R3 :=
  ![{p | |p.1| < 2 ∧ |p.2.1| < 2 ∧ |p.2.2| < 2}, {p | 2 < p.1 ∧ 2 < p.2.1 ∧ 2 < p.2.2},
    {p | 2 < p.1 ∧ p.2.1 < -2 ∧ p.2.2 < -2}, {p | p.1 < -2 ∧ 2 < p.2.1 ∧ p.2.2 < -2},
    {p | p.1 < -2 ∧ p.2.1 < -2 ∧ 2 < p.2.2}]

lemma piece5_eq (C : ℝ) (i : Fin 5) : piece5 C i = VC C ∩ open5 i := by
  fin_cases i <;> ext p <;> simp [piece5, open5, Bpart, Upp, Upm, Ump, Umm] <;> tauto

lemma isOpen_open5 (i : Fin 5) : IsOpen (open5 i) := by
  fin_cases i <;> simp only [open5, setOf_and] <;> simp <;>
    (repeat' apply IsOpen.inter) <;> apply isOpen_lt <;> fun_prop

lemma piece5_unique {p : R3} {i j : Fin 5} (hi : p ∈ piece5 C i) (hj : p ∈ piece5 C j) : i = j := by
  fin_cases i <;> fin_cases j <;>
    simp [piece5, Bpart, Upp, Upm, Ump, Umm, abs_lt] at hi hj ⊢ <;> linarith

lemma piece5_exists (hC : C < 4) {p : R3} (hp : p ∈ VC C) : ∃ i, p ∈ piece5 C i := by
  rcases parts_lt4 hC hp with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

/-- The label of a point of `V(C)`, `C < 4`: the part containing it. -/
noncomputable def lab5 (hC : C < 4) (p : VC C) : Fin 5 := Classical.choose (piece5_exists hC p.2)

lemma lab5_iff (hC : C < 4) (p : VC C) (i : Fin 5) : lab5 hC p = i ↔ (p : R3) ∈ piece5 C i := by
  have hs := Classical.choose_spec (piece5_exists hC p.2)
  constructor
  · rintro rfl; exact hs
  · intro h; exact piece5_unique hs h

lemma lab5_fibre (hC : C < 4) (i : Fin 5) :
    lab5 hC ⁻¹' {i} = {p : VC C | (p : R3) ∈ piece5 C i} := by
  ext p; simp [lab5_iff]

lemma continuous_lab5 (hC : C < 4) : Continuous (lab5 hC) := by
  apply continuous_discrete_rng.2
  intro i
  rw [lab5_fibre]
  have : {p : VC C | (p : R3) ∈ piece5 C i} = Subtype.val ⁻¹' open5 i := by
    ext p; simp only [mem_setOf_eq, mem_preimage, piece5_eq, mem_inter_iff, p.2, true_and]
  rw [this]; exact (isOpen_open5 i).preimage continuous_subtype_val

lemma piece5_preconnected (h0 : 0 ≤ C) (hC : C < 4) (i : Fin 5) : IsPreconnected (piece5 C i) := by
  fin_cases i
  · exact Bpart_preconnected h0 hC
  · exact Upp_preconnected hC
  · show IsPreconnected (Upm C); rw [Upm_eq]
    exact (Upp_preconnected hC).image _ continuous_sgA.continuousOn
  · show IsPreconnected (Ump C); rw [Ump_eq]
    exact (Upp_preconnected hC).image _ continuous_sgB.continuousOn
  · show IsPreconnected (Umm C); rw [Umm_eq]
    exact (Upp_preconnected hC).image _ continuous_sgC.continuousOn

lemma piece5_sub (i : Fin 5) : piece5 C i ⊆ VC C := by
  rw [piece5_eq]; exact inter_subset_left

lemma piece5_nonempty (h0 : 0 ≤ C) (hC : C < 4) (i : Fin 5) : (piece5 C i).Nonempty := by
  fin_cases i
  · exact Bpart_nonempty h0 hC
  · exact Upp_nonempty hC
  · show (Upm C).Nonempty; rw [Upm_eq]; exact (Upp_nonempty hC).image _
  · show (Ump C).Nonempty; rw [Ump_eq]; exact (Upp_nonempty hC).image _
  · show (Umm C).Nonempty; rw [Umm_eq]; exact (Upp_nonempty hC).image _

/-- **`V(C)` has five connected components for `0 ≤ C < 4`.** -/
theorem card_components_0_4 (h0 : 0 ≤ C) (hC : C < 4) :
    Nat.card (ConnectedComponents (VC C)) = 5 := by
  rw [card_components_of_label (lab5 hC) (continuous_lab5 hC) ?_ ?_, Fintype.card_fin]
  · intro i
    obtain ⟨p, hp⟩ := piece5_nonempty h0 hC i
    exact ⟨⟨p, piece5_sub i hp⟩, (lab5_iff hC _ i).2 hp⟩
  · intro i
    rw [lab5_fibre]
    exact isPreconnected_subtype_of (piece5_sub i) (piece5_preconnected h0 hC i)

/-- The labels for `C < 0` (no bounded part). -/
noncomputable def lab4 (hC : C < 0) (p : VC C) : Fin 4 :=
  Fin.pred (lab5 (by linarith : C < 4) p) (by
    intro h
    have := (lab5_iff (by linarith : C < 4) p 0).1 h
    rw [show piece5 C 0 = Bpart C from rfl, Bpart_empty hC] at this
    exact this)

lemma lab4_iff (hC : C < 0) (p : VC C) (i : Fin 4) :
    lab4 hC p = i ↔ (p : R3) ∈ piece5 C i.succ := by
  rw [← lab5_iff (by linarith : C < 4)]
  simp only [lab4]
  constructor
  · intro h; rw [← h, Fin.succ_pred]
  · intro h; simp [h]

/-- **`V(C)` has four connected components for `C < 0`.** -/
theorem card_components_lt0 (hC : C < 0) : Nat.card (ConnectedComponents (VC C)) = 4 := by
  have hC4 : C < 4 := by linarith
  have hc : Continuous (lab4 hC) := by
    apply continuous_discrete_rng.2
    intro i
    have : lab4 hC ⁻¹' {i} = Subtype.val ⁻¹' open5 i.succ := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, lab4_iff, piece5_eq, mem_inter_iff, p.2, true_and]
    rw [this]; exact (isOpen_open5 _).preimage continuous_subtype_val
  rw [card_components_of_label (lab4 hC) hc ?_ ?_, Fintype.card_fin]
  · intro i
    have hne : (piece5 C i.succ).Nonempty := by
      have : i.succ ≠ 0 := Fin.succ_ne_zero i
      fin_cases i
      · exact Upp_nonempty hC4
      · show (Upm C).Nonempty; rw [Upm_eq]; exact (Upp_nonempty hC4).image _
      · show (Ump C).Nonempty; rw [Ump_eq]; exact (Upp_nonempty hC4).image _
      · show (Umm C).Nonempty; rw [Umm_eq]; exact (Upp_nonempty hC4).image _
    obtain ⟨p, hp⟩ := hne
    exact ⟨⟨p, piece5_sub _ hp⟩, (lab4_iff hC _ i).2 hp⟩
  · intro i
    have : lab4 hC ⁻¹' {i} = {p : VC C | (p : R3) ∈ piece5 C i.succ} := by
      ext p; simp [lab4_iff]
    rw [this]
    apply isPreconnected_subtype_of (piece5_sub _)
    fin_cases i
    · exact Upp_preconnected hC4
    · show IsPreconnected (Upm C); rw [Upm_eq]
      exact (Upp_preconnected hC4).image _ continuous_sgA.continuousOn
    · show IsPreconnected (Ump C); rw [Ump_eq]
      exact (Upp_preconnected hC4).image _ continuous_sgB.continuousOn
    · show IsPreconnected (Umm C); rw [Umm_eq]
      exact (Upp_preconnected hC4).image _ continuous_sgC.continuousOn

/-! ### Compact components for `C < 4` -/

lemma connectedComponentIn_Bpart (hC : C < 4) {p : R3} (hp : p ∈ Bpart C) :
    connectedComponentIn (VC C) p = Bpart C := by
  have h0 : 0 ≤ C := by
    by_contra h; push Not at h; rw [Bpart_empty h] at hp; exact hp
  apply subset_antisymm _ ((Bpart_preconnected h0 hC).subset_connectedComponentIn hp
    (fun q hq => hq.1))
  intro q hq
  have hK := isPreconnected_connectedComponentIn (F := VC C) (x := p)
  have hKV : connectedComponentIn (VC C) p ⊆ VC C := connectedComponentIn_subset _ _
  have hU : IsOpen {r : R3 | |r.1| < 2} := isOpen_lt (continuous_abs.comp continuous_fst)
    continuous_const
  have hW : IsOpen {r : R3 | 2 < |r.1|} := isOpen_lt continuous_const
    (continuous_abs.comp continuous_fst)
  have hcov : connectedComponentIn (VC C) p ⊆ {r | |r.1| < 2} ∪ {r | 2 < |r.1|} := by
    intro r hr
    rcases dichotomy_lt4 hC (hKV hr) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hqV := hKV hq
  rcases dichotomy_lt4 hC hqV with h | h
  · exact ⟨hqV, h⟩
  · exfalso
    obtain ⟨r, -, hr1, hr2⟩ := hK _ _ hU hW hcov ⟨p, mem_connectedComponentIn hp.1, hp.2.1⟩
      ⟨q, hq, h.1⟩
    simp only [mem_setOf_eq] at hr1 hr2; linarith

lemma isCompact_Bpart (hC : C < 4) : IsCompact (Bpart C) := by
  have : Bpart C = VC C ∩ Metric.closedBall 0 2 := by
    ext p
    simp only [Bpart, mem_setOf_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨hV, h1, h2, h3⟩
      refine ⟨hV, ?_⟩
      obtain ⟨x, y, z⟩ := p
      simp only [Prod.norm_def, Real.norm_eq_abs] at h1 h2 h3 ⊢
      exact max_le h1.le (max_le h2.le h3.le)
    · rintro ⟨hV, hn⟩
      have e1 : |p.1| ≤ ‖p‖ := by
        obtain ⟨x, y, z⟩ := p; simp only [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      rcases dichotomy_lt4 hC hV with h | h
      · exact ⟨hV, h⟩
      · linarith [h.1]
  rw [this]
  exact (isCompact_closedBall 0 2).inter_left (isClosed_VC C)

/-- **Compact components for `C < 4`.** The connected component of `p ∈ V(C)` is compact iff `p ∈ B`;
`B` is a connected component, non-empty iff `C ≥ 0`. -/
theorem compact_components_lt4 (hC : C < 4) :
    (∀ p ∈ VC C, IsCompact (connectedComponentIn (VC C) p) ↔ p ∈ Bpart C) ∧
    (∀ p ∈ Bpart C, connectedComponentIn (VC C) p = Bpart C) ∧
    ((Bpart C).Nonempty ↔ 0 ≤ C) := by
  refine ⟨fun p hp => ⟨fun hK => ?_, fun hB => ?_⟩, fun p hp => connectedComponentIn_Bpart hC hp,
    ⟨fun ⟨p, hp⟩ => ?_, fun h0 => Bpart_nonempty h0 hC⟩⟩
  · have hcube := (bbh_thm_4_2d_compact C).1 p hp hK p (mem_connectedComponentIn hp)
    rcases dichotomy_lt4 hC hp with h | h
    · exact ⟨hp, h⟩
    · linarith [h.1, hcube.1]
  · rw [connectedComponentIn_Bpart hC hB]; exact isCompact_Bpart hC
  · by_contra h; push Not at h; rw [Bpart_empty h] at hp; exact hp

end QuiverMutation.BBH
