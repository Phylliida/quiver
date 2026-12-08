import QuiverMutation.BBH.CompGreater4

/-!
# BBH Theorem 4.2 c) for `C = 4`

* `B4o_preconnected` — the bounded smooth part `B° = (V(4) ∩ [−2, 2]³) ∖ {singular points}` is
  connected; `U4pp_preconnected` — `U°₊₊₊ = (V(4) ∩ [2, ∞)³) ∖ {(2,2,2)}` is connected (slice branches,
  the curve `Δ(t) = (√(2+t), √(2+t), t)` and its rotations).
* `VC4_preconnected` — `V(4)` is connected (the pieces are joined through the singular points).
* `card_components_VCs4` — `V(4)_smooth` has five connected components.
* `no_compact_components_4` — no connected component of `V(4)` or of `V(4)_smooth` is compact.
-/

namespace QuiverMutation.BBH

open Set

/-- `B°`. -/
def B4o : Set R3 := {p | p ∈ VCs 4 ∧ |p.1| ≤ 2 ∧ |p.2.1| ≤ 2 ∧ |p.2.2| ≤ 2}
/-- `U°₊₊₊`. -/
def U4pp : Set R3 := {p | p ∈ VCs 4 ∧ 2 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 2 ≤ p.2.2}

/-- The curve `Δ(t) = (√(2 + t), √(2 + t), t)` on `V(4)`. -/
noncomputable def D4 (t : ℝ) : R3 := (Real.sqrt (2 + t), Real.sqrt (2 + t), t)

lemma continuous_D4 : Continuous D4 := by unfold D4; fun_prop

lemma D4_mem_VC {t : ℝ} (ht : -2 ≤ t) : D4 t ∈ VC 4 := by
  have h := Real.sq_sqrt (show 0 ≤ 2 + t by linarith)
  simp only [VC, mem_setOf_eq, D4, fM_mk]
  nlinarith

lemma all_two_sing {p : R3} (hp : p ∈ VC 4) (h : |p.1| = 2 ∧ |p.2.1| = 2 ∧ |p.2.2| = 2) :
    p ∈ singSet := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := h
  simp only at hx hy hz
  simp only [VC, mem_setOf_eq, fM_mk] at hp
  simp only [singSet, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 hx with rfl | rfl <;>
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 hy with rfl | rfl <;>
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 hz with rfl | rfl <;>
    first | (norm_num at hp; done) | norm_num

lemma not_sing_of_lt {p : R3} (h : |p.1| < 2 ∨ |p.2.1| < 2 ∨ |p.2.2| < 2) : p ∉ singSet := by
  intro hs; have := mem_singSet_abs hs; rcases h with h | h | h <;> linarith [this.1, this.2.1, this.2.2]

lemma not_sing_of_gt {p : R3} (h : 2 < |p.1| ∨ 2 < |p.2.1| ∨ 2 < |p.2.2|) : p ∉ singSet :=
  not_mem_singSet_of h

/-! ### `B°` is connected -/

lemma small_mem_B4o {p : R3} (hp : p ∈ VC 4) (h : |p.1| < 2 ∨ |p.2.1| < 2 ∨ |p.2.2| < 2) :
    p ∈ B4o := by
  refine ⟨⟨hp, not_sing_of_lt h⟩, ?_⟩
  rcases dichotomy_eq4 hp with h' | h'
  · exact h'
  · exfalso; rcases h with h | h | h <;> linarith [h'.1, h'.2.1, h'.2.2]

lemma B4o_small {p : R3} (hp : p ∈ B4o) : |p.1| < 2 ∨ |p.2.1| < 2 ∨ |p.2.2| < 2 := by
  by_contra h
  push Not at h
  exact hp.1.2 (all_two_sing hp.1.1 ⟨le_antisymm hp.2.1 h.1, le_antisymm hp.2.2.1 h.2.1,
    le_antisymm hp.2.2.2 h.2.2⟩)

lemma B4o_preconnected : IsPreconnected B4o := by
  apply isPreconnected_of_forall (bpt 4)
  intro p hp
  obtain ⟨T, hT, hTc, hpT, hbT, hTs⟩ := connect_small (le_refl 4) hp.1.1 (B4o_small hp)
  exact ⟨T, fun q hq => small_mem_B4o (hT hq) (hTs q hq), hbT, hpT, hTc⟩

/-! ### `U°₊₊₊` is connected -/

lemma D4_mem_U {t : ℝ} (ht : 2 < t) : D4 t ∈ U4pp := by
  have hs : 2 < Real.sqrt (2 + t) := by
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (2 + t) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  refine ⟨⟨D4_mem_VC (by linarith), not_sing_of_gt (Or.inr (Or.inr ?_))⟩, hs.le, hs.le, ht.le⟩
  simp only [D4]; rw [abs_of_pos (by linarith)]; exact ht

lemma D4_slice {t : ℝ} (ht : 2 < t) : D4 t ∈ emb t '' Apos 4 t := by
  have h := D4_mem_U ht
  refine ⟨(Real.sqrt (2 + t), Real.sqrt (2 + t)), ⟨emb_mem_VC.1 h.1.1, ?_, ?_⟩, rfl⟩
  · have := h.2.1; simp only [D4] at this ⊢; linarith
  · have := h.2.1; simp only [D4] at this ⊢; linarith

lemma slice4_sub_U {z : ℝ} (hz : 2 < z) : emb z '' Apos 4 z ⊆ U4pp := by
  rintro _ ⟨q, ⟨hq, h1, h2⟩, rfl⟩
  have hV : emb z q ∈ VC 4 := emb_mem_VC.2 hq
  rcases dichotomy_eq4 hV with h | h
  · simp only [emb] at h; have := h.2.2; rw [abs_le] at this; linarith [this.2]
  · simp only [emb] at h
    refine ⟨⟨hV, not_sing_of_gt (Or.inr (Or.inr ?_))⟩, ?_, ?_, hz.le⟩ <;> simp only [emb]
    · rw [abs_of_pos (by linarith)]; exact hz
    · rw [abs_of_pos h1] at h; exact h.1
    · rw [abs_of_pos h2] at h; exact h.2.1

lemma U4pp_rot3 {p : R3} (hp : p ∈ U4pp) : rot3 p ∈ U4pp := by
  obtain ⟨⟨hV, hs⟩, h1, h2, h3⟩ := hp
  refine ⟨⟨by simp only [VC, mem_setOf_eq] at hV ⊢; rw [fM_rot3, hV], fun h => hs ?_⟩, h2, h3, h1⟩
  have := rot3i_singSet h; simpa using this

lemma U4pp_rot3i {p : R3} (hp : p ∈ U4pp) : rot3i p ∈ U4pp := by
  obtain ⟨⟨hV, hs⟩, h1, h2, h3⟩ := hp
  refine ⟨⟨by simp only [VC, mem_setOf_eq] at hV ⊢; rw [fM_rot3i, hV], fun h => hs ?_⟩, h3, h1, h2⟩
  have := rot3_singSet h; simpa using this

/-- The connected base for `U°₊₊₊`. -/
def baseU : Set R3 :=
  emb 3 '' Apos 4 3 ∪ D4 '' Ioi 2 ∪ rot3 '' (D4 '' Ioi 2) ∪ rot3i '' (D4 '' Ioi 2)

lemma baseU_sub : baseU ⊆ U4pp := by
  rintro p (((h | ⟨t, ht, rfl⟩) | ⟨_, ⟨t, ht, rfl⟩, rfl⟩) | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
  · exact slice4_sub_U (by norm_num) h
  · exact D4_mem_U ht
  · exact U4pp_rot3 (D4_mem_U ht)
  · exact U4pp_rot3i (D4_mem_U ht)

lemma baseU_preconnected : IsPreconnected baseU := by
  have hs : IsPreconnected (emb 3 '' Apos 4 3) :=
    emb_image_preconnected 3 (branch_preconnected (by norm_num) (by norm_num))
  have hc : IsPreconnected (D4 '' Ioi 2) := isPreconnected_Ioi.image _ continuous_D4.continuousOn
  have e7 : Real.sqrt (2 + 7) = 3 := by
    rw [show (2 : ℝ) + 7 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : D4 3 ∈ emb 3 '' Apos 4 3 := D4_slice (by norm_num)
  have h2 : rot3 (D4 7) ∈ emb 3 '' Apos 4 3 := by
    refine ⟨(3, 7), ⟨by simp [VS, fz]; norm_num, by norm_num, by norm_num⟩, ?_⟩
    simp [emb, rot3, D4, e7]
  have h3 : rot3i (D4 7) ∈ emb 3 '' Apos 4 3 := by
    refine ⟨(7, 3), ⟨by simp [VS, fz]; norm_num, by norm_num, by norm_num⟩, ?_⟩
    simp [emb, rot3i, D4, e7]
  have u1 := union_preconnected hs hc h1 ⟨3, by norm_num, rfl⟩
  have u2 := union_preconnected u1 (hc.image _ continuous_rot3.continuousOn) (Or.inl h2)
    ⟨D4 7, ⟨7, by norm_num, rfl⟩, rfl⟩
  exact union_preconnected u2 (hc.image _ continuous_rot3i.continuousOn) (Or.inl (Or.inl h3))
    ⟨D4 7, ⟨7, by norm_num, rfl⟩, rfl⟩

lemma U4pp_preconnected : IsPreconnected U4pp := by
  apply isPreconnected_of_forall (D4 3)
  have hb3 : D4 3 ∈ baseU := Or.inl (Or.inl (Or.inr ⟨3, by norm_num, rfl⟩))
  intro p hp
  obtain ⟨⟨hV, hs⟩, h1, h2, h3⟩ := hp
  rcases eq_or_lt_of_le h3 with h3 | h3
  · -- `z = 2`: then `x > 2` or `y > 2`
    have hxy : 2 < p.1 ∨ 2 < p.2.1 := by
      by_contra h; push Not at h
      exact hs (all_two_sing hV ⟨by rw [abs_of_pos (by linarith)]; linarith,
        by rw [abs_of_pos (by linarith)]; linarith, by rw [← h3]; norm_num⟩)
    rcases hxy with hx | hy
    · have hq : rot3 p ∈ VC 4 := by simp only [VC, mem_setOf_eq] at hV ⊢; rw [fM_rot3, hV]
      have hsl : rot3 p ∈ emb p.1 '' Apos 4 p.1 :=
        ⟨(p.2.1, p.2.2), ⟨emb_mem_VC.1 hq, by linarith, by linarith⟩, rfl⟩
      refine ⟨rot3i '' (emb p.1 '' Apos 4 p.1) ∪ baseU, union_subset ?_ baseU_sub,
        Or.inr hb3, Or.inl ⟨rot3 p, hsl, rot3i_rot3 p⟩, ?_⟩
      · rintro _ ⟨r, hr, rfl⟩; exact U4pp_rot3i (slice4_sub_U hx hr)
      · exact union_preconnected ((emb_image_preconnected _
          (branch_preconnected hx (by nlinarith))).image _ continuous_rot3i.continuousOn)
          baseU_preconnected ⟨D4 p.1, D4_slice hx, rfl⟩ (Or.inr ⟨D4 p.1, ⟨p.1, hx, rfl⟩, rfl⟩)
    · have hq : rot3i p ∈ VC 4 := by simp only [VC, mem_setOf_eq] at hV ⊢; rw [fM_rot3i, hV]
      have hsl : rot3i p ∈ emb p.2.1 '' Apos 4 p.2.1 :=
        ⟨(p.2.2, p.1), ⟨emb_mem_VC.1 hq, by linarith, by linarith⟩, rfl⟩
      refine ⟨rot3 '' (emb p.2.1 '' Apos 4 p.2.1) ∪ baseU, union_subset ?_ baseU_sub,
        Or.inr hb3, Or.inl ⟨rot3i p, hsl, rot3_rot3i p⟩, ?_⟩
      · rintro _ ⟨r, hr, rfl⟩; exact U4pp_rot3 (slice4_sub_U hy hr)
      · exact union_preconnected ((emb_image_preconnected _
          (branch_preconnected hy (by nlinarith))).image _ continuous_rot3.continuousOn)
          baseU_preconnected ⟨D4 p.2.1, D4_slice hy, rfl⟩
          (Or.inl (Or.inr ⟨D4 p.2.1, ⟨p.2.1, hy, rfl⟩, rfl⟩))
  · have hsl : p ∈ emb p.2.2 '' Apos 4 p.2.2 :=
      ⟨(p.1, p.2.1), ⟨emb_mem_VC.1 hV, by linarith, by linarith⟩, rfl⟩
    refine ⟨emb p.2.2 '' Apos 4 p.2.2 ∪ baseU, union_subset (slice4_sub_U h3) baseU_sub,
      Or.inr hb3, Or.inl hsl, ?_⟩
    exact union_preconnected (emb_image_preconnected _ (branch_preconnected h3 (by nlinarith)))
      baseU_preconnected (D4_slice h3) (Or.inl (Or.inl (Or.inr ⟨p.2.2, h3, rfl⟩)))

/-! ### Sign images -/

lemma sg_VCs {g : R3 → R3} (hf : ∀ p, fM (g p) = fM p) (hs : ∀ p ∈ singSet, g p ∈ singSet)
    (hinv : ∀ p, g (g p) = p) {p : R3} (hp : p ∈ VCs 4) : g p ∈ VCs 4 :=
  ⟨by simp only [VC, mem_setOf_eq] at hp ⊢; rw [hf]; exact hp.1,
    fun h => hp.2 (by have := hs _ h; rwa [hinv] at this)⟩

lemma B4o_sg {g : R3 → R3} (hf : ∀ p, fM (g p) = fM p) (hs : ∀ p ∈ singSet, g p ∈ singSet)
    (hinv : ∀ p, g (g p) = p)
    (habs : ∀ p, |(g p).1| = |p.1| ∧ |(g p).2.1| = |p.2.1| ∧ |(g p).2.2| = |p.2.2|) {p : R3}
    (hp : p ∈ B4o) : g p ∈ B4o := by
  obtain ⟨a1, a2, a3⟩ := habs p
  exact ⟨sg_VCs hf hs hinv hp.1, by rw [a1]; exact hp.2.1, by rw [a2]; exact hp.2.2.1,
    by rw [a3]; exact hp.2.2.2⟩

lemma sgA_abs (p : R3) : |(sgA p).1| = |p.1| ∧ |(sgA p).2.1| = |p.2.1| ∧ |(sgA p).2.2| = |p.2.2| := by
  simp [sgA]
lemma sgB_abs (p : R3) : |(sgB p).1| = |p.1| ∧ |(sgB p).2.1| = |p.2.1| ∧ |(sgB p).2.2| = |p.2.2| := by
  simp [sgB]
lemma sgC_abs (p : R3) : |(sgC p).1| = |p.1| ∧ |(sgC p).2.1| = |p.2.1| ∧ |(sgC p).2.2| = |p.2.2| := by
  simp [sgC]

/-! ### `V(4)` is connected -/

lemma D4_mem_B4o {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : D4 t ∈ B4o := by
  have hs0 : 0 ≤ Real.sqrt (2 + t) := Real.sqrt_nonneg _
  have hs : Real.sqrt (2 + t) < 2 := by
    calc Real.sqrt (2 + t) < Real.sqrt 4 := Real.sqrt_lt_sqrt (by linarith [ht.1]) (by linarith [ht.2])
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  apply small_mem_B4o (D4_mem_VC ht.1.le)
  right; right; simp only [D4]; rw [abs_lt]; exact ht

lemma two_mem_closure_B4o : ((2, 2, 2) : R3) ∈ closure B4o := by
  have h2 : (2 : ℝ) ∈ closure (Ioo (-2 : ℝ) 2) := by rw [closure_Ioo (by norm_num)]; simp
  have := map_mem_closure continuous_D4 h2 (fun t ht => D4_mem_B4o ht)
  have e : D4 2 = (2, 2, 2) := by
    simp only [D4, Prod.mk.injEq, and_true]
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; simp
  rwa [e] at this

lemma two_mem_closure_U : ((2, 2, 2) : R3) ∈ closure U4pp := by
  have h2 : (2 : ℝ) ∈ closure (Ioi (2 : ℝ)) := by rw [closure_Ioi]; simp
  have := map_mem_closure continuous_D4 h2 (fun t ht => D4_mem_U ht)
  have e : D4 2 = (2, 2, 2) := by
    simp only [D4, Prod.mk.injEq, and_true]
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; simp
  rwa [e] at this

lemma sing_sub_closure_B4o : singSet ⊆ closure B4o := by
  intro p hp
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at hp
  have hA : ∀ {g : R3 → R3}, Continuous g → (∀ p ∈ B4o, g p ∈ B4o) → g (2, 2, 2) ∈ closure B4o :=
    fun hc hm => map_mem_closure hc two_mem_closure_B4o hm
  rcases hp with rfl | rfl | rfl | rfl
  · exact two_mem_closure_B4o
  · have := hA continuous_sgA (fun p hp => B4o_sg fM_sgA (fun _ h => sgA_singSet h) sgA_sgA sgA_abs hp)
    simpa [sgA] using this
  · have := hA continuous_sgB (fun p hp => B4o_sg fM_sgB (fun _ h => sgB_singSet h) sgB_sgB sgB_abs hp)
    simpa [sgB] using this
  · have := hA continuous_sgC (fun p hp => B4o_sg fM_sgC (fun _ h => sgC_singSet h) sgC_sgC sgC_abs hp)
    simpa [sgC] using this

lemma U4pp_sub_VC : U4pp ⊆ VC 4 := fun p hp => hp.1.1

/-- A point of `V(4)_smooth` with all `|xᵢ| ≥ 2` lies in `U°₊₊₊` or in one of its sign images. -/
lemma unbounded_cases {p : R3} (hp : p ∈ VCs 4) (h : 2 ≤ |p.1| ∧ 2 ≤ |p.2.1| ∧ 2 ≤ |p.2.2|) :
    p ∈ U4pp ∨ sgA p ∈ U4pp ∨ sgB p ∈ U4pp ∨ sgC p ∈ U4pp := by
  have hpos := xyz_pos (le_refl 4) hp.1 h
  have hA := sg_VCs fM_sgA (fun _ h => sgA_singSet h) sgA_sgA hp
  have hB := sg_VCs fM_sgB (fun _ h => sgB_singSet h) sgB_sgB hp
  have hC := sg_VCs fM_sgC (fun _ h => sgC_singSet h) sgC_sgC hp
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := h
  simp only at hx hy hz hpos
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  rcases lt_or_gt_of_ne hx0 with hxn | hxp <;> rcases lt_or_gt_of_ne hy0 with hyn | hyp <;>
    rcases lt_or_gt_of_ne hz0 with hzn | hzp
  · exfalso; nlinarith [mul_pos_of_neg_of_neg hxn hyn]
  · right; right; right
    rw [abs_of_neg hxn] at hx; rw [abs_of_neg hyn] at hy; rw [abs_of_pos hzp] at hz
    exact ⟨hC, by simp [sgC]; linarith, by simp [sgC]; linarith, by simp [sgC]; linarith⟩
  · right; right; left
    rw [abs_of_neg hxn] at hx; rw [abs_of_pos hyp] at hy; rw [abs_of_neg hzn] at hz
    exact ⟨hB, by simp [sgB]; linarith, by simp [sgB]; linarith, by simp [sgB]; linarith⟩
  · exfalso; nlinarith [mul_neg_of_neg_of_pos hxn hyp]
  · right; left
    rw [abs_of_pos hxp] at hx; rw [abs_of_neg hyn] at hy; rw [abs_of_neg hzn] at hz
    exact ⟨hA, by simp [sgA]; linarith, by simp [sgA]; linarith, by simp [sgA]; linarith⟩
  · exfalso; nlinarith [mul_neg_of_pos_of_neg hxp hyn]
  · exfalso; nlinarith [mul_pos hxp hyp]
  · left
    rw [abs_of_pos hxp] at hx; rw [abs_of_pos hyp] at hy; rw [abs_of_pos hzp] at hz
    exact ⟨hp, hx, hy, hz⟩

/-- **`V(4)` is connected.** -/
theorem VC4_preconnected : IsPreconnected (VC 4) := by
  have hSB : IsPreconnected (B4o ∪ singSet) :=
    B4o_preconnected.subset_closure subset_union_left
      (union_subset subset_closure sing_sub_closure_B4o)
  have hSU : IsPreconnected (U4pp ∪ {(2, 2, 2)}) :=
    U4pp_preconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 two_mem_closure_U))
  have h222 : ((2, 2, 2) : R3) ∈ singSet := by simp [singSet]
  have hA := hSU.image sgA continuous_sgA.continuousOn
  have hB := hSU.image sgB continuous_sgB.continuousOn
  have hCc := hSU.image sgC continuous_sgC.continuousOn
  have hsA : sgA (2, 2, 2) ∈ singSet := sgA_singSet h222
  have hsB : sgB (2, 2, 2) ∈ singSet := sgB_singSet h222
  have hsC : sgC (2, 2, 2) ∈ singSet := sgC_singSet h222
  have h1 := union_preconnected hSB hSU (Or.inr h222) (Or.inr rfl)
  have h2 := union_preconnected h1 hA (Or.inl (Or.inr hsA)) ⟨(2, 2, 2), Or.inr rfl, rfl⟩
  have h3 := union_preconnected h2 hB (Or.inl (Or.inl (Or.inr hsB))) ⟨(2, 2, 2), Or.inr rfl, rfl⟩
  have h4 := union_preconnected h3 hCc (Or.inl (Or.inl (Or.inl (Or.inr hsC))))
    ⟨(2, 2, 2), Or.inr rfl, rfl⟩
  convert h4 using 1
  have h222V : ((2, 2, 2) : R3) ∈ VC 4 := by simp [VC, fM]; norm_num
  have hsV : singSet ⊆ VC 4 := fun p hp => fM_of_mem_singSet hp
  have hUV : U4pp ∪ {(2, 2, 2)} ⊆ VC 4 := union_subset U4pp_sub_VC (singleton_subset_iff.2 h222V)
  have himg : ∀ {g : R3 → R3}, (∀ p, fM (g p) = fM p) → g '' (U4pp ∪ {(2, 2, 2)}) ⊆ VC 4 := by
    rintro g hg _ ⟨q, hq, rfl⟩
    have := hUV hq; simp only [VC, mem_setOf_eq] at this ⊢; rw [hg, this]
  apply subset_antisymm
  · intro p hp
    by_cases hs : p ∈ singSet
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))
    rcases dichotomy_eq4 hp with h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hp, hs⟩, h⟩))))
    · rcases unbounded_cases ⟨hp, hs⟩ h with h' | h' | h' | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h'))))
      · exact Or.inl (Or.inl (Or.inr ⟨sgA p, Or.inl h', sgA_sgA p⟩))
      · exact Or.inl (Or.inr ⟨sgB p, Or.inl h', sgB_sgB p⟩)
      · exact Or.inr ⟨sgC p, Or.inl h', sgC_sgC p⟩
  · exact union_subset (union_subset (union_subset (union_subset (union_subset
      (fun p hp => hp.1.1) hsV) hUV) (himg fM_sgA)) (himg fM_sgB)) (himg fM_sgC)

end QuiverMutation.BBH
