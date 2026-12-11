import QuiverMutation.SkewSel.InversionsS
import QuiverMutation.SkewSel.AxisFactsS

/-! # Weyl chambers for symmetrizable Cartan matrices -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- Base case of Lemma `tits`. -/
lemma posSys_eq_of_invSet_emptyS (hB : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ)
    (hinv : InvSet B φ = ∅) : (∀ i, 0 < φ i) ∧ PosSys B φ = WPos B 1 := by
  have hφ : ∀ i, 0 < φ i := by
    intro i
    have h1 := hgen _ (.simple i)
    rw [ev_simple] at h1
    rcases lt_or_gt_of_ne h1 with h | h
    · exfalso
      have : simple i ∈ InvSet B φ := ⟨⟨.simple i, fun j => by
        simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, by rw [ev_simple]; exact h⟩
      rw [hinv] at this; exact this
    · exact h
  refine ⟨hφ, Set.ext fun v => ⟨fun ⟨hr, hpos⟩ => ?_, fun ⟨u, ⟨hr, hu⟩, hv⟩ => ?_⟩⟩
  · refine ⟨v, ⟨hr, ?_⟩, by simp⟩
    rcases realRootS_sign hB hr with h | h
    · exact h
    · exfalso
      have : -v ∈ InvSet B φ := ⟨⟨Skew.realRoot_neg hB hr, fun i => by
        simpa using h i⟩, by rw [ev_neg]; linarith⟩
      rw [hinv] at this; exact this
  · rw [one_mulVec] at hv; subst hv
    exact ⟨hr, ev_pos_of_nonneg hφ hu (Skew.realRoot_ne_zero hB hr)⟩

/-- `s_i` maps `Inv(φ) \ {e_i}` onto `Inv(φ ∘ s_i)`. -/
lemma invSet_precompS (hB : IsSymz d B) {φ : Fin n → ℝ} {i : Fin n} (hi : ev φ (simple i) < 0) :
    InvSet B (precomp φ (reflMat (cartan B) (simple i))) =
      (reflMat (cartan B) (simple i) *ᵥ ·) '' (InvSet B φ \ {simple i}) := by
  set s := reflMat (cartan B) (simple i)
  have hss : ∀ v, s *ᵥ (s *ᵥ v) = v := rS_rS B i
  have hsi : s *ᵥ simple i = -simple i := by
    change rS B i *ᵥ simple i = _
    rw [rS_mulVec, cartan_mulVec_simple_self, two_smul, sub_add_cancel_left]
  ext v
  simp only [InvSet, PosRoot, Set.mem_setOf_eq, Set.mem_image, Set.mem_diff,
    Set.mem_singleton_iff, ev_precomp]
  constructor
  · rintro ⟨⟨hr, hnn⟩, hneg⟩
    refine ⟨s *ᵥ v, ⟨⟨⟨hr.reflect i, ?_⟩, hneg⟩, ?_⟩, hss v⟩
    · by_cases hv : v = simple i
      · exfalso; subst hv
        rw [hsi, ev_neg] at hneg
        linarith
      · exact reflSimple_nonneg_of_neS hB hr hnn hv
    · intro h
      have := congrArg (s *ᵥ ·) h
      simp only [hss] at this
      rw [this, hsi] at hnn
      have := hnn i; simp [simple] at this
  · rintro ⟨u, ⟨⟨⟨hr, hnn⟩, hneg⟩, hne⟩, rfl⟩
    refine ⟨⟨hr.reflect i, reflSimple_nonneg_of_neS hB hr hnn hne⟩, ?_⟩
    rw [hss]; exact hneg

/-- **Writeup Lemma `tits`.** -/
theorem titsS (hB : IsSymz d B) :
    ∀ (k : ℕ) (φ : Fin n → ℝ), Generic B φ → (InvSet B φ).Finite → (InvSet B φ).ncard = k →
      ∃ w, IsW (cartan B) w ∧ (∀ i, 0 < ev φ (w *ᵥ simple i)) ∧ PosSys B φ = WPos B w
  | 0, φ, hgen, hfin, hk => by
    have hinv : InvSet B φ = ∅ := (Set.ncard_eq_zero hfin).1 hk
    obtain ⟨hφ, hP⟩ := posSys_eq_of_invSet_emptyS hB hgen hinv
    exact ⟨1, .one, fun i => by simpa [ev_simple] using hφ i, hP⟩
  | k + 1, φ, hgen, hfin, hk => by
    -- some simple root is inverted
    obtain ⟨i, hi⟩ : ∃ i, ev φ (simple i) < 0 := by
      by_contra hcon
      push Not at hcon
      have hφ : ∀ i, 0 < φ i := fun i => by
        have := hcon i; rw [ev_simple] at this
        exact lt_of_le_of_ne this (fun h => hgen _ (.simple i) (by rw [ev_simple]; exact h.symm))
      have : InvSet B φ = ∅ := Set.eq_empty_of_forall_notMem fun v ⟨⟨hr, hnn⟩, hneg⟩ =>
        absurd hneg (not_lt.2 (ev_pos_of_nonneg hφ hnn (Skew.realRoot_ne_zero hB hr)).le)
      rw [this, Set.ncard_empty] at hk; omega
    set s := reflMat (cartan B) (simple i)
    have hsW : IsW (cartan B) s := isW_simple i
    set φ' := precomp φ s
    have hmem : simple i ∈ InvSet B φ := ⟨⟨.simple i, fun j => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, hi⟩
    have hinv' := invSet_precompS hB hi
    have hinj : Function.Injective (s *ᵥ · : Vec n → Vec n) := fun a b h => by
      have := congrArg (s *ᵥ ·) h; simp only at this
      change rS B i *ᵥ (rS B i *ᵥ a) = rS B i *ᵥ (rS B i *ᵥ b) at this
      simpa only [rS_rS] using this
    have hfin' : (InvSet B φ').Finite := by rw [hinv']; exact (hfin.diff).image _
    have hk' : (InvSet B φ').ncard = k := by
      rw [hinv', Set.ncard_image_of_injective _ hinj, Set.ncard_diff_singleton_of_mem hmem,
        hk]; rfl
    obtain ⟨w', hw', hpos', hP'⟩ := titsS hB k φ' (generic_precomp hgen hsW) hfin' hk'
    refine ⟨s * w', hsW.comp hw', fun j => ?_, ?_⟩
    · have := hpos' j; rw [ev_precomp, mulVec_mulVec] at this; exact this
    · ext v
      have hss : ∀ v, s *ᵥ (s *ᵥ v) = v := rS_rS B i
      constructor
      · rintro ⟨hr, hpos⟩
        have : s *ᵥ v ∈ PosSys B φ' := ⟨hr.reflect i, by rw [ev_precomp, hss]; exact hpos⟩
        rw [hP'] at this
        obtain ⟨u, hu, hv⟩ := this
        exact ⟨u, hu, by rw [← mulVec_mulVec, ← hv, hss]⟩
      · rintro ⟨u, hu, rfl⟩
        have : w' *ᵥ u ∈ PosSys B φ' := by rw [hP']; exact ⟨u, hu, rfl⟩
        obtain ⟨hr, hpos⟩ := this
        rw [ev_precomp] at hpos
        exact ⟨by rw [← mulVec_mulVec]; exact hr.reflect i, by rwa [← mulVec_mulVec]⟩


end QuiverMutation.SkewSel
