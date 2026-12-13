import QuiverMutation.NormRoute.QuiverN3

/-!
# Pairwise equivalence in the two-row norm-route family

`isTrivial_iff_mutEquivN3` compares each word to the empty word. Here both words vary:
`tgtN3_pair_iff` compares two such targets to each other. In particular this embeds the
word *equivalence relation*, not just the word problem. The more general `frameWord_iff`
allows changing the two frames by arbitrary words of equal T-exponent.

See `docs/mutation-equivalence/COMPUTABLE-FAMILIES.md` for consequences.
-/
namespace NormRoute

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ
  Tang QuiverMutation Matrix WordProblem Tang.Frame Tang.FrameG
open scoped commutatorElement

namespace PairN3

/-- Cancel the power of two using the oddness of the data scales. -/
private lemma cancel2 {d z : ℤ} (hd : Odd d) (h : d ∣ 2*z) : d ∣ z := by
  obtain ⟨k, hk⟩ := hd
  have h' := dvd_sub (dvd_mul_right d z) (dvd_mul_of_dvd_right h k)
  convert h' using 1
  rw [hk]; ring

private lemma cancel16 {d z : ℤ} (hd : Odd d) (h : d ∣ 16*z) : d ∣ z := by
  apply cancel2 hd; apply cancel2 hd; apply cancel2 hd; apply cancel2 hd
  convert h using 1; ring

/-- Two of the normals suffice: their evaluations on a first column `(a,b)` are
`a` and `-7*a + 16*b`. An odd divisor of both scaled entries divides the scale. -/
private lemma sep_col {d p a b c e : ℤ} (hd : Odd d) (hu : a*e-b*c = 1)
    (h0 : d ∣ p * a) (h2 : d ∣ p * (-7*a+16*b)) : d ∣ p := by
  have hb : d ∣ p * b := by
    apply cancel16 hd
    convert dvd_add h2 (dvd_mul_of_dvd_left h0 7) using 1; ring
  convert dvd_sub (dvd_mul_of_dvd_left h0 e) (dvd_mul_of_dvd_left hb c) using 1
  linear_combination -p * hu

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

lemma sep (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det = 1) (t : Fin 2)
    {d p : ℤ} (hd : Odd d) (h : ∀ i, d ∣ p * YofP3 (vN rels ξ) W t (i, false)) : d ∣ p := by
  have h0 := h ⟨0, by rw [length_GN]; omega⟩
  have h2 := h ⟨2, by rw [length_GN]; omega⟩
  rw [Matrix.det_fin_two] at hW
  fin_cases t
  · refine sep_col (c := W 0 1) (e := W 1 1) (a := W 0 0) (b := W 1 0) hd (by linarith) ?_ ?_
    · simpa [YofP3, fRow, Y3, vN0, Tang.bil, lam_Xd, adj2, vec2, I4.toMat] using h0
    · simpa [YofP3, fRow, Y3, vN2, Tang.bil, lam_Xd, adj2, vec2, I4.toMat, sub_eq_add_neg,
        mul_comm, mul_left_comm, mul_assoc] using h2
  · refine sep_col (c := W 0 1) (e := W 1 1) (a := W 0 0 + W 0 1) (b := W 1 0 + W 1 1) hd
      (by linarith) ?_ ?_
    · simpa [YofP3, fRow, Y3, vN0, Tang.bil, mulVec_add, lam_Xd, adj2, vec2, I4.toMat] using h0
    · simpa [YofP3, fRow, Y3, vN2, Tang.bil, mulVec_add, lam_Xd, adj2, vec2, I4.toMat, sub_eq_add_neg,
        mul_comm, mul_left_comm, mul_assoc] using h2

/-- A frame with an arbitrary starting word. -/
def frameWord (a : W2) : Mat (NSC3of (GN rels ξ).length) :=
  quiverOfSC3E (EN rels ξ) (YofP3 (vN rels ξ) (repF2.wmat a))

private lemma pinned (w : W2) (f g : Empty ⊕ Fin 2)
    (hd : 4 * (p3 (GN rels ξ).length g : ℤ) ∣ rowGcd (scale (lamG (p3 (GN rels ξ).length))
      (MSC (EN rels ξ) (noMark _) (YofP3 (vN rels ξ) (repF2.wmat w)) F3)) (Sum.inr f)) : g = f := by
  have hg : Odd (p3 (GN rels ξ).length g : ℤ) := by
    rcases g with e | c
    · exact e.elim
    simp only [p3, Int.odd_iff]; push_cast; omega
  apply p3_div
  rcases f with e | c
  · exact e.elim
  apply sep rels ξ _ (repF2.det_wmat w) c hg
  intro i
  have h := dvd_trans hd (rowGcd_dvd _ _ (Sum.inl ((i, false), false)))
  simp only [scale_apply, lamG_inr, lamG_inl, mul_one, MSC_fm, frSC_inr] at h
  apply Int.dvd_of_mul_dvd_mul_left (by decide : (4 : ℤ) ≠ 0)
  convert h using 1; ring

/-! ## Changing the basis on the first-column plane -/
variable {m : ℕ} {v : Fin m → V4 → ℤ} {D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

private lemma col (W : Matrix (Fin 2) (Fin 2) ℤ) (c : Fin 2) :
    Lam W 1 *ᵥ Xd c = W 0 c • Xd 0 + W 1 c • Xd 1 := by
  funext q; rcases q with ⟨i,j⟩
  rw [lam_Xd]; fin_cases i <;> fin_cases j <;> simp [adj2, Xd]

private lemma on_plane {ks : List (Fin m × Bool)} {A B : Matrix V4 V4 ℤ}
    (h : ∀ c, rowAct D ks (fRow v (A *ᵥ Y3 c)) = fRow v (B *ᵥ Y3 c))
    (W : Matrix (Fin 2) (Fin 2) ℤ) (c : Fin 2) :
    rowAct D ks (fRow v ((A * Lam W 1) *ᵥ Xd c)) = fRow v ((B * Lam W 1) *ᵥ Xd c) := by
  have h0 : rowAct D ks (fRow v (A *ᵥ Xd 0)) = fRow v (B *ᵥ Xd 0) := h 0
  have h1 : rowAct D ks (fRow v (A *ᵥ (Xd 0 + Xd 1))) = fRow v (B *ᵥ (Xd 0 + Xd 1)) := h 1
  rw [mulVec_add, fRow_add, rowAct_add, h0, mulVec_add, fRow_add] at h1
  simp only [← mulVec_mulVec, col, mulVec_add, mulVec_smul, fRow_add, fRow_smul, rowAct_add,
    rowAct_smul, h0, add_left_cancel h1]

private lemma change {ks : List (Fin m × Bool)} {B : Matrix V4 V4 ℤ} (a : W2)
    (h : ∀ c, rowAct D ks (fRow v (Lam (repF2.wmat a) 1 *ᵥ Y3 c)) = fRow v (B *ᵥ Y3 c)) :
    RowOrbit D (fun c => fRow v (Xd c))
      (fun c => fRow v ((B * Lam (adj2 (repF2.wmat a)) 1) *ᵥ Xd c)) := by
  refine ⟨ks, fun c => ?_⟩
  simpa only [repF2.lamJ_mul_inv, one_mulVec] using on_plane h (adj2 (repF2.wmat a)) c

private lemma rel_lam (b a : W2) :
    Lam (repF2.wmat (b ++ invA a)) 1 = Lam (repF2.wmat b) 1 * Lam (adj2 (repF2.wmat a)) 1 := by
  rw [repF2.wmat_append, repF2.wmat_invA, ← Lam_mul, one_mul]

private lemma rel_mem {H : Type} [Group H] (x a b : H) :
    ⁅x, a⁻¹ * b⁆ = 1 ↔ ⁅x, b⁆ * ⁅x, a⁆⁻¹ = 1 := by
  have h : ⁅x, b⁆ * ⁅x, a⁆⁻¹ = (x * a * x⁻¹) * ⁅x, a⁻¹ * b⁆ * (x * a * x⁻¹)⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [h, mul_inv_eq_one]
  exact ⟨fun he => by rw [he, mul_one], fun he => mul_left_cancel (he.trans (mul_one _).symm)⟩

lemma diff_word (u v : Word k) :
    FreeGroup.mk (zW ξ (invA u ++ v)) ∈ NsubJ (TLN rels ξ) ↔
    FreeGroup.mk (zW ξ v ++ invA (zW ξ u)) ∈ NsubJ (TLN rels ξ) := by
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
    ← QuotientGroup.mk'_apply]
  simp only [zW, mk_tgW, mk_commJW, ← FreeGroup.mul_mk, mk_invA, map_mul, map_inv, map_commutatorElement]
  exact rel_mem _ _ _

/-! ## Removing the scales and pinning the vertex names

Same scale transport as `gMutEquiv_self_iff3`, but replace its unit entry test by a
non-divisibility test. This is needed because *neither* endpoint need have a unit entry. -/
section Unscale
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
variable {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}

private lemma unscale
    (hB : RowHypS3 B Kst) (hB' : RowHypS3 B' Kst)
    (hpin : ∀ f g, 4 * (p g : ℤ) ∣ rowGcd (scale (lamG p) B) (Sum.inr f) → g = f)
    (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0)
    (hQP : ∀ f b, ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) = 0)
    (hind : ∀ w : β → ℤ, (∀ a, ∑ f, w f * B' (Sum.inr f) (Sum.inl a) = 0) → w = 0)
    (hbig : ∀ f, Kst < 4 * p f) (hp0 : ∀ f, 0 < p f) :
    GMutEquiv (scale (lamG p) B) (scale (lamG p) B') ↔ MutEquivFixG B B' := by
  rw [← mutEquivFixG_scale_iff hp0]
  constructor
  · rintro ⟨ks, π, h⟩
    have hg := rowGcd_of_gmutateSeq_eq h
    have hfr : ∀ f, π (Sum.inr f) = Sum.inr f := by
      intro f
      have e := hg (Sum.inr f)
      rcases hπ : π (Sum.inr f) with a | g
      · rw [hπ] at e
        have hpos := (rowGcd_scale_act3 (p := p) hB' a).1
        have hle := (rowGcd_scale_act3 (p := p) hB' a).2
        have hd := dvd_rowGcd_scale_frozen (p := p) hB f
        rw [e] at hd
        have := Int.le_of_dvd hpos hd
        have := hbig f
        omega
      · rw [hπ] at e
        have hd := dvd_rowGcd_scale_frozen (p := p) hB' g
        rw [← e] at hd
        rw [hpin f g hd]
    have hsum' : ∀ x, ∑ a, scale (lamG p) B x (Sum.inl a) = 0 := by
      intro x
      simp only [scale_apply, lamG_inl, mul_one]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have hinc' : ∀ a, 2 ≤ ∑ b, pos (scale (lamG p) B (Sum.inl a) (Sum.inl b)) := by
      intro a; simpa [scale_apply] using hinc a
    have hnz' : ∀ f, ∃ a, scale (lamG p) B (Sum.inr f) (Sum.inl a) ≠ 0 := by
      intro f
      obtain ⟨a, ha⟩ := hnz f
      refine ⟨a, ?_⟩
      simp only [scale_apply, lamG_inr, lamG_inl, mul_one]
      exact mul_ne_zero (by have := hp0 f; positivity) ha
    have hQP' : ∀ f b, ∑ a, scale (lamG p) B' (Sum.inr f) (Sum.inl a) *
        scale (lamG p) B' (Sum.inl a) (Sum.inl b) = 0 := by
      intro f b
      simp only [scale_apply, lamG_inr, lamG_inl, mul_one, one_mul]
      have := hQP f b
      calc ∑ a, 2 * (p f : ℤ) * B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b)
          = 2 * (p f : ℤ) * ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hind' : ∀ w : β → ℤ, (∀ a, ∑ f, w f * scale (lamG p) B' (Sum.inr f) (Sum.inl a) = 0) →
        w = 0 := by
      intro w hw
      have h0 := hind (fun f => w f * (2 * p f)) (fun a => by
        have := hw a
        simp only [scale_apply, lamG_inr, lamG_inl, mul_one] at this
        rw [← this]
        exact Finset.sum_congr rfl fun f _ => by ring)
      funext f
      have := congrFun h0 f
      simp only [Pi.zero_apply] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · have := hp0 f; omega
    exact unfreeze_self (scale_skew hB.skew p) (scale_even hB.even p) hsum' hinc' hnz'
      (scale_skew hB'.skew p) hQP' hind' h hfr
  · rintro ⟨ks, π, h⟩
    exact ⟨ks.map Sum.inl, π.sumCongr 1, h⟩

end Unscale

private lemma nz {U U' : Matrix V4 V4 ℤ} (hv : FrameHyp m v)
    (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (hU : U' * U = 1) (f : Empty ⊕ Fin 2) :
    ∃ a, MSC E (noMark m) (fun c => fRow v (U *ᵥ Y3 c)) F3 (Sum.inr f) (Sum.inl a) ≠ 0 := by
  by_contra! hn
  have hh := ind_MSC3E E hv hU (Pi.single f 1) (fun a => by
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : x = f
    · rw [h, hn, mul_zero]
    simp [h])
  simpa using congrFun hh f

private lemma fix_iff (a b : W2) :
    MutEquiv (frameWord rels ξ a) (frameWord rels ξ b) ↔
      MutEquivFixG
        (MSC (EN rels ξ) (noMark _) (YofP3 (vN rels ξ) (repF2.wmat a)) F3)
        (MSC (EN rels ξ) (noMark _) (YofP3 (vN rels ξ) (repF2.wmat b)) F3) := by
  have hv := frameHyp_vN rels ξ
  have hE := admE_EN rels ξ
  rw [frameWord, frameWord, quiverOfSC3E, quiverOfSC3E, mutEquiv_reindex_iff]
  exact unscale (rowHypS3_MSCE hv hE _) (rowHypS3_MSCE hv hE _) (pinned rels ξ a)
    (sum_MSC3E (fun c i => fRow_anti _ _ i)) (inc_MSC3E hv hE _)
    (nz hv _ (repF2.lamJ_inv_mul a)) (QP_MSC3E _) (ind_MSC3E _ hv (repF2.lamJ_inv_mul b))
    p3_big p3_pos

private lemma reverse_step (a b : W2)
    (hv : FrameHyp m v) (hD : DHyp v D) (hv4 : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4))
    (h : RowOrbit D (YofP3 v (repF2.wmat a)) (YofP3 v (repF2.wmat b)) ∨
      RowOrbit D (fun c => -YofP3 v (repF2.wmat a) c) (YofP3 v (repF2.wmat b))) :
    ∃ l : List (Fin m), ∀ c, (l.map fun i => Tang.refl (v i)).prod *ᵥ Xd c =
      Lam (repF2.wmat (b ++ invA a)) 1 *ᵥ Xd c := by
  let w := b ++ invA a
  have hiso := lam_iso _ (repF2.det_wmat w)
  have hi := repF2.lamJ_mul_inv w
  rcases h with ⟨ks, h⟩ | ⟨ks, h⟩
  · apply (frame2_iff hv hD _ _ hi hiso).1
    dsimp only [w]
    rw [rel_lam]
    exact change a h
  · have hneg : ∀ c, rowAct D ks (fRow v (Lam (repF2.wmat a) 1 *ᵥ Y3 c)) =
        fRow v ((-Lam (repF2.wmat b) 1) *ᵥ Y3 c) := by
      intro c
      have e := h c
      simp only [YofP3, rowAct_neg] at e
      rw [neg_mulVec, fRow_neg', ← e, neg_neg]
    have hro := change a hneg
    rw [neg_mul, ← rel_lam] at hro
    have hisoN : ∀ x y, Tang.bil ((-Lam (repF2.wmat w) 1) *ᵥ x) ((-Lam (repF2.wmat w) 1) *ᵥ y) =
        Tang.bil x y := by
      intro x y
      rw [neg_mulVec, neg_mulVec, ← hiso x y]
      simp only [Tang.bil, Pi.neg_apply]; ring
    obtain ⟨l, hl⟩ := (frame2_iff hv hD _ (-Lam (adj2 (repF2.wmat w)) 1)
      (by rw [neg_mul_neg, hi]) hisoN).1 hro
    exact (neg_not_agree hv4 (repF2.lamJ_mod4 w) l hl).elim

/-- Two frames, not necessarily the identity frame, with equal T-exponent. -/
theorem frameWord_iff (hodd : Odd rels.length) (a b : W2)
    (hexp : expQ 0 (FreeGroup.mk a) = expQ 0 (FreeGroup.mk b)) :
    MutEquiv (frameWord rels ξ a) (frameWord rels ξ b) ↔
      FreeGroup.mk (b ++ invA a) ∈ NsubJ (TLN rels ξ) := by
  have hz : expQ 0 (FreeGroup.mk (b ++ invA a)) = 1 := by
    rw [← FreeGroup.mul_mk, mk_invA, map_mul, map_inv, hexp, mul_inv_cancel]
  have hv := frameHyp_vN rels ξ
  have hE := admE_EN rels ξ
  have hD : Dof (EN rels ξ) = DmatQ (vN rels ξ) := hE.dof.trans (DmatQ_eq_Dof _ hv).symm
  have hm : 3 ≤ (GN rels ξ).length := by rw [length_GN]; omega
  rw [fix_iff]
  constructor
  · intro he
    have hro := rowOrbit_pm_of_mutEquivFixG hm (hE.ehyp hv) (EN_inj rels ξ hodd)
      (fun s t hst => by rw [ne_eq, hE.eq_zero_iff]; exact EmatQ_ne_zero hv hst) hE.blk
      (fun i j hij b' => by rw [hE.abs_eq, hE.abs_eq]; exact abs_EmatQ_flip_left hv hij b')
      (fun i j hij b => by rw [hE.abs_eq, hE.abs_eq]; exact abs_EmatQ_flip_right hv hij b) smq
      (fun i j hij b b' => by rw [hE.abs_eq]; exact smq_le hv hij b b')
      (fun i j hij => by simp only [hE.abs_eq]; exact smq_attained hv hij)
      (fun i j k l h => smq_inj h) F3_skew (fun c i => fRow_anti _ _ i) he
    rw [hD] at hro
    exact (repF2.mem_NJ_iff_refl2 0 repF2_mat0 (hasGensJ_TLN rels ξ) _ hz).2
      (reverse_step a b hv (dhyp_DmatQ _ hv) (repF2.vJ_mod4 _) hro)
  · intro h
    obtain ⟨l, hl⟩ := (repF2.mem_NJ_iff_refl (hasGensJ_TLN rels ξ) _).1 h
    change List (Fin (GN rels ξ).length) at l
    refine mutEquivFixG_MSC_of_pairs hE.skew hE.blk noMark_mateAnti (fun e => e.elim) F3_skew
      (fun l' c i => ?_) l.reverse (fun c => ?_)
    · rw [hD, YofP3, rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ _ hv)]
      exact fRow_anti _ _ i
    · change (l.map fun i => Tang.refl (vN rels ξ i)).prod = Lam (repF2.wmat (b ++ invA a)) 1 at hl
      rw [hD, YofP3, YofP3, rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ _ hv), List.reverse_reverse,
        hl, rel_lam, mulVec_mulVec, mul_assoc, repF2.lamJ_inv_mul, mul_one]

end PairN3

open PairN3

/-- **Pairwise word equality as mutation equivalence** on `4r + 26` vertices for `r` odd.
In particular `rels` may be Ren's three relators (`ξRen`, 38 vertices). -/
theorem tgtN3_pair_iff {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)
    {n L : ℕ} (hW : WinHyp (hh (hJn ξ)) n L) (hred : ∀ j, (hJn ξ j).IsChain (· ≠ ·))
    (hodd : Odd rels.length) (u v : Word k) :
    MutEquiv (tgtN3 rels ξ u) (tgtN3 rels ξ v) ↔ IsTrivial rels (invA u ++ v) := by
  change MutEquiv (frameWord rels ξ (zW ξ u)) (frameWord rels ξ (zW ξ v)) ↔ _
  rw [frameWord_iff rels ξ hodd _ _ ((expQ_zW ξ u).trans (expQ_zW ξ v).symm),
    normThm rels ξ hW hred, diff_word]

end NormRoute

#print axioms NormRoute.PairN3.frameWord_iff
#print axioms NormRoute.tgtN3_pair_iff
