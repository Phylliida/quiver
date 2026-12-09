import QuiverMutation.SkewUG.Unfold

/-!
# The pattern lemma for symmetrizable generalized Cartan matrices (SKEWUG, M4)

**`pattern_lemmaS`.** Let `A` be a symmetrizable GCM with symmetrizer `d` (`SGCM A d`). Every set `P` on which
`D·A` is not positive semidefinite contains a nonempty set `K` of at most `10` nodes carrying a witness for the
numbers game of `A` with entries in `[1, 2310]`: `Σ_{i ∈ K} v_i a_ij ≤ -1` for every `j ∈ K`. The constant
does not depend on the symmetrizer.

Classification-free proof by unfolding (`Unfold.lean`): `D·A` not PSD on `P` makes the symmetric unfolding
`Ã` not PSD on `π⁻¹ P` (`not_psd_lift`); the symmetric pattern lemma (`UGPattern.pattern_lemma`) gives a
witness `w` on `K̃ ⊆ π⁻¹ P`, `|K̃| ≤ 10`, entries `≤ 231`; its orbit sums `v_i = Σ_{a ∈ K̃ ∩ O_i} w_a` are a
witness for `A` on `K = π(K̃)`, since `Σ_i v_i a_ij = Σ_{b ∈ O_j} Σ_{a ∈ K̃} w_a Ã_ab` (`rowSum_Atil`) is a sum
of nonpositive terms, one of which is `≤ -1`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℤ}

/-- **Folding a witness.** A witness of the unfolding on `K̃` folds to a witness of `A` on `π(K̃)`, with the
orbit sums as entries. -/
theorem fold_witness (h : SGCM A d) {Kt : Finset (UV d)} {w : UV d → ℤ} {M : ℤ}
    (hw : UGCharge.Witness (Atil A d) Kt w M) :
    UGCharge.Witness A (Kt.image Sigma.fst) (fun i => ∑ a ∈ Kt.filter (fun a => a.1 = i), w a)
      (Kt.card * M) := by
  have hwpos : ∀ a ∈ Kt, 0 ≤ w a := fun a ha => by linarith [hw.pos a ha]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    calc (1 : ℤ) ≤ w a := hw.pos a ha
      _ ≤ _ := Finset.single_le_sum (s := Kt.filter (fun b => b.1 = a.1)) (f := w)
          (fun b hb => hwpos b (Finset.mem_filter.1 hb).1) (Finset.mem_filter.2 ⟨ha, rfl⟩)
  · intro i _
    calc ∑ a ∈ Kt.filter (fun a => a.1 = i), w a ≤ ∑ a ∈ Kt, w a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b hb _ => hwpos b hb
      _ ≤ Kt.card • M := Finset.sum_le_card_nsmul _ _ _ fun a ha => hw.le a ha
      _ = _ := by rw [nsmul_eq_mul]
  · intro j hj
    obtain ⟨b0, hb0, hb0j⟩ := Finset.mem_image.1 hj
    have e1 : ∑ i ∈ Kt.image Sigma.fst, (∑ a ∈ Kt.filter (fun a => a.1 = i), w a) * A i j =
        ∑ a ∈ Kt, w a * A a.1 j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) (t := Kt.image Sigma.fst)
        (fun a ha => Finset.mem_image_of_mem _ ha)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.1 ha).2]
    have e2 : ∑ a ∈ Kt, w a * A a.1 j = ∑ y : Fin (dn d j), ∑ a ∈ Kt, w a * Atil A d a ⟨j, y⟩ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, rowSum_Atil h]
    rw [e1, e2]
    have hoff : UGCharge.OffNonpos (Atil A d) := (gcm_Atil h).off
    obtain ⟨j0, y0⟩ := b0
    simp only at hb0j
    subst hb0j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
    have h1 := hw.col _ hb0
    have h2 : ∑ y ∈ Finset.univ.erase y0, ∑ a ∈ Kt, w a * Atil A d a ⟨j0, y⟩ ≤ 0 :=
      Finset.sum_nonpos fun y _ => UGCharge.col_nonpos hoff hw _
    linarith

/-- **Pattern lemma, symmetrizable form.** If `D·A` is not positive semidefinite on `P`, then `P` contains a
nonempty set `K` of at most `10` nodes and a witness `v` for the numbers game of `A` on `K` with entries in
`[1, 2310]` (`Σ_{i ∈ K} v_i a_ij ≤ -1` for `j ∈ K`). The constants `10` and `2310` are absolute (independent
of the symmetrizer `d`). -/
theorem pattern_lemmaS (h : SGCM A d) (P : Finset ι) (hP : ¬ UGStrategy.PSDon (DA A d) P) :
    ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v, UGCharge.Witness A K v 2310 := by
  obtain ⟨Kt, hKt, hne, hcard, w, hw⟩ := UGPattern.pattern_lemma (gcm_Atil h) _ (not_psd_lift h hP)
  refine ⟨Kt.image Sigma.fst, ?_, hne.image _, Finset.card_image_le.trans hcard,
    fun i => ∑ a ∈ Kt.filter (fun a => a.1 = i), w a, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    have := hKt ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  · have hW := fold_witness h hw
    refine ⟨hW.pos, fun i hi => (hW.le i hi).trans ?_, hW.col⟩
    have : (Kt.card : ℤ) ≤ 10 := by exact_mod_cast hcard
    nlinarith

end SkewUG

end QuiverMutation
