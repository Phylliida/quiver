import QuiverMutation.Tang.MetricSC2

/-!
# Full moves with lengths: `d ≤ 4 ℓ` (upper-bound milestone U1)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §6, step 1. The completeness direction of `refl_iff_mutEquivSC2m` with
lengths: a word of `ℓ` reflections with product `L` gives a mutation word of length `4ℓ` between the stage-2
quivers of `X` and of `L X` (each reflection is one full four-vertex move, `fullWord σ i` has four letters).

* `mutEquivFixG_MSC_of_pairs_len` (copy of `mutEquivFixG_MSC_of_pairs` with `ks.length = 4 * l.length`);
* **`mutate_len_of_refl_SC2m`**, **`mutate_len_of_refl`** (presentation level, any letter representation).
-/

namespace Tang

open QuiverMutation Matrix

section Pairs

variable {μ R : Type*} [Fintype μ] [DecidableEq μ] [Fintype R] [DecidableEq R]

omit [Fintype μ] [Fintype R] in
theorem mutEquivFixG_MSC_of_pairs_len {m : ℕ} {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hE : ∀ s t, E t s = -E s t) (hblk : ∀ i b b', E (i, b) (i, b') = 0)
    {M : μ → Kp (Fin m × Bool) → ℤ} (hM : MateAnti M)
    (hMabs : ∀ j i e, M j ((i, true), e) = M j ((i, false), e) ∨
      M j ((i, true), e) = -M j ((i, false), e))
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) {X Y : R → Fin m × Bool → ℤ}
    (hanti : ∀ (l : List (Fin m)) c i, rowAct (Dof E) (l.flatMap pairOf) (X c) (i, true) =
      -rowAct (Dof E) (l.flatMap pairOf) (X c) (i, false))
    (l : List (Fin m)) (hl : ∀ c, rowAct (Dof E) (l.flatMap pairOf) (X c) = Y c) :
    MutEquivFixGLen (4 * l.length) (MSC E M X F) (MSC E M Y F) := by
  have key : ∀ l : List (Fin m), ∃ (ks : List (Kp (Fin m × Bool))) (σ : Equiv.Perm (Kp (Fin m × Bool))),
      ShapeSC E M (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) σ
        (fun c => rowAct (Dof E) (l.flatMap pairOf) (X c)) ∧
      (∀ f g, gmutateSeq (ks.map Sum.inl) (MSC E M X F) (Sum.inr f) (Sum.inr g) = F f g) ∧
      ks.length = 4 * l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨[], 1, shape_MSC E M X F, fun _ _ => rfl, rfl⟩
    | append_singleton l i ih =>
      obtain ⟨ks, σ, hsh, hff, hlen⟩ := ih
      have hB : GIsSkew (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) :=
        (MSC_skew hE M X hF).gmutateSeq _
      refine ⟨ks ++ fullWord σ i, fullPerm σ i, ?_, ?_, by simp [fullWord, hlen]; ring⟩
      · rw [List.map_append, gmutateSeq_append, ← fullMv_eq]
        have := shape_fullMove hE hM hsh i
        have e : (fun c => rowAct (Dof E) ((l ++ [i]).flatMap pairOf) (X c)) =
            (fun c => rowAct (Dof E) (pairOf i) (rowAct (Dof E) (l.flatMap pairOf) (X c))) := by
          funext c; rw [List.flatMap_append, rowAct_append]; simp
        rw [e]; exact this
      · intro f g
        rw [List.map_append, gmutateSeq_append, ← fullMv_eq,
          fullMove_ff hblk hM hMabs hB hsh (fun c i' => hanti l c i') i f g, hff]
  obtain ⟨ks, σ, hsh, hff, hlen⟩ := key l
  have hY : (fun c => rowAct (Dof E) (l.flatMap pairOf) (X c)) = Y := funext hl
  rw [hY] at hsh
  have hB : GIsSkew (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) := (MSC_skew hE M X hF).gmutateSeq _
  refine ⟨ks, σ, hlen.le, ?_⟩
  ext x y
  rcases x with a | f <;> rcases y with b | g
  · exact hsh.kk a b
  · rw [hB, hsh.fr]; rfl
  · exact hsh.fr f b
  · exact hff f g

end Pairs

section Inst

variable {m : ℕ} {v : Fin m → V4 → ℤ}

/-- **Full moves with lengths**: `ℓ` reflections with product `L` give `4ℓ` mutations. -/
theorem mutate_len_of_refl_SC2m (hv : FrameHyp m v) {L : Matrix V4 V4 ℤ} (l : List (Fin m))
    (hl : (l.map fun i => refl (v i)).prod = L) :
    ∃ (ks : List (Fin (NSC2of m))) (π : Equiv.Perm (Fin (NSC2of m))),
      mutateSeq ks (quiverOfSC2m v fun a => fRow v (Pi.single a 1)) =
        relabel π (quiverOfSC2m v fun a => fRow v (L *ᵥ Pi.single a 1)) ∧ ks.length ≤ 4 * l.length := by
  have hE := ehyp_EmatQ v hv
  have hD : Dof (EmatQ v) = DmatQ v := (DmatQ_eq_Dof v hv).symm
  have hfix := mutEquivFixG_MSC_of_pairs_len hE.skew EmatQ_blk noMark_mateAnti (fun e => e.elim) FSC2_skew
    (X := fun a => fRow v (Pi.single a 1)) (Y := fun a => fRow v (L *ᵥ Pi.single a 1))
    (fun l' c i => by
      rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv)]
      exact fRow_anti v _ i) l.reverse (fun c => by
      rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv), List.reverse_reverse, hl])
  have hp2 : ∀ f, 0 < p2 m f := fun f => by obtain ⟨r, hr⟩ := p2_odd (m := m) f; omega
  obtain ⟨ks, π, hlen, hks⟩ := hfix
  have hpos := lamG_pos (α := Kp (Fin m × Bool)) hp2
  have hone : ∀ k ∈ ks.map (Sum.inl : Kp (Fin m × Bool) → ISC2 m), lamG (p2 m) k = 1 := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    rfl
  have hinv : ∀ i : ISC2 m, lamG (p2 m) ((π.sumCongr 1) i) = lamG (p2 m) i := by
    intro i; rcases i with x | f <;> rfl
  have hscaled : gmutateSeq (ks.map Sum.inl) (scale (lamG (p2 m)) (MSC (EmatQ v) (noMark m)
      (fun a => fRow v (Pi.single a 1)) FSC2)) = grelabel (π.sumCongr 1) (scale (lamG (p2 m))
        (MSC (EmatQ v) (noMark m) (fun a => fRow v (L *ᵥ Pi.single a 1)) FSC2)) := by
    rw [gmutateSeq_scale hpos hone, hks, grelabel_scale hinv]
  refine ⟨(ks.map Sum.inl).map (eSC2g m), (eSC2g m).permCongr (π.sumCongr 1), ?_, ?_⟩
  · show mutateSeq _ (reindex (eSC2g m) (eSC2g m) _) = relabel _ (reindex (eSC2g m) (eSC2g m) _)
    rw [← reindex_gmutateSeq, hscaled, reindex_grelabel]
  · simp only [List.length_map]; simpa using hlen

end Inst

section T1

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- **Full moves with lengths for a presentation**: a word of `ℓ` reflections with product `L_u` gives a mutation
word of length `≤ 4ℓ` from the source to the target of `u`. -/
theorem mutate_len_of_refl (u : WordProblem.Word (k + 1)) (l : List (Fin (mTP rels)))
    (hl : (l.map fun i => refl (ρ.vTP rels i)).prod = ρ.LTP rels u) :
    ∃ (ks : List (Fin (NSC2 rels))) (π : Equiv.Perm (Fin (NSC2 rels))),
      mutateSeq ks (quiverOfSC2 ρ rels (XTP ρ rels)) = relabel π (quiverOfSC2 ρ rels (YTP ρ rels u)) ∧
        ks.length ≤ 4 * l.length :=
  mutate_len_of_refl_SC2m (ρ.frameHyp_vTP rels) l hl

end T1

end Tang
