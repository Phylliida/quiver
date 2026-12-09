import QuiverMutation.COQ4.Ex107Data

/-! # [FN, Example 10.7]: the theorems (data and kernel computations in `Ex107Data`). -/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial SimpleGraph QuiverMutation.COQ2
  QuiverMutation.COQ3

/-! ### The 47 trees and the 37 unique Alexander polynomials -/

/-- **[FN, Example 10.7]** There are 47 pairwise non-isomorphic trees on 9 vertices
(`treeList 9`, with every tree on nine vertices isomorphic to one of them). -/
theorem fn_ex_10_7_trees :
    (treeList 9).length = 47 ∧ (treeList 9).Nodup ∧ (∀ T ∈ treeList 9, (parGraph 9 T).IsTree) ∧
    (∀ T ∈ treeList 9, ∀ T' ∈ treeList 9, Nonempty (parGraph 9 T ≃g parGraph 9 T') → T = T') ∧
    (∀ G : SimpleGraph (Fin 9), G.IsTree → ∃ T ∈ treeList 9, Nonempty (G ≃g parGraph 9 T)) := by
  refine ⟨by decide, by decide +kernel, fun T hT => ?_, fun T hT T' hT' h =>
    treeList_noniso (by norm_num) hT hT' h, fun G hG => tree_classification (by norm_num) G hG⟩
  obtain ⟨hl, hv⟩ := treeList_valid 9 (by norm_num) T hT
  exact parGraph_isTree 8 T (by omega) hv

lemma uniq37 : ((treeList 9).filter (fun T => decide (∀ T' ∈ treeList 9, T' ≠ T →
    treePoly 9 T' ≠ treePoly 9 T))).length = 37 := by decide +kernel

open Classical in
/-- **[FN, Example 10.7]** "37 trees give rise to tree quivers with unique Alexander polynomials":
the Alexander polynomial of every tree quiver whose underlying tree is (isomorphic to)
`parGraph 9 T`, `T ∈ treeList 9`, is `toPoly (treePoly 9 T)` for every cyclic (linear) ordering, and
exactly 37 of the 47 trees `T ∈ treeList 9` have a polynomial different from those of all the other
trees. -/
theorem fn_ex_10_7_unique :
    (∀ T ∈ treeList 9, ∀ B : Mat 9, IsSkew B → (∀ a b, |B a b| ≤ 1) →
      Nonempty (ugraph B ≃g parGraph 9 T) →
      ∀ o : Equiv.Perm (Fin 9), alexPoly (companionAt B o) = toPoly (treePoly 9 T)) ∧
    ((treeList 9).filter (fun T => decide (∀ T' ∈ treeList 9, T' ≠ T →
      toPoly (treePoly 9 T') ≠ toPoly (treePoly 9 T)))).length = 37 := by
  refine ⟨fun T hT B hB h1 ⟨φ⟩ o =>
    alexPoly_eq_treePoly hB h1 (treeList_valid 9 (by norm_num) T hT).2 φ o, ?_⟩
  have : (treeList 9).filter (fun T => decide (∀ T' ∈ treeList 9, T' ≠ T →
      toPoly (treePoly 9 T') ≠ toPoly (treePoly 9 T))) =
      (treeList 9).filter (fun T => decide (∀ T' ∈ treeList 9, T' ≠ T →
        treePoly 9 T' ≠ treePoly 9 T)) := by
    apply List.filter_congr
    intro T hT
    apply decide_eq_decide.2
    apply forall₂_congr
    intro T' hT'
    apply imp_congr_right
    intro _
    constructor
    · intro h e; exact h (congrArg toPoly e)
    · intro h e
      exact h (eq_of_toPoly_eq (by rw [treePoly_length 9 (by norm_num) T' hT',
        treePoly_length 9 (by norm_num) T hT]) e)
  rw [this]
  exact uniq37

/-! ### The five collision pairs -/

/-- **[FN, Example 10.7, Figures 2–3]** The five pairs `(figL k, figR k)` are tree quivers with
non-isomorphic underlying trees and the displayed common Alexander polynomial `figPoly k` (for all
cyclic orderings); any two tree quivers on nine vertices with equal Alexander polynomials have
isomorphic underlying trees or are (in some order) isomorphic to one of the five pairs; the ten
trees are pairwise non-isomorphic. -/
theorem fn_ex_10_7_pairs :
    (∀ k : Fin 5, IsTreeQuiver (figL k) ∧ IsTreeQuiver (figR k) ∧
      IsEmpty (ugraph (figL k) ≃g ugraph (figR k)) ∧
      ∀ o o' : Equiv.Perm (Fin 9), alexPoly (companionAt (figL k) o) = figPoly k ∧
        alexPoly (companionAt (figR k) o') = figPoly k) ∧
    (∀ B B' : Mat 9, IsTreeQuiver B → IsTreeQuiver B' → ∀ o o' : Equiv.Perm (Fin 9),
      alexPoly (companionAt B o) = alexPoly (companionAt B' o') →
      Nonempty (ugraph B ≃g ugraph B') ∨ ∃ k : Fin 5,
        (Nonempty (ugraph B ≃g ugraph (figL k)) ∧ Nonempty (ugraph B' ≃g ugraph (figR k))) ∨
        (Nonempty (ugraph B ≃g ugraph (figR k)) ∧ Nonempty (ugraph B' ≃g ugraph (figL k)))) ∧
    (∀ k l : Fin 5, (Nonempty (ugraph (figL k) ≃g ugraph (figL l)) → k = l) ∧
      (Nonempty (ugraph (figR k) ≃g ugraph (figR l)) → k = l) ∧
      IsEmpty (ugraph (figL k) ≃g ugraph (figR l))) := by
  have nonisoLR : ∀ k l : Fin 5, IsEmpty (ugraph (figL k) ≃g ugraph (figR l)) := by
    intro k l
    refine ⟨fun φ => ?_⟩
    obtain ⟨ψL⟩ := figL_iso k
    obtain ⟨ψR⟩ := figR_iso l
    exact figTree_ne k l (treeList_noniso (by norm_num) (figTree_mem k).1 (figTree_mem l).2
      ⟨(ψL.symm.trans φ).trans ψR⟩)
  refine ⟨fun k => ⟨?_, ?_, nonisoLR k k, fun o o' => ⟨?_, ?_⟩⟩, ?_, fun k l => ⟨?_, ?_, nonisoLR k l⟩⟩
  · exact isTreeQuiver_of_iso (fig_skew k).1 (fig_abs k).1 (figTree_valid k).1.1
      (figTree_valid k).1.2 (figL_iso k)
  · exact isTreeQuiver_of_iso (fig_skew k).2 (fig_abs k).2 (figTree_valid k).2.1
      (figTree_valid k).2.2 (figR_iso k)
  · rw [alexPoly_eq_treePoly (fig_skew k).1 (fig_abs k).1 (figTree_valid k).1.2
      (Classical.choice (figL_iso k)) o, (fig_treePoly k).1, toPoly_figList]
  · rw [alexPoly_eq_treePoly (fig_skew k).2 (fig_abs k).2 (figTree_valid k).2.2
      (Classical.choice (figR_iso k)) o', (fig_treePoly k).2, toPoly_figList]
  · intro B B' hB hB' o o' h
    obtain ⟨T, hT, ⟨φ⟩⟩ := tree_classification (by norm_num) _ hB.2.2
    obtain ⟨T', hT', ⟨φ'⟩⟩ := tree_classification (by norm_num) _ hB'.2.2
    obtain ⟨_, hvT⟩ := treeList_valid 9 (by norm_num) T hT
    obtain ⟨_, hvT'⟩ := treeList_valid 9 (by norm_num) T' hT'
    rw [alexPoly_eq_treePoly hB.1 hB.2.1 hvT φ o,
      alexPoly_eq_treePoly hB'.1 hB'.2.1 hvT' φ' o'] at h
    have hl := eq_of_toPoly_eq (by rw [treePoly_length 9 (by norm_num) T hT,
      treePoly_length 9 (by norm_num) T' hT']) h
    rcases collide9 T hT T' hT' hl with rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨φ.trans φ'.symm⟩
    · obtain ⟨ψL⟩ := figL_iso k
      obtain ⟨ψR⟩ := figR_iso k
      exact Or.inr ⟨k, Or.inl ⟨⟨φ.trans ψL.symm⟩, ⟨φ'.trans ψR.symm⟩⟩⟩
    · obtain ⟨ψL⟩ := figL_iso k
      obtain ⟨ψR⟩ := figR_iso k
      exact Or.inr ⟨k, Or.inr ⟨⟨φ.trans ψR.symm⟩, ⟨φ'.trans ψL.symm⟩⟩⟩
  · rintro ⟨φ⟩
    obtain ⟨ψk⟩ := figL_iso k
    obtain ⟨ψl⟩ := figL_iso l
    exact figTreeL_inj k l (treeList_noniso (by norm_num) (figTree_mem k).1 (figTree_mem l).1
      ⟨(ψk.symm.trans φ).trans ψl⟩)
  · rintro ⟨φ⟩
    obtain ⟨ψk⟩ := figR_iso k
    obtain ⟨ψl⟩ := figR_iso l
    exact figTreeR_inj k l (treeList_noniso (by norm_num) (figTree_mem k).2 (figTree_mem l).2
      ⟨(ψk.symm.trans φ).trans ψl⟩)

/-- **[FN, Example 10.7]** The factorizations displayed in Figures 2–3. -/
theorem fn_ex_10_7_factor :
    figPoly 0 = (X ^ 6 + X ^ 5 - X ^ 4 - X ^ 2 + X + 1) * (X ^ 2 - X + 1) * (X - 1) ∧
    figPoly 1 = (X ^ 2 + 3 * X + 1) * (X ^ 2 - X + 1) * (X ^ 2 + 1) * (X - 1) ^ 3 ∧
    figPoly 2 = (X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1) * (X - 1) ^ 3 ∧
    figPoly 3 = (X ^ 8 - 2 * X ^ 6 + 4 * X ^ 5 - 4 * X ^ 4 + 4 * X ^ 3 - 2 * X ^ 2 + 1) * (X - 1) ∧
    figPoly 4 = (X ^ 4 + 2 * X ^ 3 + 2 * X + 1) * (X ^ 2 + 1) * (X - 1) ^ 3 := by
  simp only [figPoly]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- **Erratum to [FN, Figure 3]**: the right quiver of the third pair as typeset (`fig3cRdrawn`, with
`b₅ → a₅`) is a tree quiver whose Alexander polynomial (for every cyclic ordering) is
`t⁹ - t⁸ - t⁷ + 4t⁶ - 7t⁵ + 7t⁴ - 4t³ + t² + t - 1`, not the displayed one; its tree is not isomorphic
to any of the ten trees of Figures 2–3 (it is the corrected `fig3cR`, with `b₅ → a₄`, that has the
displayed polynomial). -/
theorem fig3_drawn_erratum :
    IsTreeQuiver fig3cRdrawn ∧
    (∀ o : Equiv.Perm (Fin 9), alexPoly (companionAt fig3cRdrawn o) =
      X ^ 9 - X ^ 8 - X ^ 7 + 4 * X ^ 6 - 7 * X ^ 5 + 7 * X ^ 4 - 4 * X ^ 3 + X ^ 2 + X - 1) ∧
    (∀ o : Equiv.Perm (Fin 9), alexPoly (companionAt fig3cRdrawn o) ≠ figPoly 4) ∧
    (∀ k : Fin 5, IsEmpty (ugraph fig3cRdrawn ≃g ugraph (figL k)) ∧
      IsEmpty (ugraph fig3cRdrawn ≃g ugraph (figR k))) := by
  have hiso : Nonempty (ugraph fig3cRdrawn ≃g parGraph 9 [0, 0, 0, 1, 1, 2, 3, 6]) :=
    iso_of_perm (σ := [4, 1, 0, 5, 2, 3, 6, 7, 8]) (by decide) (by decide) (by decide)
      (by decide +kernel)
  have hsk : IsSkew fig3cRdrawn := by unfold IsSkew; decide +kernel
  have hab : ∀ a b, |fig3cRdrawn a b| ≤ 1 := by decide +kernel
  have hv : ValidPar 9 [0, 0, 0, 1, 1, 2, 3, 6] := by decide
  have hmem : [0, 0, 0, 1, 1, 2, 3, 6] ∈ treeList 9 := by decide +kernel
  have hlist : treePoly 9 [0, 0, 0, 1, 1, 2, 3, 6] = [-1, 1, 1, -4, 7, -7, 4, -1, -1, 1] := by
    decide +kernel
  have hΔ : ∀ o : Equiv.Perm (Fin 9), alexPoly (companionAt fig3cRdrawn o) =
      toPoly [-1, 1, 1, -4, 7, -7, 4, -1, -1, 1] := fun o => by
    rw [alexPoly_eq_treePoly hsk hab hv (Classical.choice hiso) o, hlist]
  refine ⟨isTreeQuiver_of_iso hsk hab rfl hv hiso, fun o => ?_, fun o h => ?_, fun k => ⟨⟨fun φ => ?_⟩, ⟨fun φ => ?_⟩⟩⟩
  · rw [hΔ]; simp; ring
  · rw [hΔ, ← toPoly_figList] at h
    have he := eq_of_toPoly_eq (l := [-1, 1, 1, -4, 7, -7, 4, -1, -1, 1]) (r := figList 4)
      (by decide) h
    exact absurd he (by decide)
  · obtain ⟨ψ⟩ := hiso
    obtain ⟨ψL⟩ := figL_iso k
    have hne : ∀ k : Fin 5, [0, 0, 0, 1, 1, 2, 3, 6] ≠ figTreeL k := by decide
    exact hne k (treeList_noniso (by norm_num) hmem (figTree_mem k).1 ⟨(ψ.symm.trans φ).trans ψL⟩)
  · obtain ⟨ψ⟩ := hiso
    obtain ⟨ψR⟩ := figR_iso k
    have hne : ∀ k : Fin 5, [0, 0, 0, 1, 1, 2, 3, 6] ≠ figTreeR k := by decide
    exact hne k (treeList_noniso (by norm_num) hmem (figTree_mem k).2 ⟨(ψ.symm.trans φ).trans ψR⟩)

/-! ### Figure 2: Alexander lattices `𝐝₈` and non-conjugacy -/

lemma lattice_cong2 {B : Mat 9} (hB : IsSkew B) (hF : IsForest B)
    (ha : ∀ r c : Fin 9, (2 : ℤ) ∣ linL w107a (minorL (companion B) r c))
    (hb : ∀ r c : Fin 9, (2 : ℤ) ∣ linL w107b (minorL (companion B) r c))
    (o : Equiv.Perm (Fin 9)) : ∀ f ∈ alexLattice (companionAt B o) 8, Cong2 f := by
  intro f hf
  rw [alexLattice_forest hB hF] at hf
  exact (cong2_iff f).2 ⟨alexLattice_dvd _ _ _ ha f hf, alexLattice_dvd _ _ _ hb f hf⟩

lemma lattice_not_cong2 {B : Mat 9} (hB : IsSkew B) (hF : IsForest B)
    (h : ¬ (2 : ℤ) ∣ linL w107a (minorL (companion B) 0 0)) (o : Equiv.Perm (Fin 9)) :
    ∃ f ∈ alexLattice (companionAt B o) 8, ¬ Cong2 f := by
  refine ⟨toPoly (minorL (companion B) 0 0), ?_, ?_⟩
  · rw [alexLattice_forest hB hF]; exact minor_mem_alexLattice _ 0 0
  · rw [cong2_iff, linP_toPoly]; exact fun h' => h h'.1

lemma not_conj_of_cong2 {B B' : Mat 9} {o o' : Equiv.Perm (Fin 9)}
    (h1 : ∀ f ∈ alexLattice (companionAt B o) 8, Cong2 f)
    (h2 : ∃ f ∈ alexLattice (companionAt B' o') 8, ¬ Cong2 f) :
    alexLattice (companionAt B o) 8 ≠ alexLattice (companionAt B' o') 8 ∧
      ¬ IntConj (cosquare (companionAt B o)) (cosquare (companionAt B' o')) ∧
      ¬ IntConj (cosquare (companionAt B' o')) (cosquare (companionAt B o)) := by
  have hne : alexLattice (companionAt B o) 8 ≠ alexLattice (companionAt B' o') 8 := by
    intro he
    obtain ⟨f, hf, hnot⟩ := h2
    rw [← he] at hf
    exact hnot (h1 f hf)
  refine ⟨hne, fun hc => hne ?_, fun hc => hne ?_⟩
  · exact (fn_prop_8_6 (companion_isUnitri _) (companion_isUnitri _) hc 8).symm
  · exact fn_prop_8_6 (companion_isUnitri _) (companion_isUnitri _) hc 8

/-- **[FN, Example 10.7, Figure 2]** In each pair of Figure 2, the polynomials of one of the two
Alexander lattices `𝐝₈(Q, t)` (the right one for the first pair, the left one for the second), but
not those of the other, satisfy `c₀ + c₃ + c₆ ≡ c₁ + c₄ + c₇ ≡ c₂ + c₅ + c₈ mod 2` (for all cyclic
orderings); consequently the lattices differ and the cosquares are not conjugate in `GL(9, ℤ)`. -/
theorem fn_ex_10_7_fig2 (o o' : Equiv.Perm (Fin 9)) :
    ((∀ f ∈ alexLattice (companionAt fig2aR o) 8, Cong2 f) ∧
      (∃ f ∈ alexLattice (companionAt fig2aL o') 8, ¬ Cong2 f) ∧
      ¬ IntConj (cosquare (companionAt fig2aL o')) (cosquare (companionAt fig2aR o))) ∧
    ((∀ f ∈ alexLattice (companionAt fig2bL o) 8, Cong2 f) ∧
      (∃ f ∈ alexLattice (companionAt fig2bR o') 8, ¬ Cong2 f) ∧
      ¬ IntConj (cosquare (companionAt fig2bL o)) (cosquare (companionAt fig2bR o'))) := by
  have a1 := lattice_cong2 (fig_skew 0).2 (figR_forest 0) fig2aR_minors_a fig2aR_minors_b o
  have a2 := lattice_not_cong2 (fig_skew 0).1 (figL_forest 0) fig2aL_minor00 o'
  have b1 := lattice_cong2 (fig_skew 1).1 (figL_forest 1) fig2bL_minors_a fig2bL_minors_b o
  have b2 := lattice_not_cong2 (fig_skew 1).2 (figR_forest 1) fig2bR_minor00 o'
  exact ⟨⟨a1, a2, (not_conj_of_cong2 a1 a2).2.2⟩, ⟨b1, b2, (not_conj_of_cong2 b1 b2).2.1⟩⟩

/-! ### Figure 3: conjugate cosquares -/

lemma conj_all {B B' : Mat 9} (hB : IsSkew B) (hF : IsForest B) (hB' : IsSkew B')
    (hF' : IsForest B') (h : IntConj (cosquare (companion B)) (cosquare (companion B')))
    (o o' : Equiv.Perm (Fin 9)) :
    IntConj (cosquare (companionAt B o)) (cosquare (companionAt B' o')) ∧
      ∀ k, alexLattice (companionAt B o) k = alexLattice (companionAt B' o') k := by
  have hc : IntConj (cosquare (companionAt B o)) (cosquare (companionAt B' o')) :=
    IntConj.trans' (IntConj.trans' (cosquare_conj_forest hB hF o).symm h)
      (cosquare_conj_forest hB' hF' o')
  exact ⟨hc, fun k => (fn_prop_8_6 (companion_isUnitri _) (companion_isUnitri _) hc k).symm⟩

/-- **[FN, Example 10.7, Figure 3]** For each of the three pairs of Figure 3 (with the corrected
third right quiver `fig3cR`), the cosquares of the unipotent companions are conjugate in
`GL(9, ℤ)` (for all cyclic orderings), and hence the Alexander lattices coincide. -/
theorem fn_ex_10_7_fig3 (o o' : Equiv.Perm (Fin 9)) :
    (IntConj (cosquare (companionAt fig3aL o)) (cosquare (companionAt fig3aR o')) ∧
      ∀ k, alexLattice (companionAt fig3aL o) k = alexLattice (companionAt fig3aR o') k) ∧
    (IntConj (cosquare (companionAt fig3bL o)) (cosquare (companionAt fig3bR o')) ∧
      ∀ k, alexLattice (companionAt fig3bL o) k = alexLattice (companionAt fig3bR o') k) ∧
    (IntConj (cosquare (companionAt fig3cL o)) (cosquare (companionAt fig3cR o')) ∧
      ∀ k, alexLattice (companionAt fig3cL o) k = alexLattice (companionAt fig3cR o') k) := by
  obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩ := fig3_cosq
  obtain ⟨ca, cb, cc⟩ := fig3_conj
  refine ⟨conj_all (fig_skew 2).1 (figL_forest 2) (fig_skew 2).2 (figR_forest 2) ?_ o o',
    conj_all (fig_skew 3).1 (figL_forest 3) (fig_skew 3).2 (figR_forest 3) ?_ o o',
    conj_all (fig_skew 4).1 (figL_forest 4) (fig_skew 4).2 (figR_forest 4) ?_ o o'⟩
  · show IntConj (cosquare (companion fig3aL)) (cosquare (companion fig3aR))
    rw [ha1, ha2]; exact ca
  · show IntConj (cosquare (companion fig3bL)) (cosquare (companion fig3bR))
    rw [hb1, hb2]; exact cb
  · show IntConj (cosquare (companion fig3cL)) (cosquare (companion fig3cR))
    rw [hc1, hc2]; exact cc

end QuiverMutation.COQ4
