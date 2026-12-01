import QuiverMutation.Ren.Main
import QuiverMutation.KLR.Bridge

/-!
# From Ren's `2/3` universal group to an undecidable quiver with 100 vertices (Ren port, milestone R3)

This file is new (not backported). It bridges the backported Small-Groups library (`QuiverMutation/Ren/`,
MIT License, © 2026 SmallGroups contributors / Qiuyu Ren) to the self-cancelling stage-2 pipeline, through the
generic `Tang.undecidable_quiver_of_rels` of the KLR bridge (`QuiverMutation/KLR/Bridge.lean`):

* `renRelsOfFP`, `ren_wordProblem_iff_isTrivial`: Ren's `FP.wordProblem` is our `WordProblem.IsTrivial` for
  `List.ofFn P.relator`;
* `ren_isTrivial_undecidable`: a 3-relator list on 2 generators with undecidable word problem, from
  `three_source` (the group `threePresentation Q 101` is universal, hence has undecidable word problem);
* **`ren_undecidable_quiver`**: `∃ B₀ : Mat 100, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·)`;
* `ren_torsionfree_isTrivial_undecidable`, **`ren_torsionfree_undecidable_quiver`**: the same with the
  torsion-free 4-relator group of `exists_torsion_free_two_four_with_abelianization`, giving 124 vertices.
-/

namespace Tang

open QuiverMutation WordProblem Exec

/-- The relator list of a Ren presentation on two generators. -/
def renRelsOfFP {r : ℕ} (P : Ren.SmallPresentationStatements.FP 2 r) : List (Word 2) :=
  List.ofFn P.relator

theorem renRelsOfFP_length {r : ℕ} (P : Ren.SmallPresentationStatements.FP 2 r) :
    (renRelsOfFP P).length = r :=
  List.length_ofFn

/-- Ren's word problem is ours. -/
theorem ren_wordProblem_iff_isTrivial {r : ℕ} (P : Ren.SmallPresentationStatements.FP 2 r) (w : Word 2) :
    P.wordProblem w ↔ IsTrivial (renRelsOfFP P) w := by
  unfold Ren.SmallPresentationStatements.FP.wordProblem IsTrivial
  rw [PresentedGroup.mk_eq_one_iff]
  have e : P.relSet = {g | ∃ r ∈ renRelsOfFP P, FreeGroup.mk r = g} := by
    ext g
    simp only [Ren.SmallPresentationStatements.FP.relSet, Set.mem_range, Set.mem_setOf_eq, renRelsOfFP,
      List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨P.relator i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  rw [e]

/-- Transfer of undecidability from Ren's word problem to a relator list. -/
theorem ren_isTrivial_undecidable_of {r : ℕ} (P : Ren.SmallPresentationStatements.FP 2 r)
    (hP : ¬ ComputablePred P.wordProblem) :
    ∃ rels : List (Word 2), rels.length = r ∧ ¬ ComputablePred (fun u : Word 2 => IsTrivial rels u) :=
  ⟨renRelsOfFP P, renRelsOfFP_length P,
    fun h => hP (h.of_eq fun w => (ren_wordProblem_iff_isTrivial P w).symm)⟩

/-- **A 2-generator 3-relator relator list with undecidable word problem** (Ren's universal group
`threePresentation Q 101`). -/
theorem ren_isTrivial_undecidable :
    ∃ rels : List (Word 2), rels.length = 3 ∧ ¬ ComputablePred (fun u : Word 2 => IsTrivial rels u) := by
  obtain ⟨Q, _hQ, hU⟩ := Ren.SmallPresentationStatements.three_source
  exact ren_isTrivial_undecidable_of (Ren.SmallPresentationStatements.threePresentation Q 101)
    (hU.wordProblem_undecidable Ren.SmallPresentationStatements.StructuralObligations.exists_undecidable_word_problem)

/-- **A 2-generator 4-relator relator list with undecidable word problem whose group is torsion-free**
(Ren's `exists_torsion_free_two_four_with_abelianization`; only undecidability is used here). -/
theorem ren_torsionfree_isTrivial_undecidable :
    ∃ rels : List (Word 2), rels.length = 4 ∧ ¬ ComputablePred (fun u : Word 2 => IsTrivial rels u) := by
  obtain ⟨P, _hT, hW, _⟩ :=
    Ren.SmallPresentationStatements.exists_torsion_free_two_four_with_abelianization
  exact ren_isTrivial_undecidable_of P hW

private lemma ren_transport_size {N N' : ℕ} (h : N = N')
    (hB : ∃ B₀ : Mat N, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)) :
    ∃ B₀ : Mat N', IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N' => MutEquiv B₀ B) := by
  subst h; exact hB

/-- **An explicit-size undecidable mutation class: 100 vertices** (Ren's `2/3` universal group, self-cancelling
stage 2 on its two-generator presentation). -/
theorem ren_undecidable_quiver :
    ∃ B₀ : Mat 100, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 100 => MutEquiv B₀ B) := by
  obtain ⟨rels, hlen, hund⟩ := ren_isTrivial_undecidable
  have hN : NSC2 (twoGenRels rels) = 100 := by rw [NSC2_twoGen, hlen]
  exact ren_transport_size hN ⟨srcQSC2two rels, undecidable_quiver_of_rels rels hund⟩

/-- **An explicit-size undecidable mutation class: 124 vertices**, from Ren's torsion-free `2/4` group. -/
theorem ren_torsionfree_undecidable_quiver :
    ∃ B₀ : Mat 124, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 124 => MutEquiv B₀ B) := by
  obtain ⟨rels, hlen, hund⟩ := ren_torsionfree_isTrivial_undecidable
  have hN : NSC2 (twoGenRels rels) = 124 := by rw [NSC2_twoGen, hlen]
  exact ren_transport_size hN ⟨srcQSC2two rels, undecidable_quiver_of_rels rels hund⟩

end Tang
