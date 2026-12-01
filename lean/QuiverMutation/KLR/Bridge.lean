import QuiverMutation.KLR.Main
import QuiverMutation.Tang.ComputabilitySC2
import QuiverMutation.Tang.MainS
import QuiverMutation.Exec.PerProgramSC2

/-!
# From Kegel–Li–Ren's `3/9` group to an undecidable quiver with 244 vertices (KLR port, milestone A2)

This file is new (not backported). It bridges the backported Kegel–Li–Ren library (`QuiverMutation/KLR/`,
MIT License, © 2026 Qiuyu Ren) to the self-cancelling stage-2 pipeline (`Tang/InstanceSC2.lean`,
`Exec/PerProgramSC2.lean`):

* `wordProblem_iff_isTrivial`: their `FP.wordProblem` is our `WordProblem.IsTrivial` for `List.ofFn P.relator`;
* `klr_isTrivial_undecidable`: a 9-relator list on 3 generators with undecidable word problem;
* `undecidable_quiver_of_rels`: for any relator list with undecidable word problem, the stage-2 source quiver
  of its two-generator presentation has undecidable mutation class (many-one reduction
  `u ↦ tgtQSC2two rels u`, computable by `primrec_quiverOfSC2_YTP` and `primrec_twoGenWord`);
* **`klr_undecidable_quiver`**: `∃ B₀ : Mat 244, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·)`.
-/

namespace Tang

open QuiverMutation WordProblem Exec

/-- The relator list of a `3/9` presentation. -/
def relsOfFP (P : Undecidability.FP 3 9) : List (Word 3) := List.ofFn P.relator

theorem relsOfFP_length (P : Undecidability.FP 3 9) : (relsOfFP P).length = 9 := List.length_ofFn

/-- Their word problem is ours. -/
theorem wordProblem_iff_isTrivial (P : Undecidability.FP 3 9) (w : Word 3) :
    P.wordProblem w ↔ IsTrivial (relsOfFP P) w := by
  unfold Undecidability.FP.wordProblem IsTrivial
  rw [PresentedGroup.mk_eq_one_iff]
  have e : P.relSet = {g | ∃ r ∈ relsOfFP P, FreeGroup.mk r = g} := by
    ext g
    simp only [Undecidability.FP.relSet, Set.mem_range, Set.mem_setOf_eq, relsOfFP, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨P.relator i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  rw [e]

/-- **A 3-generator 9-relator relator list with undecidable word problem** (Kegel–Li–Ren). -/
theorem klr_isTrivial_undecidable :
    ∃ rels : List (Word 3), rels.length = 9 ∧ ¬ ComputablePred (fun u : Word 3 => IsTrivial rels u) := by
  obtain ⟨P, hP⟩ :=
    Undecidability.exists_three_generator_nine_relator_group_with_unsolvable_word_problem
  exact ⟨relsOfFP P, relsOfFP_length P,
    fun h => hP (h.of_eq fun w => (wordProblem_iff_isTrivial P w).symm)⟩

/-- The stage-2 target quivers of the two-generator presentation are computable in the input word. -/
theorem tgtQSC2two_computable {k : ℕ} (rels : List (Word k)) :
    Computable fun u : Word k => tgtQSC2two rels u :=
  ((primrec_quiverOfSC2_YTP (repNP 1) (twoGenRels rels)).comp (primrec_twoGenWord k)).to_comp

/-- **Undecidable word problem ⇒ undecidable mutation class** of the stage-2 source quiver. -/
theorem undecidable_quiver_of_rels {k : ℕ} (rels : List (Word k))
    (h : ¬ ComputablePred (fun u : Word k => IsTrivial rels u)) :
    IsSkew (srcQSC2two rels) ∧
      ¬ ComputablePred (fun B : Mat (NSC2 (twoGenRels rels)) => MutEquiv (srcQSC2two rels) B) := by
  refine ⟨quiverOfSC2_skew _ _ _, fun hq => h ?_⟩
  have hred : (fun u : Word k => IsTrivial rels u) ≤₀
      (fun B : Mat (NSC2 (twoGenRels rels)) => MutEquiv (srcQSC2two rels) B) :=
    ⟨fun u => tgtQSC2two rels u, tgtQSC2two_computable rels,
      fun u => isTrivial_iff_mutEquivSC2two rels u⟩
  exact ComputablePred.computable_of_manyOneReducible hred hq

private lemma transport_size {N N' : ℕ} (h : N = N')
    (hB : ∃ B₀ : Mat N, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)) :
    ∃ B₀ : Mat N', IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N' => MutEquiv B₀ B) := by
  subst h; exact hB

/-- **An explicit-size undecidable mutation class: 244 vertices** (Kegel–Li–Ren's `3/9` group, two generators,
self-cancelling stage 2). -/
theorem klr_undecidable_quiver :
    ∃ B₀ : Mat 244, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 244 => MutEquiv B₀ B) := by
  obtain ⟨rels, hlen, hund⟩ := klr_isTrivial_undecidable
  have hN : NSC2 (twoGenRels rels) = 244 := by rw [NSC2_twoGen, hlen]
  exact transport_size hN ⟨srcQSC2two rels, undecidable_quiver_of_rels rels hund⟩

end Tang
