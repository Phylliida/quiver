import QuiverMutation.CompMA.SpecComp
import QuiverMutation.CompMA.ME

/-!
# Every statement of `CompMA/SpecComp.lean` is proved by the library

For each `SpecComp.specX` there is a `theorem checkX : SpecComp.specX` below, followed by `#print axioms checkX`
(only `propext`, `Classical.choice`, `Quot.sound` may appear). The bridge lemmas identify the readable definitions of
`SpecComp.lean` with the library's definitions (as in `Spec/Check.lean`).
-/

namespace SpecComp.Check

open QuiverMutation

variable {n : ℕ}

/-! ## Bridges -/

lemma sign_mul_max (x y : ℤ) :
    Int.sign x * max (x * y) 0 = max x 0 * max y 0 - max (-x) 0 * max (-y) 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx]; simp only [max_def]; split_ifs <;> nlinarith
  · simp
  · rw [Int.sign_eq_one_of_pos hx]; simp only [max_def]; split_ifs <;> nlinarith

lemma mutate_eq (k : Fin n) (B : SpecComp.Mat n) : SpecComp.mutate k B = QuiverMutation.mutate k B := by
  funext i j
  simp only [SpecComp.mutate, QuiverMutation.mutate, pos]
  split_ifs
  · rfl
  · rw [sign_mul_max]; ring

lemma mutateSeq_eq (ks : List (Fin n)) (B : SpecComp.Mat n) :
    SpecComp.mutateSeq ks B = QuiverMutation.mutateSeq ks B := by
  simp only [SpecComp.mutateSeq, QuiverMutation.mutateSeq, mutate_eq]

lemma relabel_eq (σ : Equiv.Perm (Fin n)) (B : SpecComp.Mat n) :
    SpecComp.relabel σ B = QuiverMutation.relabel σ B := rfl

lemma isSkew_iff {B : SpecComp.Mat n} : SpecComp.IsSkew B ↔ QuiverMutation.IsSkew B := Iff.rfl

lemma mutEquiv_iff {B B' : SpecComp.Mat n} : SpecComp.MutEquiv B B' ↔ QuiverMutation.MutEquiv B B' := by
  simp only [SpecComp.MutEquiv, QuiverMutation.MutEquiv, mutateSeq_eq, relabel_eq]

lemma isAcyclic_iff {B : SpecComp.Mat n} : SpecComp.IsAcyclic B ↔ QuiverMutation.IsAcyclic B := Iff.rfl

lemma mutationAcyclic_iff {B : SpecComp.Mat n} :
    SpecComp.MutationAcyclic B ↔ QuiverMutation.MutationAcyclic B := by
  simp only [SpecComp.MutationAcyclic, QuiverMutation.MutationAcyclic, mutateSeq_eq, isAcyclic_iff]

/-! ## The statements -/

theorem checkMutationAcyclicPrimrec : SpecComp.specMutationAcyclicPrimrec := fun n =>
  (CompMA.primrecPred_mutationAcyclic n).of_eq fun _ => by rw [isSkew_iff, mutationAcyclic_iff]

theorem checkMutationAcyclicDecidable : SpecComp.specMutationAcyclicDecidable := fun n =>
  (checkMutationAcyclicPrimrec n).computablePred

theorem checkMutEquivAcyclicPrimrec : SpecComp.specMutEquivAcyclicPrimrec := fun n =>
  (CompMA.primrecPred_mutEquiv_mutationAcyclic n).of_eq fun _ => by
    rw [isSkew_iff, mutationAcyclic_iff, mutEquiv_iff]

theorem checkMutEquivAcyclicDecidable : SpecComp.specMutEquivAcyclicDecidable := fun n =>
  (checkMutEquivAcyclicPrimrec n).computablePred

theorem checkMutationClassDecidable : SpecComp.specMutationClassDecidable := fun n B0 hs hma =>
  ((checkMutEquivAcyclicPrimrec n).comp (Primrec.pair (Primrec.const B0) Primrec.id)).computablePred.of_eq
    fun _ => ⟨fun h => h.2.2, fun h => ⟨hs, hma, h⟩⟩

/-! ## Axioms -/

#print axioms checkMutationAcyclicPrimrec
#print axioms checkMutationAcyclicDecidable
#print axioms checkMutEquivAcyclicPrimrec
#print axioms checkMutEquivAcyclicDecidable
#print axioms checkMutationClassDecidable

end SpecComp.Check
