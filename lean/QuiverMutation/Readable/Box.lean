import QuiverMutation.DecideExp
import QuiverMutation.SmallFinite
import QuiverMutation.Axioms.FiniteType

/-!
# The box search for the finite/affine branch

Shared by the readable procedure (`Readable/`) and the frames procedure (`Frames/`).
* `BoxYes B`: the breadth-first search inside the box `|b_ij| ≤ 2` (`reach 2 B`) reaches an acyclic quiver.
* `boxYes_sound`: then `B` is mutation-acyclic (`exists_seq_of_mem_reach`).
* `acyclic_seed`: a mutation-acyclic `B` has an upper labelled acyclic quiver in its class, with mutation sequences
  both ways.
* `entries_le_two` (**(F)**): if that quiver has a positive semidefinite Cartan form, every quiver of the class has
  entries `≤ 2` (`weights_le_two_of_psd`), so the box search succeeds (`boxYes_of_le_two`).
-/

namespace QuiverMutation.Readable

open Matrix

variable {n : ℕ}

/-- **The box search succeeds**: the breadth-first search inside `|b_ij| ≤ 2` reaches an acyclic quiver. -/
def BoxYes (B : Mat n) : Prop := ∃ M ∈ reach 2 B, IsAcyclic M

/-- **A successful box search proves mutation-acyclicity** (every element of `reach` is a mutation of `B`). -/
theorem boxYes_sound {B : Mat n} (h : BoxYes B) : MutationAcyclic B := by
  obtain ⟨M, hM, hac⟩ := h
  obtain ⟨l, rfl⟩ := exists_seq_of_mem_reach hM
  exact ⟨l, hac⟩

/-! ### From mutation-acyclicity to an acyclic upper labelled seed -/

/-- An upper labelled acyclic quiver in the class of a mutation-acyclic `B`, with mutation sequences both ways. -/
lemma acyclic_seed {B : Mat n} (hB : IsSkew B) (h : MutationAcyclic B) :
    ∃ (Q0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)) (ks' : List (Fin n))
      (π' : Equiv.Perm (Fin n)), IsSkew Q0 ∧ UpperLabelled Q0 ∧ mutateSeq ks Q0 = relabel π B ∧
      mutateSeq ks' B = relabel π' Q0 := by
  obtain ⟨ks0, σ0, hup⟩ := h
  refine ⟨relabel σ0 (mutateSeq ks0 B), ks0.reverse.map σ0.symm, σ0, ks0, σ0.symm,
    fun i j => mutateSeq_isSkew ks0 hB (σ0 i) (σ0 j), hup, ?_, (relabel_symm σ0 _).symm⟩
  rw [← relabel_mutateSeq, List.map_map, Equiv.self_comp_symm, List.map_id, mutateSeq_reverse]

/-! ### (F) The finite/affine branch -/

/-- **(F) In a class with an acyclic quiver of positive semidefinite Cartan form, all entries are `≤ 2`.** -/
theorem entries_le_two {B Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) (hpsd : IsPSD (cartan Q0))
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks Q0 = relabel π B) :
    ∀ (l : List (Fin n)) (i j : Fin n), |mutateSeq l B i j| ≤ 2 := by
  intro l i j
  have h := relabel_mutateSeq π (l.map π.symm) B
  rw [List.map_map, Equiv.self_comp_symm, List.map_id, ← hks, ← mutateSeq_append] at h
  have := weights_le_two_of_psd hskew hup hpsd (ks ++ l.map π.symm) (π.symm i) (π.symm j)
  rw [← h, relabel_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact this

/-- If the whole class of `B` stays in the box `|b_ij| ≤ 2`, every mutation of `B` is reached by the box search. -/
lemma boxReach_of_le_two {B : Mat n} (h : ∀ (l : List (Fin n)) (i j : Fin n), |mutateSeq l B i j| ≤ 2) :
    ∀ l : List (Fin n), BoxReach 2 B (mutateSeq l B) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact BoxReach.refl (mem_matBox.2 fun i j => by exact_mod_cast h [] i j)
  | append_singleton l k ih =>
    have hk : mutateSeq (l ++ [k]) B = mutate k (mutateSeq l B) := by
      rw [mutateSeq_append]; rfl
    rw [hk]
    exact ih.step k (mem_matBox.2 fun i j => by rw [← hk]; exact_mod_cast h (l ++ [k]) i j)

/-- **(F) The box search succeeds** on a mutation-acyclic class with all entries `≤ 2`. -/
theorem boxYes_of_le_two {B : Mat n} (h : ∀ (l : List (Fin n)) (i j : Fin n), |mutateSeq l B i j| ≤ 2)
    (hma : MutationAcyclic B) : BoxYes B := by
  obtain ⟨ks, hac⟩ := hma
  exact ⟨mutateSeq ks B, mem_reach (boxReach_of_le_two h ks), hac⟩

end QuiverMutation.Readable
