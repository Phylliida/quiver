import QuiverMutation.SimpleDesc.PhaseCostDefs

/-!
# Components by a frontier search, in `O(n²)` steps

`comp G A j = (reachStep G A)^[n] {j}` (`PhaseRule.lean`) recomputes the neighbours of the whole set in every round
(`n³` steps). The frontier search keeps the pair `(R_{k−1}, R_k)` and adds only the labels of `A` adjacent to the
new labels `R_k ∖ R_{k−1}`; since the neighbours of `R_{k−1}` already lie in `R_k`, it computes the same sets
(`frontLoop_snd`), hence `compF G A j = comp G A j` on every input (`compF_eq`). A round costs `n·|R_k ∖ R_{k−1}|`
adjacency tests and `2n` set operations; the frontiers telescope, so the `n` rounds cost at most `3n²`
(`cost_compKC_le`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset QuiverMutation.Costed

variable {n : ℕ}

/-- One round of the frontier search on the pair `(old, new)`. -/
def frontStep (G : Mat n) (A : Finset (Fin n)) (PR : Finset (Fin n) × Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  (PR.2, PR.2 ∪ A.filter (fun l => ∃ m ∈ PR.2 \ PR.1, G l m ≠ 0))

/-- The invariant of the search: the old set lies in the new one, and its neighbours in `A` are already new. -/
def FrontInv (G : Mat n) (A : Finset (Fin n)) (PR : Finset (Fin n) × Finset (Fin n)) : Prop :=
  PR.1 ⊆ PR.2 ∧ ∀ l ∈ A, (∃ m ∈ PR.1, G l m ≠ 0) → l ∈ PR.2

lemma frontStep_eq {G : Mat n} {A : Finset (Fin n)} {PR : Finset (Fin n) × Finset (Fin n)}
    (h : FrontInv G A PR) : frontStep G A PR = (PR.2, reachStep G A PR.2) := by
  unfold frontStep reachStep
  congr 1
  ext l
  simp only [mem_union, mem_filter, mem_sdiff]
  constructor
  · rintro (hl | ⟨hlA, m, ⟨hm, -⟩, hlm⟩)
    · exact Or.inl hl
    · exact Or.inr ⟨hlA, m, hm, hlm⟩
  · rintro (hl | ⟨hlA, m, hm, hlm⟩)
    · exact Or.inl hl
    · by_cases hm1 : m ∈ PR.1
      · exact Or.inl (h.2 l hlA ⟨m, hm1, hlm⟩)
      · exact Or.inr ⟨hlA, m, ⟨hm, hm1⟩, hlm⟩

lemma frontInv_step {G : Mat n} {A : Finset (Fin n)} {PR : Finset (Fin n) × Finset (Fin n)}
    (h : FrontInv G A PR) : FrontInv G A (frontStep G A PR) := by
  rw [frontStep_eq h]
  refine ⟨subset_union_left, fun l hl ⟨m, hm, hlm⟩ => ?_⟩
  exact mem_union_right _ (mem_filter.2 ⟨hl, m, hm, hlm⟩)

lemma frontLoop_snd (G : Mat n) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (PR : Finset (Fin n) × Finset (Fin n)), FrontInv G A PR →
      ((frontStep G A)^[k] PR).2 = (reachStep G A)^[k] PR.2
  | 0, _, _ => rfl
  | k + 1, PR, h => by
    rw [Function.iterate_succ_apply, frontLoop_snd G A k _ (frontInv_step h), frontStep_eq h,
      Function.iterate_succ_apply]

lemma frontInv_init (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : FrontInv G A (∅, {j}) :=
  ⟨empty_subset _, fun _ _ ⟨_, hm, _⟩ => by simp at hm⟩

/-- The component of `j` in `A` by the frontier search (`n` rounds). -/
def compF (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : Finset (Fin n) :=
  ((frontStep G A)^[n] (∅, {j})).2

/-- **The frontier search computes the component**, on every input. -/
theorem compF_eq (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : compF G A j = comp G A j :=
  frontLoop_snd G A n _ (frontInv_init G A j)

/-- The frontier search with a step counter: a round costs `n·|new ∖ old|` adjacency tests and `2n` set
operations (difference and union). -/
def frontLoopC (G : Mat n) (A : Finset (Fin n)) :
    ℕ → Finset (Fin n) × Finset (Fin n) → Costed (Finset (Fin n) × Finset (Fin n))
  | 0, PR => pure PR
  | k + 1, PR => do
    tick (n * (PR.2 \ PR.1).card + 2 * n)
    frontLoopC G A k (frontStep G A PR)

lemma val_frontLoopC (G : Mat n) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (PR : Finset (Fin n) × Finset (Fin n)), (frontLoopC G A k PR).val = (frontStep G A)^[k] PR
  | 0, _ => rfl
  | k + 1, PR => by
    simp only [frontLoopC, val_bind, val_frontLoopC G A k, Function.iterate_succ_apply]

lemma cost_frontLoopC_le (G : Mat n) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (PR : Finset (Fin n) × Finset (Fin n)), PR.1 ⊆ PR.2 →
      (frontLoopC G A k PR).cost + n * PR.1.card ≤ n * ((frontStep G A)^[k] PR).1.card + 2 * n * k
  | 0, _, _ => by simp [frontLoopC]
  | k + 1, PR, h => by
    simp only [frontLoopC, cost_bind, cost_tick, Function.iterate_succ_apply]
    have ih := cost_frontLoopC_le G A k (frontStep G A PR) (by
      simp only [frontStep]; exact subset_union_left)
    have hc : (PR.2 \ PR.1).card + PR.1.card = PR.2.card := card_sdiff_add_card_eq_card h
    have e1 : (frontStep G A PR).1 = PR.2 := rfl
    rw [e1] at ih
    have : n * (PR.2 \ PR.1).card + n * PR.1.card = n * PR.2.card := by rw [← mul_add, hc]
    nlinarith

/-- The component by the frontier search with a step counter. -/
def compKC (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : Costed (Finset (Fin n)) := do
  let PR ← frontLoopC G A n (∅, {j})
  pure PR.2

@[simp] lemma val_compKC (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : (compKC G A j).val = comp G A j := by
  simp only [compKC, val_bind, val_pure, val_frontLoopC]
  exact compF_eq G A j

lemma cost_compKC_le (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : (compKC G A j).cost ≤ 3 * n ^ 2 := by
  simp only [compKC, cost_bind, cost_pure]
  have h := cost_frontLoopC_le G A n (∅, {j}) (empty_subset _)
  have h2 : ((frontStep G A)^[n] (∅, {j})).1.card ≤ n := (card_le_univ _).trans (by simp)
  simp only [card_empty, mul_zero, add_zero] at h
  have : n * ((frontStep G A)^[n] (∅, {j})).1.card ≤ n * n := Nat.mul_le_mul_left _ h2
  nlinarith

end QuiverMutation.SimpleDesc.Phase
