import QuiverMutation.Spectral

/-!
# Mutation preserves connectedness

An arrow `i — j` of `B` is still an arrow of `μ_k B`, unless the correction term cancels it, in which
case `i — k — j` in `μ_k B`. Relabelling preserves connectedness. Hence mutation equivalent quivers
are connected together.
-/

namespace QuiverMutation

variable {n : ℕ}

lemma adj_path_mutate (B : Mat n) (k : Fin n) {i j : Fin n} (h : Adj B i j) :
    Relation.ReflTransGen (Adj (mutate k B)) i j := by
  by_cases hik : i = k ∨ j = k
  · exact .single (by simp only [Adj, mutate, if_pos hik, neg_ne_zero]; exact h)
  · by_cases hm : mutate k B i j = 0
    · have hi : i ≠ k := fun e => hik (Or.inl e)
      have hj : j ≠ k := fun e => hik (Or.inr e)
      simp only [mutate, if_neg hik] at hm
      have hBik : B i k ≠ 0 := by
        intro e; rw [e] at hm; simp [pos] at hm; exact h hm
      have hBkj : B k j ≠ 0 := by
        intro e; rw [e] at hm; simp [pos] at hm; exact h hm
      have a1 : Adj (mutate k B) i k := by simp [Adj, mutate, hBik]
      have a2 : Adj (mutate k B) k j := by simp [Adj, mutate, hBkj]
      exact Relation.ReflTransGen.head a1 (.single a2)
    · exact .single hm

lemma isConnected_mutate {B : Mat n} (h : IsConnected B) (k : Fin n) :
    IsConnected (mutate k B) := by
  intro i j
  induction h i j with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.trans (adj_path_mutate B k hadj)

lemma isConnected_mutateSeq {B : Mat n} (h : IsConnected B) (ks : List (Fin n)) :
    IsConnected (mutateSeq ks B) := by
  induction ks generalizing B with
  | nil => exact h
  | cons k ks ih => exact ih (isConnected_mutate h k)

lemma isConnected_relabel {B : Mat n} (h : IsConnected B) (π : Equiv.Perm (Fin n)) :
    IsConnected (relabel π B) := by
  intro i j
  have : ∀ a b, Relation.ReflTransGen (Adj B) a b →
      Relation.ReflTransGen (Adj (relabel π B)) (π.symm a) (π.symm b) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (by simpa [Adj, relabel_apply] using hadj)
  simpa using this (π i) (π j) (h _ _)

/-- If `μ_{ks} B = relabel π Q` and `B` is connected, so is `Q`. -/
lemma isConnected_of_mutateSeq_eq {B Q : Mat n} (h : IsConnected B) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (heq : mutateSeq ks B = relabel π Q) : IsConnected Q := by
  have := isConnected_relabel (isConnected_mutateSeq h ks) π.symm
  rwa [heq, relabel_symm] at this

end QuiverMutation
