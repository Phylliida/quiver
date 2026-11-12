import QuiverMutation.TheoremA

/-!
# Corollary `class`: the acyclic class returned by the algorithm

By Caldero–Keller, two acyclic quivers in one mutation class are related by reflections at sinks
and sources. So the acyclic quiver `Q_Γ` certified by Theorem A represents *the* reflection class of
acyclic quivers in the mutation class of `B`.
-/

namespace QuiverMutation

variable {n : ℕ}

/-- `k` is a sink or a source. -/
def IsSinkOrSource (B : Mat n) (k : Fin n) : Prop := (∀ j, 0 ≤ B k j) ∨ (∀ j, B k j ≤ 0)

/-- One reflection at a sink or a source. -/
def ReflStep (B B' : Mat n) : Prop := ∃ k, IsSinkOrSource B k ∧ B' = mutate k B

/-- Reflection equivalence of acyclic quivers, up to relabelling. -/
def ReflEquiv (B B' : Mat n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), Relation.ReflTransGen ReflStep B (relabel π B')

/-- Mutation equivalence up to relabelling. -/
def MutEquiv (B B' : Mat n) : Prop := ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
  mutateSeq ks B = relabel π B'

/-- **Caldero–Keller** (*From triangulated categories to cluster algebras II*, Ann. Sci. ENS 39
(2006), Thm 4; arXiv:math/0510251): two acyclic quivers that are mutation equivalent are related by a
sequence of reflections at sinks and sources (up to relabelling). -/
axiom calderoKeller {Q Q' : Mat n} (hQ : IsSkew Q) (hQa : IsAcyclic Q) (hQ'a : IsAcyclic Q')
    (h : MutEquiv Q Q') : ReflEquiv Q Q'

lemma MutEquiv.symm {B B' : Mat n} (h : MutEquiv B B') : MutEquiv B' B := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks.reverse.map π, π.symm, ?_⟩
  rw [← relabel_symm π (mutateSeq _ B'), relabel_mutateSeq, ← hks, mutateSeq_reverse]

lemma MutEquiv.trans {B B' B'' : Mat n} (h1 : MutEquiv B B') (h2 : MutEquiv B' B'') :
    MutEquiv B B'' := by
  obtain ⟨ks, π, hks⟩ := h1
  obtain ⟨ls, τ, hls⟩ := h2
  refine ⟨ks ++ ls.map π.symm, π.trans τ, ?_⟩
  rw [mutateSeq_append, hks, ← relabel_mutateSeq, List.map_map]
  have : (π ∘ π.symm) = id := by funext x; simp
  rw [this, List.map_id, hls, relabel_relabel]

/-- **Corollary `class`.** The acyclic quiver certified by Theorem A is reflection equivalent to
every acyclic quiver in the mutation class of `B`. -/
theorem cor_class {B Q' : Mat n} {G : Mat n} (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (hcert : MutEquiv (quiverOfGram G) B) (hQ'a : IsAcyclic Q') (hQ' : MutEquiv B Q') :
    ReflEquiv (quiverOfGram G) Q' :=
  calderoKeller (quiverOfGram_isSkew G) (quiverOfGram_upper hG2).isAcyclic hQ'a (hcert.trans hQ')

end QuiverMutation
