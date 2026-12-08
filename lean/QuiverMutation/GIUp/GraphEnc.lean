import QuiverMutation.GIUp.Oracle
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graphs as adjacency matrices, and the graph isomorphism oracle

A simple graph on `Fin m` is given by its adjacency matrix, a symmetric `0/1` integer matrix with zero diagonal
(`IsAdjMat`). Every integer matrix `A` denotes the simple graph `sgOf A` (`i ~ j` iff `i ≠ j` and `A i j ≠ 0` or
`A j i ≠ 0`). A **GI oracle** (`GIOracle gi`) decides, for two adjacency matrices of the same size, whether the
graphs are isomorphic (`SimpleGraph.Iso`). Oracle queries reuse the query type of `Oracle.lean`.

`adjMat G e` is the adjacency matrix of a graph `G` on a finite type, transported to `Fin N` along `e`
(`sgOf_adjMat_iso`). Isomorphisms preserve degrees (`Iso.degree_eq'`).
-/

namespace QuiverMutation

namespace GIUp

open Matrix

/-- The simple graph of an integer matrix. -/
def sgOf {m : ℕ} (A : Mat m) : SimpleGraph (Fin m) := SimpleGraph.fromRel fun i j => A i j ≠ 0

instance {m : ℕ} (A : Mat m) : DecidableRel (sgOf A).Adj := by
  unfold sgOf; infer_instance

lemma sgOf_adj {m : ℕ} (A : Mat m) (i j : Fin m) : (sgOf A).Adj i j ↔ i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0) :=
  SimpleGraph.fromRel_adj _ _ _

/-- An adjacency matrix: symmetric, entries `0` or `1`, zero diagonal. -/
def IsAdjMat {m : ℕ} (A : Mat m) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 0

/-- **The specification of a GI oracle**: on adjacency matrices it decides isomorphism of the graphs. -/
def GIOracle (gi : (m : ℕ) → Mat m → Mat m → Bool) : Prop :=
  ∀ (m : ℕ) (A A' : Mat m), IsAdjMat A → IsAdjMat A' → (gi m A A' = true ↔ Nonempty (sgOf A ≃g sgOf A'))

/-- The adjacency matrix of a graph on a finite type, along an enumeration `e`. -/
def adjMat {V : Type} {N : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin N) : Mat N :=
  fun i j => if G.Adj (e.symm i) (e.symm j) then 1 else 0

lemma isAdjMat_adjMat {V : Type} {N : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin N) :
    IsAdjMat (adjMat G e) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [adjMat]
    by_cases h : G.Adj (e.symm i) (e.symm j)
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · simp only [adjMat]; split_ifs <;> simp
  · simp [adjMat]

/-- The graph of `adjMat G e` is `G`, transported. -/
def sgOf_adjMat_iso {V : Type} {N : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin N) :
    sgOf (adjMat G e) ≃g G where
  toEquiv := e.symm
  map_rel_iff' := by
    intro i j
    simp only [sgOf_adj, adjMat]
    constructor
    · intro h
      refine ⟨fun hij => G.ne_of_adj h (by rw [hij]), Or.inl ?_⟩
      rw [if_pos h]; norm_num
    · rintro ⟨-, h | h⟩
      · by_contra hn; exact h (if_neg hn)
      · by_contra hn; exact h (if_neg (fun h' => hn h'.symm))

lemma nonempty_iso_adjMat_iff {V W : Type} {N : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (e : V ≃ Fin N) (e' : W ≃ Fin N) :
    Nonempty (sgOf (adjMat G e) ≃g sgOf (adjMat H e')) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨((sgOf_adjMat_iso G e).symm.trans φ).trans (sgOf_adjMat_iso H e')⟩
  · rintro ⟨φ⟩
    exact ⟨((sgOf_adjMat_iso G e).trans φ).trans (sgOf_adjMat_iso H e').symm⟩

/-- **Isomorphisms preserve degrees.** -/
lemma Iso.degree_eq' {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (x : V) : H.degree (φ x) = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => φ.symm y) (fun y hy => ?_) (fun a _ b _ h => φ.symm.injective h)
    (fun y hy => ⟨φ y, ?_, by simp⟩)
  · rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    have := (φ.symm.map_rel_iff (a := φ x) (b := y)).2 hy
    simpa using this
  · rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact φ.map_rel_iff.2 hy

end GIUp

end QuiverMutation
