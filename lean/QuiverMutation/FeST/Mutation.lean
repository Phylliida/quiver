import QuiverMutation.FeST.BlockSurf

/-!
# Consequences of the dictionary: mutation invariance and mutation-finiteness (SURF3, FeST parts (1), (2))

* `Decomposable.gmutate`, `Decomposable.gmutateSeq`: block-decomposability is invariant under mutation
  ([FeST, Remark 5.12] citing [FST]: decomposable ⇔ triangulation, mutation = flip).
* `MutFinite B`: the mutation class `{μ_{k_s} ⋯ μ_{k_1} B}` is finite.
* `mutFinite_of_gluing`, `Decomposable.mutFinite`: signed adjacency matrices of triangulations, hence
  block-decomposable quivers, are mutation-finite ([FST, Cor 12.2]).
* `decomposable_iff_gluing_conn`: connected version of [FST, Thm 13.3] (the surface is connected).
-/

namespace QuiverMutation.FeST

open QuiverMutation.Surfaces

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mutation class of `B` is finite. -/
def MutFinite (B : Matrix V V ℤ) : Prop := {M | ∃ ks : List V, M = Tang.gmutateSeq ks B}.Finite

/-- Connectivity of a quiver. -/
def QConn (B : Matrix V V ℤ) : Prop := ∀ v w, Relation.ReflTransGen (fun a b => B a b ≠ 0) v w

lemma gmutate_reindex {W : Type} [DecidableEq W] (e : V ≃ W) (M : Matrix W W ℤ) (k : V) :
    Tang.gmutate k (fun v w => M (e v) (e w)) = fun v w => Tang.gmutate (e k) M (e v) (e w) := by
  have := Tang.gmutate_submatrix e.toEmbedding M k
  funext v w
  have h := congrFun (congrFun this v) w
  simp only [Matrix.submatrix_apply, Equiv.toEmbedding_apply] at h
  exact h.symm

/-- **Mutation invariance of block-decomposability.** -/
theorem Decomposable.gmutate {B : Matrix V V ℤ} (h : Decomposable B) (k : V) :
    Decomposable (Tang.gmutate k B) := by
  obtain ⟨D, _, _, G, e, hB⟩ := (decomposable_iff_gluing B).1 h
  have hB' : B = fun v w => G.Bmat (e v) (e w) := by funext v w; exact (hB v w).symm
  obtain ⟨d, π, hπ⟩ := G.gmutate_Bmat_eq_flip (e k)
  refine (decomposable_iff_gluing _).2 ⟨D, inferInstance, inferInstance, G.flip d, e.trans π, fun v w => ?_⟩
  rw [hB', gmutate_reindex e G.Bmat k, hπ]
  rfl

theorem Decomposable.gmutateSeq {B : Matrix V V ℤ} (h : Decomposable B) (ks : List V) :
    Decomposable (Tang.gmutateSeq ks B) := by
  induction ks using List.reverseRecOn with
  | nil => exact h
  | append_singleton ks k ih =>
    rw [Tang.gmutateSeq_append]
    exact ih.gmutate k

/-- Relabelling invariance (permutation form). -/
theorem Decomposable.grelabel {B : Matrix V V ℤ} (h : Decomposable B) (π : Equiv.Perm V) :
    Decomposable (Tang.grelabel π B) := by
  have := h.reindex π.symm
  simpa using this

/-- Bounded entries give finiteness of the mutation class. -/
lemma mutFinite_of_bounded {B : Matrix V V ℤ} (h : ∀ ks : List V, ∀ v w, |Tang.gmutateSeq ks B v w| ≤ 2) :
    MutFinite B := by
  have hfin : {M : Matrix V V ℤ | ∀ v w, |M v w| ≤ 2}.Finite := by
    refine (Set.finite_range (fun f : V → V → Fin 5 => (fun v w => ((f v w : ℕ) : ℤ) - 2 : Matrix V V ℤ))).subset ?_
    intro M hM
    refine ⟨fun v w => ⟨(M v w + 2).toNat, by have := abs_le.1 (hM v w); omega⟩, ?_⟩
    funext v w
    have := abs_le.1 (hM v w)
    simp only
    omega
  refine hfin.subset ?_
  rintro M ⟨ks, rfl⟩
  exact h ks

/-- **[FST, Cor 12.2]** (relabelled): a quiver isomorphic to `B(T)` is mutation-finite. -/
theorem mutFinite_of_gluing {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (e : V ≃ Arc G.α)
    {B : Matrix V V ℤ} (hB : ∀ v w, G.Bmat (e v) (e w) = B v w) : MutFinite B := by
  apply mutFinite_of_bounded
  intro ks v w
  have hB' : B = fun v w => G.Bmat (e v) (e w) := by funext v w; exact (hB v w).symm
  have key : ∀ ks : List V, Tang.gmutateSeq ks B = fun v w => Tang.gmutateSeq (ks.map e) G.Bmat (e v) (e w) := by
    intro ks
    induction ks using List.reverseRecOn with
    | nil => rw [hB']; rfl
    | append_singleton ks k ih =>
      rw [Tang.gmutateSeq_append, ih, List.map_append, Tang.gmutateSeq_append]
      simp only [List.map_cons, List.map_nil]
      exact gmutate_reindex e _ k
  rw [key]
  exact G.abs_gmutateSeq_Bmat_le_two _ _ _

/-- Block-decomposable quivers are mutation-finite. -/
theorem Decomposable.mutFinite {B : Matrix V V ℤ} (h : Decomposable B) : MutFinite B := by
  obtain ⟨D, _, _, G, e, hB⟩ := (decomposable_iff_gluing B).1 h
  exact mutFinite_of_gluing G e hB

/-- **[FST, Thm 13.3]**, connected version: a connected quiver is block-decomposable iff it is the signed
adjacency matrix of an ideal triangulation of a connected surface (a connected gluing). -/
theorem decomposable_iff_gluing_conn (B : Matrix V V ℤ) (hB : QConn B) :
    Decomposable B ↔ ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (G : Gluing D) (e : V ≃ Arc G.α),
      G.Connected ∧ ∀ v w, G.Bmat (e v) (e w) = B v w := by
  constructor
  · rintro ⟨P, hc, hm⟩
    refine ⟨_, inferInstance, inferInstance, Build.G P, Build.e hc, ?_, fun v w => by rw [Build.Bmat_e, hm]⟩
    exact Build.connected hc (by rw [hm]; exact hB)
  · rintro ⟨D, _, _, G, e, -, h⟩
    exact (decomposable_iff_gluing B).2 ⟨D, inferInstance, inferInstance, G, e, h⟩

end QuiverMutation.FeST
