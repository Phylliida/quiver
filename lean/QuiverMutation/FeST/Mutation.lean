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

/-- Mutation sequences commute with passing to a full subquiver (`Tang.gmutate_submatrix`). -/
lemma gmutateSeq_submatrix {W : Type} [DecidableEq W] (e : W ↪ V) (Y : Matrix V V ℤ) (ks : List W) :
    Tang.gmutateSeq ks (Y.submatrix e e) = (Tang.gmutateSeq (ks.map e) Y).submatrix e e := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks k ih =>
    rw [Tang.gmutateSeq_append, ih, List.map_append, Tang.gmutateSeq_append]
    simp only [List.map_cons, List.map_nil]
    exact (Tang.gmutate_submatrix e _ k).symm

/-- Full subquivers of mutation-finite quivers are mutation-finite. -/
theorem MutFinite.submatrix {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix V V ℤ} (hY : MutFinite Y)
    (e : W ↪ V) : MutFinite (Y.submatrix e e) := by
  refine (hY.image (fun M => M.submatrix e e)).subset ?_
  rintro M ⟨ks, rfl⟩
  exact ⟨_, ⟨ks.map e, rfl⟩, (gmutateSeq_submatrix e Y ks).symm⟩

/-- Mutation-finiteness only depends on the mutation class (up to relabelling). -/
theorem MutFinite.of_gmutateSeq_eq {B B' : Matrix V V ℤ} (ks : List V) (π : Equiv.Perm V)
    (h : Tang.gmutateSeq ks B = Tang.grelabel π B') (hB' : MutFinite B') : MutFinite B := by
  refine (hB'.image (Tang.grelabel π)).subset ?_
  rintro M ⟨ls, rfl⟩
  refine ⟨Tang.gmutateSeq ((ks.reverse ++ ls).map π) B', ⟨_, rfl⟩, ?_⟩
  have e1 : B = Tang.gmutateSeq ks.reverse (Tang.grelabel π B') := by rw [← h, Tang.gmutateSeq_reverse]
  rw [Tang.grelabel_gmutateSeq, Tang.gmutateSeq_append, ← e1]

/-- Certified sub-quiver criterion: if `μ_ks X` is the full subquiver of a mutation-finite `Y` on the image of
an injective `g`, then `X` is mutation-finite. -/
theorem mutFinite_of_sub {m n : ℕ} {X : Mat m} {Y : Mat n} (hY : MutFinite Y) (g : Fin m → Fin n)
    (hg : Function.Injective g) (ks : List (Fin m)) (h : ∀ i j, mutateSeq ks X i j = Y (g i) (g j)) :
    MutFinite X := by
  have hsub := hY.submatrix ⟨g, hg⟩
  refine MutFinite.of_gmutateSeq_eq ks 1 ?_ hsub
  funext i j
  exact h i j

/-- **[FeST, Lemma 6.4]**: if a full subquiver `S₁` of `S` is mutation equivalent to `S₀`, then some quiver
mutation equivalent to `S` contains `S₀` as a full subquiver. -/
theorem fest_lemma_6_4 {m n : ℕ} (B : Mat n) (e : Fin m ↪ Fin n) (S0 : Mat m)
    (h : MutEquiv (B.submatrix e e) S0) :
    ∃ B' : Mat n, MutEquiv B B' ∧ ∃ e' : Fin m ↪ Fin n, B'.submatrix e' e' = S0 := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨mutateSeq (ks.map e) B, ⟨ks.map e, 1, rfl⟩, π.symm.toEmbedding.trans e, ?_⟩
  have h1 : (mutateSeq (ks.map e) B).submatrix e e = relabel π S0 := by
    rw [← hks]; exact (gmutateSeq_submatrix e B ks).symm
  funext a b
  have := congrFun (congrFun h1 (π.symm a)) (π.symm b)
  simp only [Matrix.submatrix_apply, relabel_apply, Equiv.apply_symm_apply] at this
  simpa using this

end QuiverMutation.FeST
