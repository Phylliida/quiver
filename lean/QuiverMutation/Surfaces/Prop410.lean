import QuiverMutation.Surfaces.Dispatch

/-!
# Flip-connectivity and mutation equivalence for genus-0 surfaces with at most two boundary components
(SURF, milestones M5/M3)

* `flip_connected_genus0` — [FST, Prop 3.8] **modulo the mapping class group**, for connected triangulated
  surfaces of genus `0` with at most two boundary components (any numbers of punctures and of marked points on the
  boundary): two triangulations of the same combinatorial surface type (`SameType`: same number of darts, same
  number of marked points, boundary components with the same numbers of marked points, matched by `T.bdry`) are
  related by flips and an isomorphism extending `T.bdry`.  The isotopy-level statement of [FST, Prop 3.8] (flips
  connect isotopy classes of triangulations of one fixed topological surface) is not formalized; neither is the
  identification of dart gluings with topological surfaces (classification of surfaces), which is outside the
  library.  Since `B(T)` is invariant under the mapping class group, this is exactly the input needed for
  [FST, Prop 4.10].
* `prop_4_10_genus0` — [FST, Prop 4.10] for these surfaces: the signed adjacency matrices of any two triangulations
  of the same surface type are mutation equivalent (after identifying the arcs by a bijection).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

/-- **[FST, Prop 3.8] modulo the mapping class group**, genus `0`, at most two boundary components. -/
theorem flip_connected_genus0 {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected) (T : SameType G1 G2)
    (hg : G1.genus12 = 0) (hb : G1.bcomp ≤ 2) : FlipIso G1 G2 T.bdry :=
  connUpTo_genus0 _ D1 D2 G1 G2 hc1 hc2 T ⟨hg, hb⟩ le_rfl

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The signed adjacency matrix after a flip sequence is obtained by mutations ([FST, Prop 4.8]). -/
lemma flipSeq_Bmat (G : Gluing D) (es : List D) :
    ∃ ks : List (Arc G.α), (G.flipSeq es).Bmat = Tang.gmutateSeq ks G.Bmat := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨[], by simp [Tang.gmutateSeq]; rfl⟩
  | append_singleton es e ih =>
    obtain ⟨ks, hks⟩ := ih
    rw [Bmat_flipSeq_append]
    by_cases hf : (G.flipSeq es).Flippable e
    · refine ⟨ks ++ [show Arc G.α from kArc (G := G.flipSeq es) hf], ?_⟩
      rw [flip_Bmat hf, Tang.gmutateSeq_concat, ← hks]
      rfl
    · refine ⟨ks, ?_⟩
      rw [Bmat_flip_of_not hf, hks]

/-- The bijection of arcs induced by an isomorphism. -/
def Iso.arcEquiv {D2 : Type*} [Fintype D2] [DecidableEq D2] {G1 : Gluing D} {G2 : Gluing D2}
    (ψ : Iso G1 G2) : Arc G1.α ≃ Arc G2.α where
  toFun := ψ.arcMap
  invFun := ψ.symm.arcMap
  left_inv := fun a => by
    apply Subtype.ext
    show Sym2.map ψ.toEquiv.symm (Sym2.map ψ.toEquiv a.1) = a.1
    rw [Sym2.map_map]; simp
  right_inv := fun a => by
    apply Subtype.ext
    show Sym2.map ψ.toEquiv (Sym2.map ψ.toEquiv.symm a.1) = a.1
    rw [Sym2.map_map]; simp

end Gluing

lemma gmutateSeq_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) :
    ∀ (ks : List ι) (B : Matrix ι ι ℤ),
      (Tang.gmutateSeq ks B).submatrix e e = Tang.gmutateSeq (ks.map e.symm) (B.submatrix e e)
  | [], B => rfl
  | k :: ks, B => by
    show (Tang.gmutateSeq ks (Tang.gmutate k B)).submatrix e e =
      Tang.gmutateSeq (ks.map e.symm) (Tang.gmutate (e.symm k) (B.submatrix e e))
    rw [gmutateSeq_submatrix e ks]
    congr 1
    have := Tang.gmutate_submatrix e.toEmbedding B (e.symm k)
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at this
    exact this

/-- **[FST, Prop 4.10]** for genus-0 surfaces with at most two boundary components: the signed adjacency
matrices of two triangulations of the same surface type are mutation equivalent, after identifying their arcs by
a bijection `e`. -/
theorem prop_4_10_genus0 {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected) (T : SameType G1 G2)
    (hg : G1.genus12 = 0) (hb : G1.bcomp ≤ 2) :
    ∃ e : Arc G1.α ≃ Arc G2.α, Tang.GMutEquiv G1.Bmat (G2.Bmat.submatrix e e) := by
  obtain ⟨es1, es2, ψ, -⟩ := flip_connected_genus0 hc1 hc2 T hg hb
  obtain ⟨ks1, h1⟩ := G1.flipSeq_Bmat es1
  obtain ⟨ks2, h2⟩ := G2.flipSeq_Bmat es2
  let e : Arc G1.α ≃ Arc G2.α := ψ.arcEquiv
  refine ⟨e, ?_⟩
  -- `B(G1.flipSeq es1) = B(G2.flipSeq es2) ∘ e`
  have hB : (G1.flipSeq es1).Bmat = (G2.flipSeq es2).Bmat.submatrix e e := by
    funext a b
    exact (ψ.Bmat_arcMap a b).symm
  have hA : Tang.GMutEquiv G1.Bmat (Tang.gmutateSeq ks1 G1.Bmat) := ⟨ks1, 1, by simp [Tang.grelabel]⟩
  have hC : Tang.GMutEquiv (G2.Bmat.submatrix e e)
      (Tang.gmutateSeq (ks2.map e.symm) (G2.Bmat.submatrix e e)) :=
    ⟨ks2.map e.symm, 1, by simp [Tang.grelabel]⟩
  have hmid : Tang.gmutateSeq ks1 G1.Bmat = Tang.gmutateSeq (ks2.map e.symm) (G2.Bmat.submatrix e e) := by
    rw [← h1, hB, h2]
    exact gmutateSeq_submatrix e ks2 G2.Bmat
  rw [hmid] at hA
  exact hA.trans hC.symm

end QuiverMutation.Surfaces
