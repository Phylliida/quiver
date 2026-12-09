import QuiverMutation.Surfaces2.Dispatch

/-!
# Flip-connectivity and mutation equivalence for all triangulated surfaces (SURF2)

* `flip_connected` — **[FST, Prop 3.8] modulo the mapping class group**, for every bordered surface: two ideal
  triangulations of the same combinatorial surface type (`SameType`: same number of darts, same number of marked
  points, boundary components with the same numbers of marked points, matched by `T.bdry`) are related by flips
  and an isomorphism extending `T.bdry`.  The isotopy-level statement of [FST, Prop 3.8] (flips connect isotopy
  classes of triangulations of one fixed topological surface) is not formalized; neither is the identification of
  dart gluings with topological surfaces (classification of surfaces), which is outside the library.  Since
  `B(T)` is invariant under the mapping class group, this is exactly the input needed for [FST, Prop 4.10] and
  [FST, Prop 12.3].
* `prop_4_10` — [FST, Prop 4.10]: the signed adjacency matrices of any two ideal triangulations of the same
  surface type are mutation equivalent (after identifying the arcs by a bijection).
* `prop_12_3` — [FST, Prop 12.3]: the mutation class of `B(T)` consists exactly of the matrices `B(T')` of the
  ideal triangulations `T'` of the same surface type (up to relabelling the arcs).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

/-- **[FST, Prop 3.8] modulo the mapping class group**, for all triangulated bordered surfaces: two connected
gluings of the same combinatorial surface type are related by flips and an isomorphism extending the given
boundary correspondence. -/
theorem flip_connected {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected) (T : SameType G1 G2) :
    FlipIso G1 G2 T.bdry :=
  connUpTo_all _ D1 D2 G1 G2 hc1 hc2 T trivial le_rfl

/-- **[FST, Prop 4.10]**: the signed adjacency matrices of two triangulations of the same surface type are
mutation equivalent, after identifying their arcs by a bijection `e`. -/
theorem prop_4_10 {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected) (T : SameType G1 G2) :
    ∃ e : Arc G1.α ≃ Arc G2.α, Tang.GMutEquiv G1.Bmat (G2.Bmat.submatrix e e) := by
  obtain ⟨es1, es2, ψ, -⟩ := flip_connected hc1 hc2 T
  obtain ⟨ks1, h1⟩ := G1.flipSeq_Bmat es1
  obtain ⟨ks2, h2⟩ := G2.flipSeq_Bmat es2
  let e : Arc G1.α ≃ Arc G2.α := ψ.arcEquiv
  refine ⟨e, ?_⟩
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

/-- **[FST, Prop 12.3]**: a matrix is in the mutation class of `B(T)` (up to relabelling) if and only if it is
`B(T')` for an ideal triangulation `T'` of the same surface type, after identifying the arcs by a bijection.
(Direction `⊆` is `gmutateSeq_Bmat_eq_flipSeq`; direction `⊇` uses `flip_connected`.) -/
theorem prop_12_3 {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (hc : G.Connected)
    (M : Matrix (Arc G.α) (Arc G.α) ℤ) :
    Tang.GMutEquiv G.Bmat M ↔ ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (G' : Gluing D'),
      G'.Connected ∧ Nonempty (SameType G G') ∧ ∃ e : Arc G.α ≃ Arc G'.α, M = G'.Bmat.submatrix e e := by
  constructor
  · rintro ⟨ks, π, hks⟩
    obtain ⟨es, π', hπ'⟩ := G.gmutateSeq_Bmat_eq_flipSeq ks
    refine ⟨D, inferInstance, inferInstance, G.flipSeq es, hc.flipSeq es, ⟨SameType.selfFlipSeq G es⟩,
      π.symm.trans π', ?_⟩
    have h := hks.symm.trans hπ'
    funext a b
    have := congrFun (congrFun h (π.symm a)) (π.symm b)
    simpa [Tang.grelabel] using this
  · rintro ⟨D', _, _, G', hc', ⟨T⟩, e, rfl⟩
    obtain ⟨e', ks, π, hks⟩ := prop_4_10 hc hc' T
    let f : Equiv.Perm (Arc G.α) := e.trans e'.symm
    refine ⟨ks, π.trans f.symm, ?_⟩
    rw [hks]
    funext a b
    simp [Tang.grelabel, f]

end QuiverMutation.Surfaces
