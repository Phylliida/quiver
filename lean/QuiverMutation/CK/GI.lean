import QuiverMutation.CK.Full
import QuiverMutation.Inv.Subdivision

/-!
# GI-hardness of mutation equivalence (PAPER-DRAFT, "Lower bound")

`docs/mutation-equivalence/PAPER-DRAFT.md`, section "Lower bound (GI-hardness)", claim
`Q_G ~ Q_H ⟺ G ≅ H`. For a simple graph `G` on `Fin p` with an enumeration of its `m` edges,
`Q_G = Inv.quiverOfGraph G e` has the vertices and the edges of `G` as vertices and three arrows
`v → e` whenever `v ∈ e`. It is acyclic (`Inv.quiverOfGraph_isAcyclic`), so by Caldero–Keller
(`CK.calderoKeller`) mutation equivalence of `Q_G` and `Q_H` is reflection equivalence, which is
`G ≅ H` when the minimum degrees are `≥ 3` (`Inv.reflEquiv_quiverOfGraph_iff`).
-/

namespace QuiverMutation

namespace CK

/-- **GI-hardness, mutation version** (PAPER-DRAFT, "Lower bound", Claim): for simple graphs `G`,
`H` on `Fin p`, each with `m` edges (enumerated by `eG`, `eH`) and minimum degree `≥ 3`, the
quivers `Q_G` and `Q_H` are mutation equivalent iff `G` and `H` are isomorphic. -/
theorem mutEquiv_quiverOfGraph_iff {p m : ℕ} {G H : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (eG : Fin m ≃ G.edgeSet) (eH : Fin m ≃ H.edgeSet)
    (hG : ∀ v, 3 ≤ G.degree v) (hH : ∀ v, 3 ≤ H.degree v) :
    MutEquiv (Inv.quiverOfGraph G eG) (Inv.quiverOfGraph H eH) ↔ Nonempty (G ≃g H) := by
  rw [mutEquiv_iff_reflEquiv Inv.quiverOfGraph_isSkew Inv.quiverOfGraph_isAcyclic
    Inv.quiverOfGraph_isAcyclic]
  exact Inv.reflEquiv_quiverOfGraph_iff eG eH hG hH

end CK

end QuiverMutation
