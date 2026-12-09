import QuiverMutation.CollatzCycle.ClockGraph
import QuiverMutation.CollatzCycle.CompactCert
import QuiverMutation.NormRoute.QuiverN3

/-!
# A 134-vertex pair for nontrivial positive Collatz cycles

The six affine rules give a presentation with 27 relators. The norm construction
uses one normal per relator and six fixed normals. The two-row quivers have
`4 * (27 + 6) + 2 = 134` vertices each.
-/

namespace CollatzCycle

open WordProblem WordProblem.AffineReach NormRoute Tang QuiverMutation

/-- The eleven-generator presentation for the affine graph. -/
def cycleRels : List (Word 11) := rels ClockGraph.rules ClockGraph.goal

/-- The query asks whether the starting label commutes with the final stable letter. -/
def cycleQuery : Word 11 := queryWord ClockGraph.rules.length ClockGraph.start

theorem cycleRels_length : cycleRels.length = 27 := rfl

theorem cycleQuery_trivial_iff : IsTrivial cycleRels cycleQuery ↔ NontrivialCollatzCycle :=
  (trivial_iff_connected ClockGraph.rules ClockGraph.goal ClockGraph.start).trans
    (ClockGraph.connected_iff_cycle.trans shortcutCycle_iff)

theorem cycle134_size : NSC3of (GN cycleRels cycleWords).length = 134 := by
  rw [NSC3of_GN, cycleRels_length]

/-- The explicit source quiver of the compact cycle pair. -/
def cycleSource134 : Mat 134 := srcN3 cycleRels cycleWords

/-- The explicit target quiver of the compact cycle pair. -/
def cycleTarget134 : Mat 134 := tgtN3 cycleRels cycleWords cycleQuery

theorem cycleSource134_skew : IsSkew cycleSource134 :=
  quiverOfSC3E_skew _ (frameHyp_vN cycleRels cycleWords) (admE_EN cycleRels cycleWords) _

theorem cycleTarget134_skew : IsSkew cycleTarget134 :=
  quiverOfSC3E_skew _ (frameHyp_vN cycleRels cycleWords) (admE_EN cycleRels cycleWords) _

/-- A nontrivial positive Collatz cycle exists iff the two 134-vertex quivers are mutation equivalent. -/
theorem collatzCycle_iff_mutEquiv134 : NontrivialCollatzCycle ↔ MutEquiv cycleSource134 cycleTarget134 :=
  cycleQuery_trivial_iff.symm.trans (isTrivial_iff_mutEquivN3 cycleRels cycleWords cycleWords_windows
    cycleWords_reduced (by rw [cycleRels_length]; decide) cycleQuery)

end CollatzCycle
