import QuiverMutation.DyadicDecide.MainStaged
import QuiverMutation.DyadicDecide.WindingOK

/-!
# The dyadic decision procedure decides mutation-acyclicity (headline)

`decideDyadic_iff`: for every skew-symmetric integer matrix `B`, the Lean transcription `decideDyadic` of the
user's dyadic decision procedure (`docs/dyadic-descent/src-zip/mutation_acyclic_dyadic.py`, writeup
`dyadic-descent.tex`) returns `true` iff `B` is mutation-acyclic. Assembled from DYAD2's
`decideDyadic_iff_of_windingOK` (`MainStaged.lean`) and DYAD3's `windingOK` (`WindingOK.lean`).
-/

namespace QuiverMutation.Dyadic

/-- **The dyadic decision procedure is correct**: `decideDyadic B = true ↔ MutationAcyclic B`. -/
theorem decideDyadic_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) : decideDyadic B = true ↔ MutationAcyclic B :=
  decideDyadic_iff_of_windingOK windingOK hB

end QuiverMutation.Dyadic
