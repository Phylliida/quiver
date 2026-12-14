import QuiverMutation.DyadicDecide.Complete
import QuiverMutation.DyadicDescent.Complete

/-!
# `decideDyadic_iff` with the descent's theorems discharged (DYAD2, staging)

DYAD1's `reduceD_sound` and `reduceD_complete` are filled in; the two remaining ingredients of this directory are
`WindingOK` (the winding order) and `HeightsOK` (the heights), proved separately.
-/

namespace QuiverMutation.Dyadic

/-- **The dyadic decision procedure decides mutation-acyclicity**, given `WindingOK` and `HeightsOK`. -/
theorem decideDyadic_iff_of' (hW : WindingOK) (hH : HeightsOK) {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    decideDyadic B = true ↔ MutationAcyclic B :=
  decideDyadic_iff_of DyadicDescent.reduceD_sound DyadicDescent.reduceD_complete hW hH hB

end QuiverMutation.Dyadic
