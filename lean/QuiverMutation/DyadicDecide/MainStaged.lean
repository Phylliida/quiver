import QuiverMutation.DyadicDecide.HeightsOK
import QuiverMutation.DyadicDecide.Staged

/-!
# `decideDyadic_iff` up to the winding order (DYAD2)

Everything except `WindingOK` (Python's `winding_order` returns an order of `Λ(B)` whenever `Λ(B) ≠ ∅`; DYAD3) is
discharged: the descent (DYAD1's `reduceD_sound`, `reduceD_complete`) and the heights (`heightsOK`).
-/

namespace QuiverMutation.Dyadic

/-- **The dyadic decision procedure decides mutation-acyclicity**, given `WindingOK`. -/
theorem decideDyadic_iff_of_windingOK (hW : WindingOK) {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    decideDyadic B = true ↔ MutationAcyclic B :=
  decideDyadic_iff_of' hW heightsOK hB

end QuiverMutation.Dyadic
