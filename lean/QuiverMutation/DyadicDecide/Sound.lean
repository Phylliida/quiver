import QuiverMutation.DyadicDecide.Decide
import QuiverMutation.DyadicDescent.Sound

/-!
# Unconditional soundness of `decideDyadic` (DYAD2)

`decideDyadic_sound`: every YES of the dyadic decision procedure is correct, from DYAD1's
`DyadicDescent.reduceD_sound` and `decideDyadic_sound_of`.
-/

namespace QuiverMutation.Dyadic

/-- **Soundness of the dyadic decision procedure** (writeup page 3): for skew `B`, `decideDyadic B = true` implies
that `B` is mutation-acyclic. -/
theorem decideDyadic_sound {n : ℕ} {B : Mat n} (hB : IsSkew B) (h : decideDyadic B = true) :
    MutationAcyclic B :=
  decideDyadic_sound_of DyadicDescent.reduceD_sound hB h

end QuiverMutation.Dyadic
