import QuiverMutation.SmallCancel.Band.Top
import QuiverMutation.Collatz.Tern.Digits

/-!
# The digit-weighted Collatz distance bound, unconditionally

`band_lower` (`SmallCancel/Band/Top.lean`) discharges the hypothesis of `tern_distance_digits_of_band`
(`Collatz/Tern/Digits.lean`): on the 620-vertex ternary Collatz family, the mutation distance is at least eight
times the total number of ternary digits along the trajectory, minus 44.
-/

namespace SmallCancel.Band

open Collatz Collatz.Tern

/-- **Digit-weighted lower bound**: `8 · Σ_{i ≤ T(n)} (⌊log₃ collatz^[i] n⌋ + 1) ≤ d + 44`. -/
theorem tern_distance_digits (n : ℕ) (h : ∃ k, Collatz.collatz^[k] n = 1) (ks : List (Fin 620))
    (π : Equiv.Perm (Fin 620)) (hw : QuiverMutation.mutateSeq ks srcT = QuiverMutation.relabel π (tgtT n)) :
    8 * digitsSum n ≤ ks.length + 44 :=
  tern_distance_digits_of_band band_lower n h ks π hw

end SmallCancel.Band
