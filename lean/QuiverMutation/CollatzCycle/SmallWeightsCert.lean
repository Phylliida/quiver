import QuiverMutation.CollatzCycle.CompactCert

/-!
# Shorter certificate words for the centered Collatz presentation

The twelve words have reduced length 186 in `C₂ * C₂ * C₂`. The kernel checks
all windows of length 30 across both orientations and the two symmetric copies.
-/

namespace CollatzCycle.SmallWeights

open NormRoute SmallCancel SmallCancel.FP

/-- The certificate words in `cd`, `dc` and their inverses. -/
def words : Fin 12 → XYWord := ![
  [1, 1, 1, 1, 1, 2, 1, 0, 0, 0, 3, 2, 1, 2, 1, 1, 0, 1, 2, 2, 1, 0, 0, 1, 0, 1,
   1, 2, 2, 2, 3, 0, 0, 0, 0, 3, 2, 1, 0, 0, 3, 2, 3, 0, 1, 1, 2, 2, 1, 2, 1],
  [2, 3, 3, 2, 3, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 1, 2, 1, 0, 3, 2, 3,
   0, 3, 3, 2, 1, 0, 0, 3, 2, 2, 1, 0, 3, 0, 3, 2, 3, 3, 2, 1, 2, 3, 2, 2, 3],
  [2, 3, 3, 3, 0, 3, 2, 2, 1, 0, 1, 0, 1, 2, 3, 3, 0, 1, 0, 0, 0, 3, 2, 1, 2, 2,
   2, 3, 2, 2, 3, 2, 1, 2, 3, 0, 1, 2, 1, 2, 2, 1, 2, 3, 0, 3, 3, 3, 2, 1, 1],
  [2, 3, 2, 3, 2, 1, 2, 1, 0, 0, 0, 1, 1, 0, 3, 2, 2, 2, 1, 1, 2, 1, 0, 0, 0, 0,
   3, 0, 1, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 3, 0, 3, 0, 0, 0, 3, 2, 2],
  [2, 1, 1, 2, 3, 2, 3, 3, 2, 2, 2, 1, 0, 1, 0, 1, 0, 1, 1, 2, 1, 1, 2, 3, 2, 1,
   2, 2, 1, 1, 0, 0, 1, 2, 1, 1, 1, 0, 3, 0, 3, 2, 1, 2, 2, 3, 2, 3, 0, 3, 3],
  [3, 3, 3, 0, 1, 0, 0, 3, 2, 3, 0, 1, 2, 3, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1,
   2, 1, 1, 0, 1, 2, 3, 3, 0, 3, 3, 3, 2, 2, 1, 2, 3, 0, 3, 2, 1, 2, 1, 0, 1],
  [2, 1, 2, 2, 3, 2, 1, 2, 1, 0, 0, 3, 3, 0, 1, 1, 2, 3, 3, 2, 3, 3, 0, 3, 0, 3,
   3, 3, 2, 2, 3, 0, 3, 2, 2, 2, 1, 0, 0, 3, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 3],
  [2, 3, 0, 3, 0, 3, 3, 2, 3, 2, 2, 1, 0, 3, 2, 2, 3, 0, 0, 0, 1, 2, 3, 2, 2, 1,
   1, 2, 1, 0, 3, 2, 2, 1, 1, 1, 2, 3, 0, 1, 0, 1, 2, 1, 1, 0, 1, 1, 2, 3, 0],
  [1, 0, 0, 1, 1, 2, 1, 2, 2, 1, 1, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 0, 3, 3, 3, 0,
   1, 1, 0, 0, 3, 0, 1, 2, 3, 2, 1, 1, 2, 2, 3, 2, 2, 2, 2, 3, 0, 3, 0, 0, 1],
  [2, 1, 1, 0, 0, 3, 3, 0, 0, 3, 0, 0, 0, 3, 2, 3, 2, 2, 1, 0, 0, 1, 2, 1, 1, 1,
   2, 2, 1, 0, 0, 0, 1, 0, 1, 2, 1, 2, 2, 2, 2, 3, 3, 3, 0, 0, 1, 2, 2, 1, 2],
  [2, 3, 0, 3, 3, 0, 3, 2, 3, 3, 3, 3, 3, 2, 1, 1, 0, 1, 2, 1, 2, 2, 1, 1, 2, 3,
   2, 1, 1, 1, 1, 0, 1, 1, 0, 3, 2, 3, 0, 3, 0, 1, 0, 1, 2, 1, 0, 3, 2, 3, 2],
  [2, 3, 3, 2, 3, 3, 0, 1, 1, 2, 3, 2, 1, 2, 1, 1, 0, 0, 3, 2, 1, 2, 2, 1, 2, 2,
   1, 0, 0, 1, 0, 3, 0, 0, 1, 2, 2, 1, 1, 2, 1, 1, 2, 3, 0, 1, 1, 1, 0, 0, 0]]

theorem words_reduced : ∀ j, (hJn words j).IsChain (· ≠ ·) := by decide +kernel

private theorem words_length : ∀ j, (hh (hJn words) j).length = 186 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem words_sorted :
    (msortF 20 (windowCodes (hh (hJn words)) 186 30)).IsChain (· < ·) := by
  decide +kernel

theorem words_windows : WinHyp (hh (hJn words)) 186 30 :=
  winHyp_of_windowCodes _ words_length (by decide) (by decide) (by decide) 20 words_sorted

end CollatzCycle.SmallWeights
