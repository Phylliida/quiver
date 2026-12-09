import QuiverMutation.COQ3.Ell.E6P0
import QuiverMutation.COQ3.Ell.E6P1
import QuiverMutation.COQ3.Ell.E6P2
import QuiverMutation.COQ3.Ell.E6P3
import QuiverMutation.COQ3.Ell.E6P4

/-! All checks of the `E6^(1,1)` certificate (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

set_option maxRecDepth 100000

theorem e6check : ∀ r, e6cert.CheckAt r := by
  intro ⟨i, h⟩
  if h0 : i < 10 then exact e6chunk0 i h (by omega) h0
  else if h1 : i < 20 then exact e6chunk1 i h (by omega) h1
  else if h2 : i < 30 then exact e6chunk2 i h (by omega) h2
  else if h3 : i < 40 then exact e6chunk3 i h (by omega) h3
  else if h4 : i < 49 then exact e6chunk4 i h (by omega) h4
  else omega

end QuiverMutation.COQ3
