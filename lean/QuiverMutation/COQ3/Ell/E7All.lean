import QuiverMutation.COQ3.Ell.E7P0
import QuiverMutation.COQ3.Ell.E7P1
import QuiverMutation.COQ3.Ell.E7P2
import QuiverMutation.COQ3.Ell.E7P3
import QuiverMutation.COQ3.Ell.E7P4
import QuiverMutation.COQ3.Ell.E7P5
import QuiverMutation.COQ3.Ell.E7P6
import QuiverMutation.COQ3.Ell.E7P7
import QuiverMutation.COQ3.Ell.E7P8
import QuiverMutation.COQ3.Ell.E7P9
import QuiverMutation.COQ3.Ell.E7P10
import QuiverMutation.COQ3.Ell.E7P11
import QuiverMutation.COQ3.Ell.E7P12
import QuiverMutation.COQ3.Ell.E7P13
import QuiverMutation.COQ3.Ell.E7P14
import QuiverMutation.COQ3.Ell.E7P15
import QuiverMutation.COQ3.Ell.E7P16
import QuiverMutation.COQ3.Ell.E7P17
import QuiverMutation.COQ3.Ell.E7P18
import QuiverMutation.COQ3.Ell.E7P19
import QuiverMutation.COQ3.Ell.E7P20

/-! All checks of the `E7^(1,1)` certificate (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

set_option maxRecDepth 100000

theorem e7check : ∀ r, e7cert.CheckAt r := by
  intro ⟨i, h⟩
  if h0 : i < 25 then exact e7chunk0 i h (by omega) h0
  else if h1 : i < 50 then exact e7chunk1 i h (by omega) h1
  else if h2 : i < 75 then exact e7chunk2 i h (by omega) h2
  else if h3 : i < 100 then exact e7chunk3 i h (by omega) h3
  else if h4 : i < 125 then exact e7chunk4 i h (by omega) h4
  else if h5 : i < 150 then exact e7chunk5 i h (by omega) h5
  else if h6 : i < 175 then exact e7chunk6 i h (by omega) h6
  else if h7 : i < 200 then exact e7chunk7 i h (by omega) h7
  else if h8 : i < 225 then exact e7chunk8 i h (by omega) h8
  else if h9 : i < 250 then exact e7chunk9 i h (by omega) h9
  else if h10 : i < 275 then exact e7chunk10 i h (by omega) h10
  else if h11 : i < 300 then exact e7chunk11 i h (by omega) h11
  else if h12 : i < 325 then exact e7chunk12 i h (by omega) h12
  else if h13 : i < 350 then exact e7chunk13 i h (by omega) h13
  else if h14 : i < 375 then exact e7chunk14 i h (by omega) h14
  else if h15 : i < 400 then exact e7chunk15 i h (by omega) h15
  else if h16 : i < 425 then exact e7chunk16 i h (by omega) h16
  else if h17 : i < 450 then exact e7chunk17 i h (by omega) h17
  else if h18 : i < 475 then exact e7chunk18 i h (by omega) h18
  else if h19 : i < 500 then exact e7chunk19 i h (by omega) h19
  else if h20 : i < 506 then exact e7chunk20 i h (by omega) h20
  else omega

end QuiverMutation.COQ3
