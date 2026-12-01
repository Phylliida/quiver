import QuiverMutation.Tang.StrictPosMain
open Tang QuiverMutation Matrix
/-- ⟨a | ⟩ (one generator, no relators). -/
abbrev R0 : List (WordProblem.Word 1) := []
def S : Mat (NSP R0) := quiverSP (repNP 0) R0 (XTP (repNP 0) R0)
def vS0 : Fin (NSP R0) → ℤ := vSPm (mTP R0)
def idx : List (Fin (NSP R0)) := List.finRange (NSP R0)
#eval NSP R0
#eval (idx.map vS0)
#eval ("skew", idx.all fun i => idx.all fun j => S j i == -S i j)
#eval ("even", idx.all fun i => idx.all fun j => S i j % 2 == 0)
#eval ("pos", idx.all fun i => decide (0 < vS0 i))
#eval ("ker", idx.all fun i => (idx.map fun j => S i j * vS0 j).sum == 0)
#eval ("strict", idx.all fun k => decide (2 * vS0 k < budget S vS0 k))
#eval ("min budget/v ratio num", (idx.map fun k => budget S vS0 k - 2 * vS0 k).min?)
