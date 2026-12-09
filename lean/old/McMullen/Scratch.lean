import QuiverMutation.McMullen.EqCerts
import QuiverMutation.LinAlg.Berkowitz

namespace QuiverMutation.McMullen
open LPattern

def Qref : Mat 10 := fun a b => if a < b then -LPattern.B_T126 a b else if b < a then LPattern.B_T126 a b else 0

example : LinAlg.berk 10 (coxeter Qref) = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1] := by decide +kernel

end QuiverMutation.McMullen
