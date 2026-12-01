import QuiverMutation.KLR.Explicit.Datum
open Undecidability Undecidability.Explicit Turing
attribute [local instance high] instOTE
#eval (Exec.S₁L Exec.univCodeE).length
#eval G₁L.length
#eval (trSuppL G₁L FixedMachine.oneTapeProgram (Exec.S₁L Exec.univCodeE)).length
