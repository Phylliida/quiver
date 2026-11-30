import QuiverMutation.Exec.Supports
import QuiverMutation.Exec.UnivCode
open Turing PartrecToTM2 ToPartrec Exec
#eval ((S₂L Code.id).length, (codeSupp Code.id Cont'.halt).card, (S₁L Code.id).length, (stmtsL Code.id).length, (S₀L Code.id).length)
#eval ((S₂L addC).length, (codeSupp addC Cont'.halt).card, (S₁L addC).length, (stmtsL addC).length, (S₀L addC).length)
-- DecidableEq sanity (computes): index of the start state, and a comparison of two TM0 states
#eval (S₀L Code.id).idxOf default
#eval decide ((S₀L Code.id)[1]? = (S₀L Code.id)[2]?)
#eval ((S₀L Code.id).map fun q => (S₀L Code.id).idxOf q).take 20
#print axioms Exec.mem_S₀L
#print axioms Exec.M₀_supportsL
#print axioms Exec.mem_S₁L
#print axioms Exec.mem_stmtsL
