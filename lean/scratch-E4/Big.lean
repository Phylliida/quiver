import QuiverMutation.Exec.Supports
import QuiverMutation.Exec.UnivCode
open Turing PartrecToTM2 ToPartrec Exec
#eval (codeSuppL univCodeE Cont'.halt).length
#eval let s2 := S₂L univCodeE; let s1 := s2.flatMap fun l => TM2to1.Λ'.normal l :: trStmts₁L₂ (M₂ univCodeE l); let st := s1.flatMap fun l => stmts₁L (M₁ univCodeE l); (s2.length, s1.length, st.length, 1 + 5 * (1 + st.length))
#eval (S₀L univCodeE).length
