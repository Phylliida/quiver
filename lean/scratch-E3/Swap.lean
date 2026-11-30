import QuiverMutation.Exec.UnivCode
import QuiverMutation.WordProblem.Universal
open Turing
-- E6 check: same statement as WordProblem.Universal.univCode_eval, with univCodeE
example (m : ℕ) : Exec.univCodeE.eval [m] = pure <$> WordProblem.Universal.U m := Exec.univCodeE_eval m
#print axioms Exec.univCodeE_eval
#print axioms Exec.body_step
#print axioms Exec.fix_body_eval
#eval Exec.csize Exec.univCodeE
