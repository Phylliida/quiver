import QuiverMutation.Exec.TPLib
open Exec
#print axioms Exec.E.compile_eval
#print axioms Exec.stackOp_eval
#print axioms Exec.pairC_eval
#print axioms Exec.unpairC_eval
#print axioms Exec.sqrtC_eval
#print axioms Exec.prec_eval
#print axioms Exec.rfind_eval
#print axioms Exec.rfind_eval_of
#print axioms Exec.fix_eval_machine
#print axioms Exec.caseN_eval
#print axioms Exec.divmod2C_eval
#print axioms Exec.mulC_eval
#print axioms Exec.eqC_eval
#print axioms Exec.leC_eval
#print axioms Exec.subC_eval
#print axioms Exec.addC_eval
#eval (csize addC, csize subC, csize leC, csize eqC, csize mulC, csize div2C, csize boddC, csize divmod2C, csize sqrtC, csize pairC, csize unpairC)
-- sample compiled expressions
#eval csize (E.compile (.pair (.fst (.var 0)) (.snd (.var 0))))
#eval csize (stackOp 2 [.add (.var 0) (.var 1), .var 1])
-- sanity: Code.eval is not computable (Part), so test via sizes only
