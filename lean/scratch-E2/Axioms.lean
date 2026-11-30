import QuiverMutation.Exec.PCMachine
#print axioms Exec.PC.eval_step_eval
#print axioms Exec.PC.eval_step_eval_halt
#print axioms Exec.PC.eval_step_eq_den
#print axioms Exec.PC.eval_step_ret
-- computability of step (sanity)
open Exec.PC in
#eval (match step (.eval (.pair .zero .succ) 5 .halt) with | some (.eval _ n _) => n | _ => 0)
