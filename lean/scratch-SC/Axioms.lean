import QuiverMutation.Exec.StdMachines
#print axioms WordProblem.StdTM.halts_iff_reaches
#print axioms WordProblem.StdTM.ofList
#print axioms WordProblem.stdδ_bound
#print axioms WordProblem.stdToTM0_main
#print axioms WordProblem.stdToTM0_mid
#print axioms WordProblem.respects_stdToTM0
#print axioms WordProblem.stdToTM0_halts_iff
#print axioms WordProblem.tableOK_stdToTM0
#print axioms WordProblem.stdTable_halts_iff
#print axioms Exec.antihydra_std_iff
#print axioms Exec.antihydraTM_halts_iff_mutEquiv
#print axioms Exec.k211_std_iff
#print axioms Exec.k211TM_halts_iff_mutEquiv
#print axioms Exec.k215_std_iff
#print axioms Exec.k215TM_halts_iff_mutEquiv
-- a few standard steps of Antihydra from the blank tape (state sequence)
open WordProblem in
#eval (List.range 12).foldl (fun (acc : Option (Turing.TM0.Cfg ℕ ℕ) × List ℕ) _ =>
  match acc.1 with
  | some c => (Exec.antihydraTM.step c, acc.2 ++ [c.q])
  | none => acc) (some (Turing.TM0.init []), []) |>.2
