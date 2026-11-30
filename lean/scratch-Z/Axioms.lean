import QuiverMutation.Exec.ZFMachine
#print axioms Exec.zf_halts_iff
#print axioms Exec.zfTable_N
#print axioms Exec.zfTable_sizes
#print axioms Exec.k211Std_parse
#print axioms Exec.zf215_halts_iff
#print axioms Exec.zfTable215_N
#print axioms Exec.k215Std_parse
#check @Exec.zf_halts_iff
-- sanity: a few table entries
example : Exec.zfTable.δ 0 0 = some (212 + 2 * 1 + 1, .write 1) := by decide
#eval (Exec.zfTable.nQ, Exec.zfTable.nS, Exec.zfTable215.nQ)
