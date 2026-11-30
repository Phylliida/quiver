import QuiverMutation.Exec.QuiverToGroup
#print axioms Exec.mutEquiv_to_word
#print axioms Exec.rePred_mutEquiv₂
#print axioms Exec.primrec_mutEquivTest₂
-- the requested statement, verbatim
example (N : ℕ) : ∃ f : QuiverMutation.Mat N × QuiverMutation.Mat N → WordProblem.Word WordProblem.nbGens,
    Computable f ∧ ∀ B B', QuiverMutation.MutEquiv B B' ↔
      WordProblem.IsTrivial WordProblem.nbRels (f (B, B')) := Exec.mutEquiv_to_word N
