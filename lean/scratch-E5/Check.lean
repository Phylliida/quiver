import QuiverMutation.Exec.Table
import QuiverMutation.WordProblem.Universal
open Exec
#print axioms Exec.tableOf_spec
#print axioms Exec.univTableE_spec
-- E6 check: the statement of WordProblem.univTable_spec with univTableE
example (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ univTableE.Halts (univTableE.input (Nat.pair (Encodable.encode c) n)) :=
  univTableE_spec c n
#check @WordProblem.univTable_spec
#eval ((tableOf Turing.ToPartrec.Code.id).nQ, (tableOf Turing.ToPartrec.Code.id).nS, univTableE.d₀, univTableE.dBit0, univTableE.dBit1)
#eval univTableE.input 6
