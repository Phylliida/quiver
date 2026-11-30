import QuiverMutation.Tang.Main
-- These plain (non-`noncomputable`) defs compile only if the referenced data are computable.
def chkN : ℕ := Tang.tangN
def chkB0 : QuiverMutation.Mat Tang.tangN := Tang.tangB0
def chkQ (c : Nat.Partrec.Code) (n : ℕ) : QuiverMutation.Mat Tang.tangN := Tang.tangQuiver c n
def chkRels : List (WordProblem.Word WordProblem.nbGens) := WordProblem.nbRels
def chkWord (c : Nat.Partrec.Code) (n : ℕ) : WordProblem.Word WordProblem.nbGens := WordProblem.nbWord c n
def chkTable : WordProblem.UnivTable := WordProblem.univTable
