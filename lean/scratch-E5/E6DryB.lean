import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import QuiverMutation.WordProblem.Simulate
import QuiverMutation.WordProblem.Presentation
import QuiverMutation.WordProblem.Computability
import QuiverMutation.Tang.InstanceIff
import QuiverMutation.Tang.Computability
import QuiverMutation.Exec.Table

/-! Dry run of E6: the bodies of WordProblem/Main.lean and Tang/Main.lean with
`univTable := Exec.univTableE` and without `noncomputable`. -/

namespace E6Dry
open WordProblem

def univTable : UnivTable := Exec.univTableE
theorem univTable_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ univTable.Halts (univTable.input (Nat.pair (Encodable.encode c) n)) :=
  Exec.univTableE_spec c n

def univMM : ModMachine := simMachine univTable
def nbGens : ℕ := univMM.quads.length + 4
def nbRels : List (Word nbGens) := presRels univMM
def nbWord (c : Nat.Partrec.Code) (n : ℕ) : Word nbGens :=
  commWord univMM.quads.length (stD univTable 0)
    (tapeVal univTable (univTable.input (Nat.pair (Encodable.encode c) n)))

theorem nbWord_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ IsTrivial nbRels (nbWord c n) :=
  (univTable_spec c n).trans ((sim_halts_iff univTable _ (input_lt univTable _)).symm.trans
    (isTrivial_commWord univMM _ _).symm)

end E6Dry
