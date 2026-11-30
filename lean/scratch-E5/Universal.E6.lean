import Mathlib
import QuiverMutation.WordProblem.Defs
import QuiverMutation.Exec.Table

/-!
# The universal table (explicit and computable)

Milestone N1 of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.1, made executable by milestones
E1–E5 of `docs/executable/BLUEPRINT-E.md`.

Chain: the universal partial recursive function `U m = (ofNat Code m.unpair.1).eval m.unpair.2`;
the explicit `ToPartrec.Code` program `univCode = Exec.univCodeE` computing it (E1–E3); Mathlib's
`PartrecToTM2.tr` (TM2), `TM2to1.tr` (TM1), `TM1to0.tr` (TM0) with computable list supports (E4);
explicit numberings onto symbols `ℕ` and states `ℕ` (E5). Exports: `univTable : UnivTable` and
`univTable_spec`. Everything is computable; `U` is `noncomputable` only because it is a
`Part`-valued function used in statements.
-/

namespace WordProblem

namespace Universal

/-- The universal partial recursive function. -/
noncomputable def U : ℕ →. ℕ :=
  fun m => (Denumerable.ofNat Nat.Partrec.Code m.unpair.1).eval m.unpair.2

theorem U_partrec : Partrec U := by
  unfold U
  exact Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat _).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)

theorem U_pair_dom (c : Nat.Partrec.Code) (n : ℕ) :
    (U (Nat.pair (Encodable.encode c) n)).Dom ↔ (c.eval n).Dom := by
  simp [U, Nat.unpair_pair, Denumerable.ofNat_encode]

/-- One fixed `ToPartrec.Code` program computing `U` (the explicit program of E3). -/
def univCode : Turing.ToPartrec.Code := Exec.univCodeE

theorem univCode_eval (m : ℕ) : univCode.eval [m] = pure <$> U m := Exec.univCodeE_eval m

end Universal

/-- **The universal table** (N1 export). -/
def univTable : UnivTable := Exec.univTableE

/-- **N1 main theorem**: `c` halts on `n` iff the universal table halts on the input tape of
`⟨c, n⟩`. -/
theorem univTable_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ univTable.Halts (univTable.input (Nat.pair (Encodable.encode c) n)) :=
  Exec.univTableE_spec c n

end WordProblem

#print axioms WordProblem.univTable_spec
#print axioms WordProblem.Universal.univCode_eval
