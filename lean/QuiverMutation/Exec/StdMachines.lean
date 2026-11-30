import QuiverMutation.WordProblem.StdBridge
import QuiverMutation.Exec.ZFMachine

/-!
# The transcribed machines as standard machines

Corollaries of `WordProblem.stdToTM0_halts_iff` (`WordProblem/StdBridge.lean`) for the committed
tables: Antihydra (`Exec/PerProgram.lean`), K211 and K215 (`Exec/ZFMachine.lean`). Each standard
machine (`StdTM.ofList`, the write-and-move semantics of bbchallenge and of the external ZFC theorems)
halts on the blank tape iff the committed Mathlib TM0 table does. This replaces the docstring-only
correspondence of `stdToTM0`/`ZFMachine.lean` by theorems, and gives the per-program reductions in
terms of the standard machines:

* `antihydraTM_halts_iff_mutEquiv : antihydraTM.Halts [] ↔ MutEquiv (srcQuiver antihydra) (tgtQuiver antihydra [])`;
* `k211TM_halts_iff_mutEquiv`, `k215TM_halts_iff_mutEquiv` (the quivers of `zf_halts_iff`,
  `zf215_halts_iff`).

What remains for "the quivers are mutation equivalent iff ZFC is inconsistent" as one Lean statement
is the bridge from `k211TM`/`k215TM` to the semantics of the external developments
(`docs/executable/K211-PORT.md`, §(c), steps 3–6).
-/

namespace Exec

open WordProblem QuiverMutation

/-! ### Antihydra -/

/-- Antihydra as a standard machine (6 states, 2 symbols). -/
def antihydraTM : StdTM := StdTM.ofList 6 2 antihydraStd (by decide) (by decide) (by decide)

theorem antihydra_std_iff : antihydraTM.Halts [] ↔ antihydra.Halts [] :=
  stdToTM0_halts_iff 6 2 antihydraStd _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) []

/-- **Antihydra (standard semantics) halts iff its two quivers are mutation equivalent.** -/
theorem antihydraTM_halts_iff_mutEquiv :
    antihydraTM.Halts [] ↔ MutEquiv (srcQuiver antihydra) (tgtQuiver antihydra []) :=
  antihydra_std_iff.trans antihydra_halts_iff

/-! ### K211 -/

/-- K211 as a standard machine (212 states including the halt label 211, 2 symbols). -/
def k211TM : StdTM := StdTM.ofList 212 2 k211Std (by decide) (by decide) (by decide +kernel)

theorem k211_std_iff : k211TM.Halts [] ↔ zfTable.Halts [] :=
  stdToTM0_halts_iff 212 2 k211Std _ _ _ (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) []

/-- **K211 (standard semantics) halts on the blank tape iff the two quivers of `zf_halts_iff` are
mutation equivalent.** -/
theorem k211TM_halts_iff_mutEquiv :
    k211TM.Halts [] ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable []) :=
  k211_std_iff.trans zf_halts_iff

/-! ### K215 -/

/-- K215 as a standard machine (216 states including the halt label 215, 2 symbols). -/
def k215TM : StdTM := StdTM.ofList 216 2 k215Std (by decide) (by decide) (by decide +kernel)

theorem k215_std_iff : k215TM.Halts [] ↔ zfTable215.Halts [] :=
  stdToTM0_halts_iff 216 2 k215Std _ _ _ (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) []

/-- **K215 (standard semantics) halts on the blank tape iff the two quivers of `zf215_halts_iff`
are mutation equivalent.** -/
theorem k215TM_halts_iff_mutEquiv :
    k215TM.Halts [] ↔ MutEquiv (srcQuiver zfTable215) (tgtQuiver zfTable215 []) :=
  k215_std_iff.trans zf215_halts_iff

end Exec

/-
Axiom check (`lean/scratch-SC/Axioms.lean`, 2026-11-30): `antihydra_std_iff`,
`antihydraTM_halts_iff_mutEquiv`, `k211_std_iff`, `k211TM_halts_iff_mutEquiv`, `k215_std_iff`,
`k215TM_halts_iff_mutEquiv` depend on [propext, Classical.choice, Quot.sound].
`#eval` there: the first standard steps of `antihydraTM` from the blank tape visit the states
0, 1, 2, 2, 3, 0, 1, 4, 4, … (as by hand from `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`).
-/
