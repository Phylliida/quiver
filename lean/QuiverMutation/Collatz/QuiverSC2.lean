import QuiverMutation.Collatz.Quiver
import QuiverMutation.Exec.PerProgramSC2

/-!
# The Collatz quiver with the stage-2 self-cancelling architecture

`Collatz/Quiver.lean` with `Tang.InstanceSC2` (no markers, no guard) in place of `InstanceSC1`:
the two-generator Collatz presentation gives a fixed source and computable targets with
**196 = 24 · 7 + 28** vertices (`collatzSC2_size`), down from 199.
-/

namespace Collatz

open WordProblem Tang QuiverMutation Exec

/-- The stage-2 Collatz source quiver (computable, `196 × 196`). -/
def collatzSourceSC2 : Mat (NSC2 (twoGenRels collatzRels)) := srcQSC2two collatzRels

/-- The stage-2 Collatz target quiver for the input `n` (computable). -/
def collatzTargetSC2 (n : ℕ) : Mat (NSC2 (twoGenRels collatzRels)) := tgtQSC2two collatzRels (collatzWord n)

/-- **The Collatz trajectory of `n` reaches 1 iff the two `196 × 196` quivers are mutation equivalent.** -/
theorem collatz_quiverSC2_iff (n : ℕ) :
    (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceSC2 (collatzTargetSC2 n) :=
  (isTrivial_collatzWord_iff' n).symm.trans (isTrivial_iff_mutEquivSC2two collatzRels (collatzWord n))

/-- The size: `196`. -/
theorem collatzSC2_size : NSC2 (twoGenRels collatzRels) = 196 := by
  rw [NSC2_twoGen, collatzRels_length]

end Collatz
