import QuiverMutation.KDesc.Compute

/-!
# Regression and timing tests for the computable layer (BLUEPRINT-K, milestone K3)

`#guard` lines fail the build if a result changes; the `#eval timeKD …` lines print wall-clock times
(interpreter). They guard against the closure blowup described in `Compute.lean` (performance note): with
naive closures the 7×7 test takes more than ten minutes, with materialized states about a second.

* rank 3: the cyclic triangle with weights `(4,4,4)` (kernel `(1,1,1)`, budgets `4 > 2`) is a strict source;
  the Markov quiver (weights `(2,2,2)`) is flat (budget `2 = 2·1`), hence rejected;
* the kernel-dimension-2 counterexample `S4`, `T4 = μ₄ S4` of BLUEPRINT-K §2.3: both are strict sources for
  suitable vectors but `adj = 0` (rank 2), so both are rejected from the class 𝒦 (`dim ker = 1`);
* the 7×7 strict source `B7` and `T7 = mutateSeq [0,3,1,5,2,6,4,0,2] B7` (10-digit entries, `L = 9`).
-/

namespace KDesc.Tests

open QuiverMutation KDesc

def M3 : Mat 3 := !![0, 4, -4; -4, 0, 4; 4, -4, 0]
def Markov : Mat 3 := !![0, 2, -2; -2, 0, 2; 2, -2, 0]
def S4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 4, 2; 6, -4, 0, -2; 0, -2, 2, 0]
def T4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 8, -2; 6, -8, 0, 2; 0, 2, -2, 0]
def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2;
  0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]
/-- `T7 = mutateSeq [0, 3, 1, 5, 2, 6, 4, 0, 2] B7`, written out. -/
def T7 : Mat 7 := !![0, 322210, -4, 48, 3998, 34, 12377148;
  -322210, 0, 85548, -15222, -176043984, -204480, 192;
  4, -85548, 0, -12, 1124, -6, -3286186;
  -48, 15222, 12, 0, -16534, -4, 584818;
  -3998, 176043984, -1124, 16534, 0, 7676, 6762521680;
  -34, 204480, 6, 4, -7676, 0, 7854900;
  -12377148, -192, 3286186, -584818, -6762521680, -7854900, 0]

-- rank 3
#guard kdSource M3 == some M3
#guard kdSource (mutateSeq [0, 1, 2, 0, 1, 2] M3) == some M3
#guard kdDecide (relabel (Equiv.swap 0 1) (mutateSeq [2, 0, 1] M3)) M3
#guard kdMem Markov == false
#guard kdDecide M3 Markov == false
-- kernel dimension 2: rejected from 𝒦
#guard posKer S4 == none
#guard kdMem S4 == false
#guard kdMem T4 == false
#guard kdDecide S4 T4 == false
-- 7 × 7
#guard mutateSeq [0, 3, 1, 5, 2, 6, 4, 0, 2] B7 == T7
#guard kdSource T7 == some B7
#guard kdDecide (relabel (Equiv.swap 0 3) T7) B7
#guard kdSource (mutateSeq [0, 3, 1, 5, 2, 6, 4, 0, 2] B7) == some B7
#guard kdDecide B7 (B7 + B7) == false

/-- Print a result and the wall-clock time taken to compute it. -/
def timeKD (name : String) (f : Unit → Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{name}: {r}"
  let t1 ← IO.monoMsNow
  IO.println s!"  {t1 - t0} ms"

#eval timeKD "rank 3 (4,4,4) after 6 mutations, kdSource" fun _ =>
  kdSource (mutateSeq [0, 1, 2, 0, 1, 2] M3) == some M3
#eval timeKD "rank 3 Markov (2,2,2), kdMem (expect false)" fun _ => kdMem Markov
#eval timeKD "rank 2 counterexample S4, kdMem (expect false)" fun _ => kdMem S4
#eval timeKD "7x7 T7, kdSource = B7" fun _ => kdSource T7 == some B7
#eval timeKD "7x7 relabelled T7 vs B7, kdDecide" fun _ => kdDecide (relabel (Equiv.swap 0 3) T7) B7

end KDesc.Tests
