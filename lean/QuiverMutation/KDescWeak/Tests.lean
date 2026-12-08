import QuiverMutation.KDescWeak.Decide

/-!
# Regression tests for the weak-source / flat decision procedures (agent WEAK)

`#guard` lines fail the build if a result changes.

* Markov quiver `(2,2,2)`, `v = 𝟏`: a weak source (every step flat), flat orbit `{M, −M}`; not equivalent to the
  strict triangle `(4,4,4)`.
* The 5-vertex nonuniform register of the prover log (`v = (2,2,1,1,1)`, budgets `(4,4,6,6,2)`): its labelled flat
  orbit has exactly 4 matrices, as claimed in `FLAT-DECIDABILITY.md`.
* Flat directed cycles with weights 2 and `v = 𝟏`: flat orbits of sizes 11 (n = 5) and 29 (n = 7), the Lucas
  numbers of `FLAT-DECIDABILITY.md` (corank section).
* Corank 2 (`KDesc.Tests.S4`, strict source for `(5,6,6,3)`): its flat orbit is a point.
-/

namespace KDescWeak.Tests

open QuiverMutation KDescWeak

def Markov : Mat 3 := !![0, 2, -2; -2, 0, 2; 2, -2, 0]
def M3 : Mat 3 := !![0, 4, -4; -4, 0, 4; 4, -4, 0]
def P5 : Mat 5 := !![0, 2, -2, -2, 0; -2, 0, 2, 2, 0; 2, -2, 0, 2, -2; 2, -2, -2, 0, 2; 0, 0, 2, -2, 0]
def v5 : Vec 5 := ![2, 2, 1, 1, 1]
def C5 : Mat 5 := !![0, 2, 0, 0, -2; -2, 0, 2, 0, 0; 0, -2, 0, 2, 0; 0, 0, -2, 0, 2; 2, 0, 0, -2, 0]
def C7 : Mat 7 := fun i j =>
  if (j : ℕ) = ((i : ℕ) + 1) % 7 then 2 else if (i : ℕ) = ((j : ℕ) + 1) % 7 then -2 else 0
def S4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 4, 2; 6, -4, 0, -2; 0, -2, 2, 0]
def T4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 8, -2; 6, -8, 0, 2; 0, 2, -2, 0]

-- Markov
#guard decide (IsWeakSource Markov ![1, 1, 1])
#guard (flatOrbit Markov ![1, 1, 1]).length == 2
#guard wkMem Markov
#guard wkDecide Markov (mutateSeq [0, 2, 1, 0] Markov)
#guard wkDecide Markov M3 == false
#guard wkDecide M3 (relabel (Equiv.swap 0 2) (mutateSeq [1, 2, 0, 1] M3))
-- the 5-vertex register
#guard decide (IsWeakSource P5 v5)
#guard (flatOrbit P5 v5).length == 4
#guard wkMem P5
#guard wkDecide P5 (relabel (Equiv.swap 1 3) (mutateSeq [2, 3, 0, 4, 1, 2] P5))
#guard wkDecide P5 (mutateSeq [2] (relabel (Equiv.swap 0 4) P5))
#guard flatDecide P5 v5 (mutateSeq [0, 1, 0, 4] P5)
-- flat directed cycles (Lucas numbers)
#guard (flatOrbit C5 ![1, 1, 1, 1, 1]).length == 11
#guard (flatOrbit C7 ![1, 1, 1, 1, 1, 1, 1]).length == 29
#guard wkDecide C5 (mutateSeq [0, 2, 4, 1] C5)
#guard wkDecide C5 (mutateSeq [0, 2, 4, 1, 3, 3, 0] C5)
-- corank 2: the flat orbit of a strict source is a point
#guard (flatOrbit S4 ![5, 6, 6, 3]).length == 1
#guard flatDecide S4 ![5, 6, 6, 3] S4
#guard flatDecide S4 ![5, 6, 6, 3] T4 == false

end KDescWeak.Tests
