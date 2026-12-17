# Checking the two-page mutation-acyclicity argument in Lean

Start with [`Polynomial.lean`](../../../lean/QuiverMutation/TwoPages/Polynomial.lean) for the theorem or [`Paper.lean`](../../../lean/QuiverMutation/TwoPages/Paper.lean) for the link between the geometry and an actual trial. The implementation is in [`Decide.lean`](../../../lean/QuiverMutation/TwoPages/Decide.lean), with its strict search in [`Schedule.lean`](../../../lean/QuiverMutation/TwoPages/Schedule.lean). All names below are in `QuiverMutation.TwoPages` unless otherwise qualified.

## What is proved

For every skew-symmetric integer matrix `B : Mat n`, let `s := (maxAbs B).size` (the binary length of the largest absolute entry, zero for zero). Then `two_pages_in_P` proves both

- `(decideC B).val = true ↔ MutationAcyclic B`, and
- `(decideC B).cost ≤ (n + s + 3)^174`.

Here `MutationAcyclic` means that some finite list of mutations produces an acyclic matrix; see `QuiverMutation/Basic.lean`. The input need not be connected. There is no promise of a frame, a correct order, or successful spectral tests. Both conclusions concern **the same executable**. It stops at the first successful trial, never falling back to a previous decider.

The cost is the repository's `Costed` **bit-weighted block charge**. Exact sign determination, transient widths, unsuccessful trials, order selection, the semidefinite branch, and component splitting are included. This is not a bound on the Lean interpreter, allocations, or an independently formalized machine-step semantics. `grid_cost` gives the more informative bound `2 * price 1 1 * (n+s+3)^66`. The connected bound has degree 65, summing components adds one, and replacing the coefficient by a power of the size parameter adds 108. These exponents are deliberately coarse. This theorem is separate from the cap-free algorithm's rational-arithmetic bound.

## Which part follows the short proof?

For a connected wild frame, `paper_trial` proves **with a single witness** that one of the `n+1` indices satisfies the height estimates *and* the executable `trialC` accepts that index. It takes a transported frame as a hypothesis. The end-to-end theorem above supplies this on the required branch and proves the converse without assuming it. The algorithm does not know the frame or the good index.

1. `grid_gap` in `Grid.lean` puts disjoint closed intervals of radius `(ρ²−1)/(3(n+2))` around `1 + (j+1)(ρ²−1)/(n+2)` for zero-based `j = 0,…,n`. At every positive rescaling, one interval misses all walls. `shared_cut` keeps a single section on that whole interval, not just at its center.
2. `Pencil`, `Separation`, `Section`, `Good`: a column and signed row of the adjugate kernel give simultaneous height functions. The mixed product is controlled by two kernel diagonals. Positivity at the interval endpoints then controls each hidden simple height despite the unknown relative scaling. `paper_window` gives the literal bound `R = (2^((n+s+2)^8))^(10*n)`: initial absolute heights are at most `R`, and every real root in the chart has absolute height at least `1/R`.
3. `Query` and `Reader` clear the grid denominator and implement signs and magnitude tests on integer polynomials by exact bisection. `magnitude_exact` also justifies skipping both shifted comparisons when a norm estimate certifies the band for every nonzero value.
4. `Descent`, `Strict`, `Bracket`, `Crossing`, `Schedule`: orientation, frozen priorities, sweeps, and halving restarts. Positive contacts require strict order and decrease. Contact two uses bounded doubling followed by binary division. The gap check can safely come after division because the independent coordinate cap limits the search. `Ready.jump` uses the sum of the two output heights. `recover_sim` transfers completeness from the verified sweep-barrier proof; the comparison algorithm is not called at runtime.
5. `recover_sound` in `Sound.lean` gives a root-frame certificate from success *without* hypotheses on the sign reader. `order_sound` in `Order.lean` then justifies the independent spectral sign criterion. `order_passes` proves completeness. `Decide` handles the other branches and arbitrary component splits.
6. `ProbeCost`, `LoopCost`, `Accounting`, `Polynomial` bound the actual charges. `ProbeCost` bounds both shifted polynomials; the search and loop bounds do not assume an honest frame on failed inputs.

This is **not a line-by-line formalization of all the cited literature**. The front end uses the existing proved spanning-tree Laurent selector (`Plane.Laurent.order_complete`) instead of the paper's LP construction. The semidefinite case uses the verified source game (`Plane.Bit.gameC`) instead of low-rank lookup and surface recognition. Underlying frame, spectral, and sweep lemmas come from the Lean library, not new axioms. The operational window uses the tighter `2^boxExp` (`cap_le_paper`), with explicit coordinate and schedule limits. In the full checkout the companion two-page manuscript is `main.pdf` in this directory. The portable Lean snapshot is source only.

## Reproduce

Use Lean `v4.30.0-rc2` and the pinned Mathlib commit `2f9133abd9b05667d66a6f624311c5f5e6868ab7`. With `elan`, Lake, Bash and Python 3 available, from the repository or unpacked snapshot root:

```sh
# In a fresh snapshot, verify integrity and fetch external dependencies.
sha256sum -c SHA256SUMS                  # snapshot only
(cd lean && lake exe cache get)          # when not already provisioned
bash docs/dyadic-descent/two-pages/check.sh
```

The script runs `lake build QuiverMutation.TwoPages.Audit` and then re-elaborates [`Audit.lean`](../../../lean/QuiverMutation/TwoPages/Audit.lean), so replayed Lake messages do not stand in for the check. It checks the 17 named reports against `propext`, `Classical.choice`, and `Quot.sound`. The nine `#guard` checks include the cyclic triangles `(12,2,10)` and `(202,2,200)`, a disconnected rejection and a nonzero charge. The guards are examples, not part of the proofs. [`audit.txt`](audit.txt) records the reports.

To inspect the statements in Lean after building:

```lean
import QuiverMutation.TwoPages.Audit
open QuiverMutation
#check TwoPages.paper_trial
#check TwoPages.grid_cost
#print axioms TwoPages.two_pages_in_P
```
