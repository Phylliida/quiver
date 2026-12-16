# Exact on-wall reduction and direct Laurent selection in Lean

**Two-sided correctness is proved for `QuiverMutation.Plane.direct`.** The
input may be empty or disconnected. The only hypothesis is skew-symmetry.
`MutationAcyclic B` means that some finite sequence of mutations of `B` is
acyclic. See [the Laurent proof map](LAURENT.md).

```lean
import QuiverMutation.Plane.Laurent.Main
open QuiverMutation

example {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    Plane.direct B = true ↔ MutationAcyclic B := Plane.direct_iff hB
```

* [Laurent/Main.lean](../../../lean/QuiverMutation/Plane/Laurent/Main.lean):
  `direct`, `direct_iff`, `direct_false_iff`, `direct_eq_staged`.
* [Laurent/Order.lean](../../../lean/QuiverMutation/Plane/Laurent/Order.lean):
  direct selection `orderP` and `order_complete`.
* [Complete.lean](../../../lean/QuiverMutation/Plane/Complete.lean):
  `reduce_complete` for any transported order and anchor, `staged_iff`.
* [Driver.lean](../../../lean/QuiverMutation/Plane/Driver.lean) and
  [Search.lean](../../../lean/QuiverMutation/Plane/Search.lean): the earlier staged
  driver and the shared exact on-wall search respectively.

`direct` uses one adjugate column and one topological sort on the indefinite
branch. On the semidefinite branch it chooses one reserved vertex by rational
elimination, keeping the source game's possible blocking pivot. The earlier
`staged` driver uses `Dyadic.selectD` and `decideUnitC`; `direct` uses neither.
Both use the exact height `A+F`, including zeros. There is no fallback to a
different reducer. These are **Lean algorithms**, not verification of Python
execution or of the text of the [v6.1 manuscript](../manuscript/v6.1/main.pdf).
The [costed solver and polynomial theorem](COST.md) are now in
[`Plane/Bit`](../../../lean/QuiverMutation/Plane/Bit/). `Plane.directC_val`
gives exact agreement with `direct`. `Plane.directC_bit_bound` gives
`C·Z^67` bit-weighted ticks, `Z = n + (maxAbs B).size + 3`. `Plane.direct_in_P`
combines correctness with a single-power bound `Z^169`. The theorem is
about the instrumented algorithm in its specified cost model; it is not a
verified instruction count for the Lean compiler, a Turing machine or Python.

## Build and check

From `quiver-mutation/lean` with the pinned Lean 4.30.0-rc2 and Mathlib:

```sh
export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH
lake build QuiverMutation.Plane.Bit.Check QuiverMutation.Plane.Laurent.Check QuiverMutation.Plane.Check
```

All 82 audited declarations (35 bit ledger, 19 Laurent, 28 staged) use only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, new axioms or `native_decide` in `Plane`. The 17 [Laurent checks](../../../lean/QuiverMutation/Plane/Laurent/Check.lean) cover the pencil, signs, order and inertia as well as finite/affine, excess-corank, empty and disconnected inputs. Nine additional
`#guard` checks pass: Q₅'s compressed trace and two invalid traces; the Q₅
scheduler with the exact integer row `(0,-6,5)` and boxes 64 and 2; an allowed
unit tie and a forbidden double-edge tie; and the empty and two-isolated-vertex
inputs. The tests are not proof assumptions. The Q₅ selector itself passed. A separate trial including the full Q₅
reducer did not finish in 180 s in the Lean interpreter. Use Python for
practical computations.

## What makes completeness work

The new proof has a reusable order-specific conclusion. Given a connected
skew input, a transported companion from a connected wild upper-labelled
acyclic quiver and its spectral data, **every** descent anchor succeeds with
the actual computed box and fuel (`reduce_complete`). One need not guess a
favorable anchor or rule out a wall. Both `direct_iff` and `staged_iff` obtain the order and
discharge these hypotheses internally.

The stages below refer to [QuiverMutation/Plane](../../../lean/QuiverMutation/Plane).

1. **The spectral height.** `Heights.oracle_spec` (the name in Lean is
   `Plane.oracle_spec`) proves exact signs on a transported order. `Kernel`
   proves congruence of the kernel matrix and expresses the actual row as a
   positive multiple of a point of the Coxeter axis, allowing a common
   negation of the transported frame. The derivative at the greatest simple
   real root is positive. No infinitesimal tilt is needed.
2. **Completing a wall.** `Cuts` allows an arbitrary subset of the points at
   level `u` to be added to the strict cut `tu < u`. This is still a section:
   levels decrease strictly along arrows. `Slice` identifies coordinates as
   Euler pairings with projective translates, so `row_compare` bounds a whole
   set of simultaneous choices by **one** mesh estimate. `Static` constructs
   an `Atlas`, a family of small weak chambers able to orient any prescribed
   collection of zero roots that contains no pair of opposites.
3. **Why the actual box is large enough.** `Size`, `Pencil`, `Rays`, `Mixed`
   and `AreaBound` prove `anchored_atlas`. The proof uses two supporting rays
   of the strict cut and the skew part of the section kernel, without scaling
   that kernel by the anchor entry. Squaring a mixed product and using the
   slope inequality permits its estimation by within-system entries alone.
   `area_mass` obtains the intermediate bound `4^n H^(2n)` before weakening
   to the manuscript's `4^n H^(3n)`. `chart_small` uses the row-sum estimate
   for the input companion inverse to return to input coordinates. The
   algorithm's `box` is unchanged.
4. **Why no earlier crossing invalidates the completion.** `Moves.Reach`
   (Lean: `Plane.Reach`) describes unguarded exchanges, not successful trips
   through the scheduler. `Chart` preserves real roots. `Mass` propagates
   positivity back from the final state of any finite history: a zero root
   cannot have disappeared since it is frozen. It suffices to bound the sum
   of simple coordinates. If the sum increased at a sign flip, adding a
   multiple of the nonnegative height to the sum would give a forbidden
   positive tie. `WallGap` adapts the dihedral gap to a nonnegative row with
   positive values at just the two compared roots. `Charts` handles unit
   ties by orienting the difference root as well as all frozen columns;
   the route argument then uses `DyadicDescent.route_lemma`.
5. **Guards and scheduling.** `Cross` first bounds the hypothetical
   contact-two endpoint. A nonzero integral coordinate of the difference
   vector then bounds the quotient by `2J`, without assuming that the capped
   search succeeded. `Divide` proves binary search correct including a zero
   remainder. `Rank`, `Travel`, `Advance`, `Walk`, `Barrier` and `Sweeps`
   show that a sweep either interrupts on a positive halving or completes
   without repeating a pair. This pays for stationary zero travellers even
   when no height decreases. `Budget`, `Fuel`, `Width` and `Schedule` combine
   that bound with the count of dyadic thresholds, including drops to zero.
   `TransportLaws` is an intermediate proposition, **proved** by
   `transport_laws` in `Complete`, not assumed in the final iff.
6. **Endpoint and components.** `Core`, `Exchange`, `Replay`, `Sound` and
   `Driver` supply one-sided correctness. `Connected` proves that the reverse
   real-root certificate cannot split a connected input: a component coloring
   is constant on the support of each real root. `Schedule` applies the old
   proved selection, semidefinite and component results. The independent
   certificate verifier `check_sound` is not needed to trust the search.

## Cost scope and further work

* [`Bit/Check.lean`](../../../lean/QuiverMutation/Plane/Bit/Check.lean)
  adds 15 guards (41 across the three targets) for component decisions,
  two complete indefinite trials (YES and NO), exact signs and capped binary search. See [COST.md](COST.md) for the
  cost model, proof modules and boundary between Lean-checked inequalities
  and per-block implementation assumptions.
* A more concrete machine-level refinement could replace remaining local
  block tariffs by a fully specified bit machine and a simulation proof.
  This differs from optimizing the runtime of the Lean interpreter.
* The structural stopping-rule variants in `../stop-free/` do not have the
  same search or cutoffs; the cost bound here does not cover them.
