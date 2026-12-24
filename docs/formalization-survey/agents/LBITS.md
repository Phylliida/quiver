# LBITS — bit sizes in the worklist local eviction

## Goal (coordinator, 2026-12-24)
The analogue of PBITS/PBITS2 (`agents/PBITS.md`, `agents/PBITS2.md`, files `SimpleDesc/PhaseBits*.lean`) for local
eviction with the worklist replay: explicit bounds, on **every** input with `U i i = 1`, `|U i j| ≤ s`,
`|h₀ j| < 2^Z`, at the standard fuels/budgets, for every integer and every rational numerator/denominator in a run of
`descendEvW` / the budgeted `descendEvWK` (`SimpleDesc/EvictCostWOuter.lean`): outer states and frame writes, call
states `(W, A, R, snap, srv)`, pairings and heights, pruning/witness tests (growth vectors), the worklist replay,
the step-5 oracle's internals (`sortBlockC2`: model coordinates `λ`, bucket merge / merge sort keys, totals,
corrections, `largeC`'s `Σλ²` and `256 m L²`), the fallback reflection, and the values tested in a final failing
trial. Target O(log s + n²Z²) bits (LEVICT-PROOF §8.2 "Bit lengths": `U_call ≥ 0`, `Σ U_call h < 3H₀/2` up to the last
operation; coordinate data denominators divide `rL` or `2L`; `w` divides `det G_FF`). Reuse PBITS' statement shape
(`ReachPh`-style reachability + `TP`-style call invariants, `bitV`) and lemmas wherever the operations coincide.
Files: new `SimpleDesc/EvictBits*.lean` only (+ `EvictBitsCheckAxioms.lean`). Everything else read-only.

## Current state
(not started)

## Log
