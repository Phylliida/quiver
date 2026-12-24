# LEVB3 — costed local eviction with the worklist replay: O(n⁴Z) on every input (option B, assembly)

## Goal (coordinator, 2026-12-23)
LEVICT4d (`agents/LEVICT4d.md`, `SimpleDesc/EvictCost*.lean`) proved `descendEvKC_cost_le` ≤ 2⁴⁹(log₂n+1)n⁴Z for
the least-first rule. Remove the log factor for the worklist rule of LEVB1 (`descendEvW`, replay `pdRepW` in
`EvictRepW.lean`):
- Costed worklist replay with O(1 + deg) per firing and per pop (degree ≤ 4 on PD blocks, `deg_le_four`), value
  equality with `pdRepW`; O(m²) per call (≤ 4m² firings, `play_length_sq`).
- Step 5 through LEVB2's oracle `sortBlockC2` (EvictSmall*): O(m) for PD and small affine folds, O(m log m) for
  large ones, charged to the incidence counter of LEVICT4b's three-budget rule (`descendEvL3`, limit
  `4096·b²·n³·Z`); Σ m log(2m) ≤ b·N_inc and b³ ≤ c·n. Discharge LEVB2's PD block-level hypothesis from the call
  invariants.
- Budgeted rule `descendEvWK` := unit-diagonal check + the three-budget limited worklist rule; headlines:
  `descendEvWKC_val` (costed value = `descendEvWK`, every input), **`descendEvWKC_cost_le` ≤ C·n⁴·Z** on every input
  (1 ≤ n, 1 ≤ Z, standard fuels), **`descendEvWK_valid`** (= `descendEvW` on valid inputs, via LEVB1's
  `descendEvWL3_valid`).
Reuse LEVICT4d's files (data structures, witnessSet rounds, entrant choice, frame writes) by import or adapted
copies. **Ownership:** new files `EvictCostW*.lean` only; everything else read-only.

## Current state
(not started; launch after LEVB1 fixes `pdRepW` and LEVB2 fixes `sortBlockC2`'s signature)

## Log
