# LEVB2 — O(m) step-5 sorts for small folds and PD blocks (option B, oracle side)

## Goal (coordinator, 2026-12-23)
For an exact O(n⁴Z), every step-5 sort must cost O(m) except large affine folds (charged to Theorem 7.7's
incidences). LEVICT4c's oracle `sortBlockC` (`SimpleDesc/EvictSort5*.lean`) merge-sorts every affine fold. Build a
refined oracle `sortBlockC2` (new files `SimpleDesc/EvictSmall*.lean` only) with the same inputs and the same value
theorem (`sortBlockC2_val`: value = `bulkJ …`, same hypotheses as `sortBlockC_val`), and cost theorems:
1. **Small affine folds** (`¬ large`, with "large" exactly as defined in `EvictIncDefs.lean` via `cnorm`; prove the
   link `cnorm = ‖λ‖²` for the identified model if needed, LEVICT-PROOF Lemma 7.1: small ⇒ Σ|X_i| ≤ 16m):
   cost ≤ K·(m+1), via the Lemma 8.1 bucket merge: Ã is done (`bucketC_val`, `bucketC_cost_small`,
   `atSort_bucket` in EvictCoordBucket.lean); do the **D̃ case** (nearest integers, residuals in [−½, ½], split each
   run at 0 into monotone lists of |ρ|, parity correction re-inserted; LEVICT-PROOF §8.1 Lemma 8.1 proof).
2. **Large affine folds:** cost ≤ K·(m·(log₂ m + 1) + 1) (as now).
3. **PD blocks:** cost ≤ K·(m+1) under a block-level hypothesis that the run provides at step 5. `sortBlockC_cost_pd`
   uses "≤ 4 positive pairings on C"; check LEVICT-PROOF Lemma 6.5 / §8.1 ("at most five runs") and LEVICT4a's
   `pos_count_le` (needs the entrant fired positively). Provide the O(m) bound under the hypothesis matching
   Lemma 6.5's situation (entrant `x`, `C` its component, the state right after the entrant's firing), state it
   precisely, and say which run facts it needs (a later agent LEVB3 discharges it from the call invariants).
4. Identification cost included (`idOK_of_block` makes it unconditional, as in `sortBlockC_cost'`).
Headlines (unconditional except the block-level hypotheses): `sortBlockC2_val`, `sortBlockC2_cost_small`,
`sortBlockC2_cost_large`, `sortBlockC2_cost_pd`, in a new `EvictSmallCheckAxioms.lean`.
**Ownership:** new files `EvictSmall*.lean` only. Read-only: EvictSort5*, EvictCoord*, EvictInc*, all others. A
parallel agent LEVB1 is refactoring the rule layer (EvictRule, EvictCall, EvictOps, EvictTrace, EvictInc*, …) in place;
do not depend on `sortJ_eq_bulk` or on the replay (`pdSort`), only on `bulkJ`, `BlkOK`, `sortBlockC` internals,
EvictCoord*, and the `cnorm`/large definitions (LEVB1 will not change those).

## Current state
- 2026-12-23: started. Read COMMON, brief, LEVICT4c, LEVICT4a section, paper §6/§8.1. Reading Oracle/Bound/Coord code.

## Log
