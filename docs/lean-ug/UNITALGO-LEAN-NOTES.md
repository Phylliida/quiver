# UNITALGO Lean notes (one-vertex extension algorithm)

Task: computable `decideUnitC (B : Mat n) : Costed Bool`, soundness, completeness from `CompSys`, polynomial cost.
Files: `lean/QuiverMutation/UnitAlgo*.lean` (new only).

## Plan (2026-11-29)

* `UnitAlgoAnc.lean`: `ancSet M H i` = strict H-ancestors by n rounds of predecessor closure; lemmas: subset of H,
  base, closure (stabilisation by card), transitivity, path soundness (`IsPathIn`), shrink under source mutation.
* `UnitAlgoRun.lean`: `StepOK`, `ValidRun`, `posCount` (indexed), snoc lemmas, `posCount_le` from
  `source_game_count` with `restrictM`; rank lemmas (source mutation, sink extension).
* `UnitAlgoDefs.lean`: `GOut`, `guardOK`, `mutG`, `ancLoop`, `gameC`, `insLoop`, `extC`, `checkB`, `decideUnitC`.
* `UnitAlgoGame.lean`: abstract game lemma with a `Good` predicate (never failed; done/blocked spec).
* `UnitAlgoSound.lean`, `UnitAlgoComplete.lean`, `UnitAlgoCost.lean`.

## Progress log
* UnitAlgoAnc.lean, UnitAlgoRun.lean, UnitAlgoDefs.lean compile (std axioms). `decideUnitC` moved to namespace
  `QuiverMutation` (coordinator's target shape); helpers in `QuiverMutation.UnitAlgo`.
* Coordinator message: use glue lemmas from `UnitGlue.lean` (blocked_min, intermediate_noblock, final_block,
  pivot_noblock, posDefZ_*, rank_*); do not prove them myself. My `rankOn_mutate_src`, `rankOn_insert_sink`,
  `posDefZ_start` were written before the message (kept, small). Target names: `decideUnitC_sound`,
  `decideUnitC_complete`, `cost_decideUnitC_le`, `PU`, `PU_mono`.
* `#eval` on n = 2,3 timed out (lazy function matrices) -- not used.
* Next: UnitAlgoGame.lean (abstract game lemma with `GameHyp`), UnitAlgoSound.lean, UnitAlgoCost.lean.

## Done (2026-11-29)

All files build (`lake build QuiverMutation`), std axioms only; root imports and `Tests/Axioms.lean` lines added.
(`Tests/Axioms.lean` as a whole takes > 2 min to run; the new lines were checked in a scratch file.)

* `UnitAlgoAnc.lean` (ancestors), `UnitAlgoRun.lean` (runs, `posCount_le`, rankings, `posDefZ_start`),
  `UnitAlgoDefs.lean` (algorithm), `UnitAlgoGame.lean` (`GameHyp`, `gameC_spec`), `UnitAlgoSound.lean`,
  `UnitAlgoCost.lean`, `UnitAlgoComplete.lean` (uses `UnitGlue`: `intermediate_noblock`, `final_block`,
  `pivot_noblock`).
* `decideUnitC_sound (B) (hB : IsSkew B) (h : (decideUnitC B).val = true) : MutationAcyclic B`
* `decideUnitC_complete (B) (hB : IsSkew B) (C : CompSys B) : (decideUnitC B).val = true`
* `cost_decideUnitC_le (B) : (decideUnitC B).cost ≤ PU n (Nat.size (maxAbs B))`, `PU n s = 64 (n+2)^9 (s+1)`,
  `PU_mono`, `PU_le : PU m s ≤ (m + s + 3)^14`.
* Design: the ancestor loop recomputes `ancSet` and mutates the first strict ancestor that is a source of `H`
  (a topological order); the game state carries `(M, ms)` with `M = mutateSeq ms B`. The abstract game lemma takes a
  predicate `Good` on runs (guard, ranking, closure under legal moves) and proves "done or blocked, never failed"
  by `posCount + fuel = n³ + 1` and `posCount_le` (from `source_game_count` on `restrictM _ (insert d H)`).
