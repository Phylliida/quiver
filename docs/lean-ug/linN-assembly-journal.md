# LinN assembly journal

## Agent A–D

* 2026-11-30: start. Read LINN-BLUEPRINT.md. Next: read Lin28/Strategy.lean, LinN/Batched.lean, PhaseCost, CausalN, Lin28/Final.lean (krun_of_firings, reset_pattern).

## Agent E–G

* 2026-11-30: start. Read LINN-BLUEPRINT.md (whole), reduce-n-power.txt n⁵ part (lines 981–1450), INSIGHTS RN/RN5.
  Next: read LinN/Certificate, Count, CausalN, Budget, Geometric to learn the abstract interfaces; then write
  LinN/GroupsN.lean with abstract group combinatorics (step E).
* Design (A): `CfgN` with fields `st cur I bat rst aff` (field `bat` = blueprint's `B`, to avoid clash with `B : Mat n`).
  Nodes of the fold = all of `Fin n`, with `AS` = Gram matrix on `S = low y` extended by the identity
  (GCM under `Clean`), `pS` = pairings extended by `0`, `hαS` = heights on `S` (1 outside): no subtypes, and
  `AS`/`hαS` frozen while `S` is. `bcfg c y` = the BCfg view if `cur = some y` and `GoodN` holds, else fresh
  (robust: progress needs no global invariant). `FoldStep c c' y k σ`: BStep from `bcfg c y`, state = fireV
  (or unchanged at a round), control from the BStep output unless the bin of `y` drops (then cleared).
  `LStepN` = blocked | within | fold; `CountedN` same with `IsMacro k`.
