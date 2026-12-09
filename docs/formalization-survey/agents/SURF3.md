# SURF3 journal

## Goal
FeST classification (Felikson–Shapiro–Tumarkin 0811.1703, Thm 6.1 + FST Thm 13.3) in Lean, dir
lean/QuiverMutation/FeST/, docs docs/formalization-survey/surf3/. Order: (1) block decompositions <=> surface quivers
(dart model); (2) "<=": surface quivers mut-finite + 11 exceptional classes finite (certified); (3) "=>" FeST §5-6.
Status messages to main after (1) and (2). Rules: COMMON.md.

## Current state
2026-12-08: PART (1) DONE (all std axioms, CheckAxioms.lean). Files: Blocks (defs), Local (triangle table),
SurfDecomp (`Bmat_decomposable`), Piece (puzzle pieces, decide), BlockSurf (`Build.G`, `Build.e`, `Bmat_e`,
`Build.connected`, `decomposable_iff_gluing`), Mutation (`Decomposable.gmutate(Seq)`, `MutFinite`, `QConn`,
`mutFinite_of_gluing`, `Decomposable.mutFinite`, `decomposable_iff_gluing_conn`).
NEXT: (2) certified finiteness of the 11 exceptional classes.

## Plan
docs/formalization-survey/surf3/PLAN.md. Build: docs/formalization-survey/surf3/scripts/build.sh File

## Log
- 2026-12-08 start.
- (1) done; status message sent to main.

## HANDOFF
- nothing yet.
