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
(2) DONE (std axioms): FeST/Cert.lean (checker), CertX7.lean, CertE6ell.lean, E7ell/ (4 parts), E8ell/
(32 parts; 14 CPU-min, 50 s wall), Exceptional.lean (11 quivers qE6..qX7, `exceptional`, `exceptional_mutFinite`,
`MutEquivTo`, `IsExceptionalType`), Converse.lean (`mutFinite_of_surface_or_exceptional`,
`mutFinite_of_decomposable_or_exceptional`). Mutation.lean also has `MutFinite.submatrix`,
`MutFinite.of_gmutateSeq_eq`, `mutFinite_of_sub`. Generators: scripts/gen_cert.py, scripts/gen_sub.py.
NEXT: (3) pieces: (3a) less3 (DO Thm 4 / FeST Thm 2.6), restriction lemma, non-decomposability of E6/X6,
(3d) §6 enumeration orders 7..11 (theorem for quivers containing E6/X6 up to mutation).

## Plan
docs/formalization-survey/surf3/PLAN.md. Build: docs/formalization-survey/surf3/scripts/build.sh File

## Log
- 2026-12-08 start.
- (1) done; status message sent to main.
- (2) done; status message sent to main.

## HANDOFF
- nothing yet.
