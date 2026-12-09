# SURF3 journal

## Goal
FeST classification (Felikson–Shapiro–Tumarkin 0811.1703, Thm 6.1 + FST Thm 13.3) in Lean, dir
lean/QuiverMutation/FeST/, docs docs/formalization-survey/surf3/. Order: (1) block decompositions <=> surface quivers
(dart model); (2) "<=": surface quivers mut-finite + 11 exceptional classes finite (certified); (3) "=>" FeST §5-6.
Status messages to main after (1) and (2). Rules: COMMON.md.

## Current state
2026-12-08 (end of session): parts (1), (2) complete; (3) pieces 3a/3b/3c/3e + Lemma 6.4 complete; see HANDOFF.
Earlier: PART (1) DONE (all std axioms, CheckAxioms.lean). Files: Blocks (defs), Local (triangle table),
SurfDecomp (`Bmat_decomposable`), Piece (puzzle pieces, decide), BlockSurf (`Build.G`, `Build.e`, `Bmat_e`,
`Build.connected`, `decomposable_iff_gluing`), Mutation (`Decomposable.gmutate(Seq)`, `MutFinite`, `QConn`,
`mutFinite_of_gluing`, `Decomposable.mutFinite`, `decomposable_iff_gluing_conn`).
(2) DONE (std axioms): FeST/Cert.lean (checker), CertX7.lean, CertE6ell.lean, E7ell/ (4 parts), E8ell/
(32 parts; 14 CPU-min, 50 s wall), Exceptional.lean (11 quivers qE6..qX7, `exceptional`, `exceptional_mutFinite`,
`MutEquivTo`, `IsExceptionalType`), Converse.lean (`mutFinite_of_surface_or_exceptional`,
`mutFinite_of_decomposable_or_exceptional`). Mutation.lean also has `MutFinite.submatrix`,
`MutFinite.of_gmutateSeq_eq`, `mutFinite_of_sub`. Generators: scripts/gen_cert.py, scripts/gen_sub.py.
(3a) DONE: FeST/Less3.lean `fest_thm_2_6` (connected, n ≥ 3: MutFinite ↔ all |entries| ≤ 2 in class;
DO max-arrows argument made effective: grow3 / three_not_mutFinite on BBH.cycQ triples).
(3b) DONE: FeST/FibSys.lean (fibre systems ⇔ block decompositions; `FibSys.decomposable`, `FibSys.ofDecomp`,
`FibSys.comap`, `Decomposable.submatrix` = FeST Remark 4.2).
(3c) DONE: FeST/Twin.lean: twin lemma (3 in/out-neighbours of a vertex in a decomposable quiver ⇒ two are
twins), `not_decomposable_of_triple`, `exceptional_not_decomposable` (all 11), `IsExceptionalType.not_decomposable`,
`not_decomposable_of_mutEquivTo`.
(3e) DONE: FeST/Three.lean `do_thm_4` (connected 3-vertex: MutFinite ↔ triple ∈ allowed3, 28 triples),
`tri_allowed_of_mutFinite` (local 3-vertex filter for enumerations).
NEXT: (3) pieces: (3a) less3 DONE (DO Thm 4 / FeST Thm 2.6), restriction lemma, non-decomposability of E6/X6,
(3d) §6 enumeration orders 7..11 (theorem for quivers containing E6/X6 up to mutation).

## Plan
docs/formalization-survey/surf3/PLAN.md. Build: docs/formalization-survey/surf3/scripts/build.sh File

## Thm 5.2 plan
Written in docs/formalization-survey/surf3/PLAN.md, section "Plan for FeST Thm 5.2".

## Log
- 2026-12-08 start.
- (1) done; status message sent to main.
- (2) done; status message sent to main.
- (3a) Thm 2.6, (3b) submatrix, (3c) twin lemma / exceptional non-decomposable, (3e) DO Thm 4, Lemma 6.4 done;
  Thm 5.2 plan written to PLAN.md (coordinator request). Session ended with final report.

## HANDOFF
DONE (all std axioms, FeST/CheckAxioms.lean, build: `lake build QuiverMutation.FeST.CheckAxioms`):
- (1) FST Thm 13.3 dictionary: `Decomposable` (Blocks.lean), `Bmat_decomposable` (SurfDecomp), `decomposable_iff_gluing`
  (+ `_conn`, BlockSurf), mutation invariance `Decomposable.gmutate(Seq)/grelabel`, `Decomposable.mutFinite` (Mutation).
- (2) converse: `exceptional` (11 quivers, Exceptional.lean), `exceptional_mutFinite` (certs CertX7, CertE6ell, E7ell/,
  E8ell/ + subquiver reductions), `mutFinite_of_surface_or_exceptional`, `mutFinite_of_decomposable_or_exceptional`.
- (3) pieces: `fest_thm_2_6` (Less3), `Decomposable.submatrix` (FibSys), twin lemma + `exceptional_not_decomposable`,
  `IsExceptionalType.not_decomposable` (Twin), `do_thm_4` + `tri_allowed_of_mutFinite` (Three), `fest_lemma_6_4`
  (Mutation), `MutFinite.submatrix`, `MutFinite.of_gmutateSeq_eq`, `mutFinite_of_sub`.
NOT DONE (precisely):
- FeST Thm 5.2 (min. non-decomposable ≤ 7 vertices): plan in surf3/PLAN.md §"Plan for FeST Thm 5.2". Useful tools
  now: FibSys view (2-element fibre vertices are in no other triangle; twin lemma style local arguments).
- FeST Thm 5.11 / Cor 5.12 (enumeration orders ≤ 7 + decomposition certificates) and §6 enumeration (orders 7..11).
  Plan: classes reps L_k; extension candidates R + vertex, weights in [-2,2] (fest_thm_2_6), pruned by the 3-vertex
  filter `tri_allowed_of_mutFinite`; survivor counts (scripts/ext_count.py): E6 732, X6 36, E7 2190, Ẽ6 2190, X7 23,
  E8 6564, Ẽ7 6564, E6^(1,1) 1460, Ẽ8 19686, E7^(1,1) 4375, E8^(1,1) 13123 (~57k total). Each survivor needs an
  infiniteness path (to |b| ≥ 3) or an equivalence certificate (use Cert-tree codes: path to a code in the target
  class tree; trees exist for E_k^(1,1), X7; build trees for E7, E8, Ẽ6, Ẽ7, Ẽ8 with gen_cert.py). Kernel-side
  enumeration must be a pruned search with a completeness lemma (no 5^10 brute force). Missing graph lemma: a
  connected quiver with a connected full subquiver on U (|U| < n) has a vertex v ∉ U with S∖v connected (max-distance
  vertex from U).
- FeST Thm 6.1 and the Main Theorem "⇒" depend on all of the above.
Tooling: scripts/quivers.py (mutation, canonical forms, classes), exceptional.py (the 11, labels = Lean),
gen_cert.py (certificates; split mode), gen_sub.py (subquiver embeddings), localcheck.py, ext_count.py.
