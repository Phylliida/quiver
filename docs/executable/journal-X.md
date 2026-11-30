# journal-X (group -> quiver exporter)
- Sun Nov 29 11:11:46 PM PST 2026: start. Task: Exec/Export.lean (verified fast entries + sparse dump), Exec/Group2Quiver.lean (main), one lean_exe stanza in lakefile, demos. Reading PingPong Gen/idx, Mathlib finProdFinEquiv/finSumFinEquiv/finTwoEquiv/List.prod defs.
- Sun Nov 29 11:11:56 PM PST 2026: reading Mathlib Equiv defs (finSumFinEquiv, finProdFinEquiv, finTwoEquiv) and List.prod
- Sun Nov 29 11:13:51 PM PST 2026: checking hardware and whether Mathlib .c/.o artifacts exist (exe linking needs .o of all imports)
- Sun Nov 29 11:14:09 PM PST 2026: 64 cores; Mathlib has .c but no .o -> exe link needs ~8400 .o compiles. Plan: add lean_exe stanza now + stub Group2Quiver.lean (imports PerProgram) and start 'lake build group2quiver' in background to precompile Mathlib .o while writing Export.lean
- Sun Nov 29 11:14:15 PM PST 2026: starting background 'lake build group2quiver' (stub) to compile Mathlib .o; log in scratchpad/exe-build1.log
- Sun Nov 29 11:15:46 PM PST 2026: checking lemma names (mergeSort mem, mulVec_single_one, reindex_apply, getElem_toArray) in scratch-X/Names.lean
- Sun Nov 29 11:15:58 PM PST 2026: writing Export.lean draft (Q4 data, w4, generic caches EF/KF/pF/dF, eTg, cand + completeness, rowG/dump, prep, fastEntry)
- Sun Nov 29 11:16:49 PM PST 2026: first targeted build of Exec.Export (part 1-3, no proofs of completeness yet)
- Sun Nov 29 11:17:07 PM PST 2026: fix ambiguous bil -> Tang.bil
- Sun Nov 29 11:17:32 PM PST 2026: experimenting with completeness proof in scratch-X/Cand.lean
- Sun Nov 29 11:17:46 PM PST 2026: printing unsolved goals
- Sun Nov 29 11:18:13 PM PST 2026: viewing remaining goals (Tri rows)
- Sun Nov 29 11:18:55 PM PST 2026: writing full completeness proof attempt with mem_gadsAt lemma
- Sun Nov 29 11:19:16 PM PST 2026: diagnose remaining goal (push Not; skip fallback)
- Sun Nov 29 11:19:35 PM PST 2026: add 'exact Or.inl (mem_allKp m _)' alternative; then move proofs into Export.lean
- Sun Nov 29 11:19:53 PM PST 2026: stub exe build finished; checking log + running stub
- Sun Nov 29 11:21:47 PM PST 2026: completeness proof works in scratch; stub exe built in 5m18s (Mathlib .o done). Now appending mem_gadsAt/mem_cand_of_ne + rowG/dumpG + rels-level (normals, Vr, prep, dump, fastEntry, X/Y rows) to Export.lean
- Sun Nov 29 11:22:13 PM PST 2026: fix ambiguous LT -> Tang.LT
- Sun Nov 29 11:22:59 PM PST 2026: Export.lean builds. Removing unused simp arg; writing Group2Quiver.lean (CLI: PRES [--word W] [-o PREFIX] [--stats])
- Sun Nov 29 11:23:45 PM PST 2026: Group2Quiver.lean written; building 'lake build group2quiver' (targeted)
- Sun Nov 29 11:24:17 PM PST 2026: writeDump takes IO.FS.Stream (stdout is a Stream); files via Stream.ofHandle
- Sun Nov 29 11:24:54 PM PST 2026: exe built. Creating examples in docs/executable/examples and running --stats on all four
- Sun Nov 29 11:24:59 PM PST 2026: no /usr/bin/time; using bash time
- Sun Nov 29 11:25:21 PM PST 2026: writing outputs (-o) for the four examples with words: free1 u=a, z2 u=aa, zsq u=[a,b], s3 u=ab; measuring sizes
- Sun Nov 29 11:25:43 PM PST 2026: generating cross-check scratch-X/Cross.lean (random samples from free1.B/X, z2.B, zero pairs, lower triangle) vs direct quiverOf
- Sun Nov 29 11:25:47 PM PST 2026: running cross-check (direct quiverOf via interpreted #eval)
- Sun Nov 29 11:33:17 PM PST 2026: cross-check OK: 47 entries (free1 B 19, free1 X 15, Z2 B 13; incl. zeros, lower triangle, diagonal), 0 mismatches; direct Z2 eval 415s for 13 entries. Now axioms + S4 stats
- Sun Nov 29 11:33:35 PM PST 2026: axioms standard only. S4 stats: mT 70, N 84232, nnz 247680, 1.49 s. Final targeted builds + warning check + scan forbidden tokens
- Sun Nov 29 11:34:06 PM PST 2026: fixing Export header docstring names (prep_M7, ET_eq, pT_eq, dF_eq) + adding demo table
- DONE (2026-11-29). Files: lean/QuiverMutation/Exec/Export.lean (532 lines), lean/QuiverMutation/Exec/Group2Quiver.lean (170 lines),
  lakefile.lean: +1 lean_exe stanza (only edit). `lake build group2quiver` OK (first exe build 5m18s: compiles Mathlib .o; later ~30 s).
  Axioms (fastEntry_eq, mem_dump, mem_dumpB, mem_dumpX, mem_cand_of_ne, prep_M7, toMat_w4): propext, Classical.choice, Quot.sound.

  Demo (compiled, 64-core box, single thread; time = bash `real` for writing B and X files):
  | group | file | k | rels | mT | N | nnz B (i<j) | nnz X (i<j) | max bits B/X | time (B+X write) | B file | X file | word u |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|
  | <a> | free1.txt | 1 | 0 | 6 | 1,160 | 2,944 | 2,952 | 29/59 | 0.10 s | 39.6 KB | 40.6 KB | a |
  | Z/2 | z2.txt | 1 | 1 | 12 | 3,380 | 9,184 | 9,192 | 61/91 | 0.18 s | 161.5 KB | 164.1 KB | a a |
  | Z^2 | zsq.txt | 2 | 1 | 16 | 5,500 | 15,264 | 15,272 | 105/135 | 0.27 s | 342.6 KB | 349.0 KB | [a,b] |
  | S_3 | s3.txt | 2 | 3 | 32 | 19,100 | 54,944 | 54,952 | 136/150 | 1.22 s | 1.45 MB | 1.46 MB | a b |
  | S_4 (stats only) | s4.txt | 3 | 6 | 70 | 84,232 | 247,680 | - | 249 | 1.49 s (--stats) | - | - | - |
  (--stats with word "1": nnz/max-bits columns above; X max bits depend on u.)
  Cross-check vs direct quiverOf (#eval, scratch-X/Cross.lean): 47 entries (free1 B: 19, free1 X(u=a): 15, Z/2 B: 13;
  random nonzero lines + random absent pairs (=0) + a lower-triangle entry (=-b) + a diagonal entry), 0 mismatches.
  Direct quiverOf: free1 ~0.2 s/entry, Z/2 ~32 s/entry (415 s for 13) vs whole matrix in 54 ms.
