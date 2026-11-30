# journal-E0
- Sun Nov 29 10:39:35 PM PST 2026: start. Reading BLUEPRINT-E.md §3, §4.1, §5 E0 row.
- Sun Nov 29 10:39:45 PM PST 2026: read blueprint; now listing WordProblem/, Tang/, scratch-E/ files
- Sun Nov 29 10:39:49 PM PST 2026: reading Size3.lean, Simulate.lean, Instance.lean, InstanceIff.lean
- Sun Nov 29 10:39:52 PM PST 2026: reading Simulate.lean and Presentation.lean, Defs.lean
- Sun Nov 29 10:39:57 PM PST 2026: reading ModMachine.lean, Defs.lean
- Sun Nov 29 10:40:19 PM PST 2026: reading Presentation.lean
- Sun Nov 29 10:40:24 PM PST 2026: reading rest of Presentation.lean (main theorem names)
- Sun Nov 29 10:40:30 PM PST 2026: grepping Tang for mT, gList, vT, Lodd, Kstar, Emat, Dof definitions
- Sun Nov 29 10:40:34 PM PST 2026: reading Words.lean, Frame.lean head, QuiverReduction M7 area, RowOrbit fRow
- Sun Nov 29 10:40:42 PM PST 2026: reading QuiverReduction (M7/Kstar/Gw), RowOrbit fRow, Lam LT, PingPong gmat for memo notes
- Sun Nov 29 10:40:49 PM PST 2026: reading Tang/Main.lean, WordProblem/Main.lean for existing chain style
- Sun Nov 29 10:42:42 PM PST 2026: reading M6/attach/scale/I6/Fr/Gad/Tri definitions for memo notes
- Sun Nov 29 10:42:47 PM PST 2026: reading M6/I6/Fr/Gad defs in Gadget/Core, attach in Unfreeze
- Sun Nov 29 10:42:51 PM PST 2026: reading M6 def in MainComp
- Sun Nov 29 10:43:00 PM PST 2026: creating scratch-E0/Names.lean to check lemma names
- Sun Nov 29 10:43:11 PM PST 2026: checking namespaces used by other Exec files
- Sun Nov 29 10:43:15 PM PST 2026: grep namespace lines in Exec files
- Sun Nov 29 10:45:09 PM PST 2026: plan fixed: (1) halts_iff_mutEquiv, (2) closed forms via block decomposition of range M (quads), simp for presRels/mT, rfl for NT, (3) generic finite table builder mkTable with Bool check tableOK by decide, std->TM0 conversion stdToTM0, toy + antihydra. Checking Dir DecidableEq, Mat, List.mem_range' names
- Sun Nov 29 10:45:19 PM PST 2026: writing first draft of Exec/PerProgram.lean (parts 1-2)
- Sun Nov 29 10:46:03 PM PST 2026: first targeted build of Exec.PerProgram
- Sun Nov 29 10:46:42 PM PST 2026: fixing: 5-block split (glD, erD singletons as range' _ 1), comp_def in quads_length, length_nil in presRels_length
- Sun Nov 29 10:47:21 PM PST 2026: fix rewrite in range_M_split (2*nQ form), rebuild
- Sun Nov 29 10:48:25 PM PST 2026: scratch test: parser of bbchallenge string by decide, tableOK by decide, timing of direct evals
- Sun Nov 29 10:48:36 PM PST 2026: parser decide works (6s). Now appending part 3 (mkTable, toy, antihydra) to PerProgram.lean
- Sun Nov 29 10:49:27 PM PST 2026: Antihydra N = 882867421892 (by eval + hand check); fix value, build
- Sun Nov 29 10:49:49 PM PST 2026: maxRecDepth at line 412; inspect
- Sun Nov 29 10:50:01 PM PST 2026: antihydra_N via rw closed forms + rfl instead of congrArg (unifier unfolded NT)
- Sun Nov 29 10:50:29 PM PST 2026: scratch: print axioms + time direct evals (toy sizesDef, antihydra quads/rels)
- Sun Nov 29 10:51:31 PM PST 2026: switching stdToTM0 to shared intermediate states keyed by (d,Y): nQ = 3Q for any nSym (matches blueprint nQ<=3Q; same 18 for Antihydra); adding direct-eval cross-checks + extra closed-form evals
- Sun Nov 29 10:52:07 PM PST 2026: build OK; reviewing whole file
- Sun Nov 29 10:52:15 PM PST 2026: reviewing rest of file
- Sun Nov 29 10:52:49 PM PST 2026: adding full table-semantics lemmas antihydra_δ_main/_mid/_out (interval_cases+rfl)
- Sun Nov 29 10:53:29 PM PST 2026: checking PerProgram warnings
- Sun Nov 29 10:54:51 PM PST 2026: measuring toy normals (max word length, bit size of wmat entries) for exporter notes, in scratch-E0/Measure.lean
- Sun Nov 29 11:05:04 PM PST 2026: Measure timed out; reading partial output (suspect wmat = function-matrix product, exponential)
- Sun Nov 29 11:05:15 PM PST 2026: stopping background Measure task bgwpmt7ha; will measure in smaller pieces
- Sun Nov 29 11:05:22 PM PST 2026: Measure2: lengths only + wmat timing on prefixes of 8/12/16/20 letters
- Sun Nov 29 11:06:01 PM PST 2026: measured: toy longest normal 269 letters (total 1,103,019), Antihydra longest relator 1724 (total 328,552); wmat (function-matrix List.prod) is exponential: 16 letters = 0.73s interpreted, doubling per letter; ~4 bits/letter growth. Now finalizing docstring + axioms comment
- Sun Nov 29 11:06:17 PM PST 2026: docstring + axiom comment written; final targeted lake build + axioms
- DONE (2026-11-29): lean/QuiverMutation/Exec/PerProgram.lean, 490 lines; targeted lake build OK, no warnings in the file;
  axioms: only propext/Classical.choice/Quot.sound. Toy row = §3.1 exactly; Antihydra: nQ 18, nS 2, M 41, quads 168,
  nbGens 172, rels 674, mT 234,900, N 882,867,421,892.
  Notes for exporter: wmat is exponential (function-matrix List.prod) -> need data-level wmat; memoise gList/vT (array),
  Lodd (mT^2 pass), Kstar (= Lodd + max_{i!=j}|A_ij|/2, provable), pT/Gw/lam (depend on Kstar), LT u (one wmat of commW u);
  dense/sparse export infeasible even for toy (main block ~16 mT^2 = 1.77e9 entries of ~2k bits).
