# journal-C (S-C1 StdTM, S-C3 StdBridge)
- Mon Nov 30 12:59:46 AM PST 2026: start. Reading BLUEPRINT-S.md §4, §5-6; K211-PORT.md §(c); scratch-K211 probes; Exec/ZFMachine.lean.
- Mon Nov 30 12:59:51 AM PST 2026: reading BLUEPRINT-S §4 and §5-6
- Mon Nov 30 12:59:56 AM PST 2026: reading K211-PORT.md section (c) and probes
- Mon Nov 30 01:00:00 AM PST 2026: reading K211-PORT.md lines 100-122 and 210-300
- Mon Nov 30 01:00:05 AM PST 2026: reading probes IndexProbe/BridgeProbe and ZFMachine.lean header + k211Std/zfTable defs
- Mon Nov 30 01:00:10 AM PST 2026: reading ZFMachine header doc and zfTable/zf_halts_iff defs
- Mon Nov 30 01:01:44 AM PST 2026: design: StdTM in namespace WordProblem (structure per §4.1), step/Halts on TM0.Cfg, halts_iff_reaches, stdEntryOK/stdOK/ofδ/ofList. Bridge: Respects with tr c d := d = c ∧ c.q < Q (same Cfg type), index lemmas from our IndexProbe, tableOK_stdToTM0 + stdTable wrapper. Writing StdTM.lean
- Mon Nov 30 01:02:08 AM PST 2026: building WordProblem.StdTM
- Mon Nov 30 01:02:24 AM PST 2026: StdTM builds first try. Writing StdBridge.lean
- Mon Nov 30 01:03:04 AM PST 2026: building WordProblem.StdBridge
- Mon Nov 30 01:03:31 AM PST 2026: fix: simp normalizes getD to getElem?.getD; add he2 in getElem? form to simp sets
- Mon Nov 30 01:04:10 AM PST 2026: StdBridge builds. Writing corollaries file Exec/StdMachines.lean (antihydra/K211/K215 std <-> TM0 table, and <-> MutEquiv)
- Mon Nov 30 01:04:44 AM PST 2026: StdMachines builds (15s). Axioms check scratch-SC/Axioms.lean
- Mon Nov 30 01:05:11 AM PST 2026: axioms standard; Antihydra std steps from blank give states 0,1,2,2,3,0,1,4,4,... (matches hand trace). Adding axiom comments + K211-bridge design note
- DONE (2026-11-30).
  S-C1: lean/QuiverMutation/WordProblem/StdTM.lean (128 lines): StdTM (fields exactly as BLUEPRINT-S §4.1), StdTM.step, StdTM.Halts,
        step_eq_none_iff, step_eq_some, step_q_lt, halts_iff_reaches, stdEntryOK, stdOK, stdδ, mem_of_getD_eq_some, stdδ_bound, StdTM.ofList.
  S-C3: lean/QuiverMutation/WordProblem/StdBridge.lean (191 lines): getElem?_flatMap_range, stdToTM0_main, stdToTM0_mid (from our IndexProbe),
        respects_stdToTM0, stdToTM0_eval_dom, stdToTM0_halts_iff (statement as §4.3, arbitrary mkTable proofs, no symbol bound on l needed),
        tableOK_stdToTM0, stdTable, stdTable_halts_iff.
  Corollaries: lean/QuiverMutation/Exec/StdMachines.lean (79 lines): antihydraTM/k211TM/k215TM, *_std_iff, *TM_halts_iff_mutEquiv.
  Builds: targeted lake build of each module OK, no warnings in the three files; all axioms standard.
  Deviation: none from §4.1/§4.3 statements; StdTM lives in namespace WordProblem (WordProblem.StdTM, WordProblem.stdOK).
- Mon Nov 30 01:07:56 AM PST 2026: S-C2 start. Plan: namespace StdSim (selective open of WordProblem), copy Simulate.lean structure with MS = nS+nQ+3, stdRule pushes w (no back states); quads via 4-block range split reusing Exec.countP_range'_* helpers. Writing SimulateStd.lean
- Mon Nov 30 01:09:18 AM PST 2026: building WordProblem.SimulateStd
- Mon Nov 30 01:09:41 AM PST 2026: add omega to close first rowCountS case
- Mon Nov 30 01:10:13 AM PST 2026: S-C2 builds, no warnings. Reading BLUEPRINT-S §5.1-5.3 to cross-check C-only sizes
- Mon Nov 30 01:10:40 AM PST 2026: writing Exec/PerProgramC.lean (C-only per-program theorem, closed forms, Antihydra/K211/K215 sizes; names suffixed C to avoid clash with planned S-E1)
- Mon Nov 30 01:10:58 AM PST 2026: PerProgramC builds; sizes equal §5.3 C rows (Antihydra 4,313,107,100; K211 2,760,587,181,134,732; K215 2,973,293,432,455,340); direct quads eval 42. Axioms check
- Mon Nov 30 01:11:20 AM PST 2026: axioms standard. Adding axiom comments, final targeted builds
- DONE S-C2 (2026-11-30): lean/QuiverMutation/WordProblem/SimulateStd.lean (namespace StdSim): MS/stD/glD/erD/tapeValS/stdRule/δS/simStd,
  digit lemmas restated for MS, Rep, rep_core, rep_step (Lemma C.1: one modular step), cleanup_er/gl, rep_halt, respects, rep_init,
  simStd_halts_iff (Theorem C), DefdS/isSome_δS/range_MS_split/rowCountS/simStd_quads_length = (2nQ+2)(nS+1).
  Corollaries: lean/QuiverMutation/Exec/PerProgramC.lean: std_halts_iff_mutEquivC(′), srcQuiverC/tgtQuiverC, sizesOfC/sizesDefC/sizesC_spec,
  antihydraTM/k211TM/k215TM _halts_iff_mutEquivC and _sizesC.
  Sizes (equal BLUEPRINT-S §5.3 C rows): Antihydra q 42, k 46, r 170, mT 16,416, N 4,313,107,100;
  K211 q 1,278, k 1,282, r 5,114, mT 13,135,320, N 2,760,587,181,134,732; K215 q 1,302, k 1,306, r 5,210, mT 13,631,976, N 2,973,293,432,455,340.
- Mon Nov 30 01:22:19 AM PST 2026: NEW TASK: implement --twogen and --tm in Group2QuiverS.lean (+ lemmas in new Exec/ExportS2.lean). Reading ExportS.lean API and Group2QuiverS.lean
- Mon Nov 30 01:22:23 AM PST 2026: reading Group2QuiverS.lean (current, with stubs)
- Mon Nov 30 01:23:25 AM PST 2026: reading parseTM (ZFMachine) and parseStd (PerProgram) to infer Q/nS at runtime
- Mon Nov 30 01:24:31 AM PST 2026: design: ExportS2.lean = dumpB2/dumpX2 (+mem lemmas vs srcQ2/tgtQ2), dumpStdB/X (+mem vs srcQuiverStd/tgtQuiverStd), runtime builders mkStd?/parseBB?/stdOfBB?/parseTMFile?/stdOfTMLines? with stdOfBB?_antihydra, stdOfTMLines?_k211/_k215. Exe: --twogen, --tm, --tmfile, --input, --count; stats via closed forms for --tm (no rels built).
- Mon Nov 30 01:24:53 AM PST 2026: Decidable instance missing for Option (N x N x List StdEntry) eq; probe in scratch
- Mon Nov 30 01:25:09 AM PST 2026: try set_option synthInstance.maxSize for the decide
- Mon Nov 30 01:25:21 AM PST 2026: maxSize 1024 works; applying to parseBB?_antihydra
- Mon Nov 30 01:26:00 AM PST 2026: ExportS2 builds. Rewriting Group2QuiverS.lean (allowed edit): --twogen, --tm, --tmfile, --input, --count
- Mon Nov 30 01:27:12 AM PST 2026: fix namespace end placement and qualify twoGen names
- Mon Nov 30 01:27:59 AM PST 2026: exe builds. Checking warnings in Group2QuiverS/ExportS2; running demos
- Mon Nov 30 01:28:22 AM PST 2026: Antihydra --tm --stats instant (N = 68452). Timing --count on tiny machines (1-state '1RA---'? and BB(2) '1RB1LB_1LA---')
- Mon Nov 30 01:31:07 AM PST 2026: 1-state machines: N 20452, 1.38M entries, max 35.8k bits, dump ~7.4 GB, 25 s per quiver. Launching Antihydra --stats --count in background (log scratchpad/antihydra-count.log)
- Mon Nov 30 01:31:14 AM PST 2026: --twogen demos on examples (stats, and dumps to scratch-SC/out)
- Mon Nov 30 01:31:54 AM PST 2026: cross-check: --twogen output vs plain run on an explicitly rewritten 2-generator presentation (python implementation of w_i)
- Mon Nov 30 01:32:22 AM PST 2026: --tmfile demo on K211/K215 .tm files (stats only)
- Mon Nov 30 01:32:28 AM PST 2026: K211.tm recognized as k211TM. Trying K215 file; checking Antihydra count progress
- Mon Nov 30 01:32:37 AM PST 2026: axioms for ExportS2
- Mon Nov 30 01:33:04 AM PST 2026: --twogen/--tm results so far.
  New file lean/QuiverMutation/Exec/ExportS2.lean (140 lines): dumpB2/dumpX2 + mem_dumpB2/X2 (vs srcQ2/tgtQ2), stdWord, dumpStdB/X + mem_dumpStdB/X
  (vs srcQuiverStd/tgtQuiverStd), mkStd?/mkStd?_eq, parseBB?/stdOfBB?/parseBB?_antihydra/stdOfBB?_antihydra, parseTMFile?/stdOfTMLines?/
  stdOfTMLines?_k211/_k215. Axioms standard.
  Edited lean/QuiverMutation/Exec/Group2QuiverS.lean (283 lines; original backed up in session scratchpad): --twogen, --tm, --tmfile, --input, --count;
  --stats counts only for N <= 20000 unless --count; countDumpBytes estimates dump size (checked: s4 estimate 17,467,635 vs actual 17,467,531 bytes).
  --twogen demo (slim, u as in committed demo): free1 N 352 -> 452 (k=1 gets bigger), z2 652 -> 852, zsq 852 -> 852, s3 1652 -> 1652, s4 3552 -> 2852;
  entries grow (s4: 249 -> 3733 bits; B dump 2.2 MB -> 17.5 MB). Cross-check: --twogen output byte-identical to a plain run on the
  python-rewritten 2-generator presentation (z2, s4).
  --tm demo: Antihydra --stats: N = 68452 instantly (recognized as antihydraTM); 1-state machines ('1RA---', '---0RA' --input 1): N 20452,
  1,375,860 / 1,375,868 nonzeros, max 35.8k bits, dump ≈ 7.4 GB per quiver, 25 s per count. --tmfile: K211.tm, K215 .tm recognized (k211TM/k215TM),
  N 2,046,052 / 2,084,452 (sizes only; counting/dumping infeasible).
- Mon Nov 30 01:33:04 AM PST 2026: waiting for Antihydra count (started 01:31)
- Mon Nov 30 01:33:34 AM PST 2026: monitor armed (bhcxny4yq) for Antihydra count; meanwhile nothing else pending except final comments
- Mon Nov 30 01:33:40 AM PST 2026: Antihydra count running (RSS ~5.4 GB, 1 core); waiting
- Mon Nov 30 01:44:03 AM PST 2026: Antihydra count still running at 12 min, RSS 28 GB (KF/SF in Export.lean materialize (2m)^2 / m^2 lists of big nats: ~7.5e6 x ~15KB). Waiting more; will consider a streaming prep in ExportS2 if needed
- Mon Nov 30 01:54:00 AM PST 2026: still running at 22 min, RSS stable 28 GB
- Mon Nov 30 02:04:10 AM PST 2026: 33 min; extrapolation from the 1-state run (25 s/quiver): ~30+ min per quiver, ~65-70 min total. Waiting
- Mon Nov 30 02:14:18 AM PST 2026: 43 min, still running
- Mon Nov 30 02:18:17 AM PST 2026: Antihydra ABC count done: 15,119,220 / 15,119,228 nonzeros (i<j), max 102,820 bits, dump ≈ 233.9 GB per quiver, 865 s + 870 s, total 46.5 min, RSS 28 GB. Full dump infeasible (74 GB free disk). Writing comments, final build
- DONE --twogen/--tm (Mon Nov 30 02:18:45 AM PST 2026): ExportS2.lean 160 lines (new), Group2QuiverS.lean 283 lines (edited; only committed file touched),
  'lake build group2quiverS' OK, no warnings in either file, axioms standard. Demo outputs of --twogen in lean/scratch-SC/out/ (not in docs; up to 17.6 MB).
  Note for follow-up: KF/SF in Export.lean materialize (2m)^2 / m^2 lists of big naturals (28 GB RSS for Antihydra); a streaming max
  (foldl over nested ranges, proven equal) would cut memory; decimal printing of 10^5-bit entries dominates dump time.
