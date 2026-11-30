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
