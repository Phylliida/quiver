# K211 port assessment journal

- 2026-11-29: start. Extracting formal/lean/K211-Lean-review.zip (data only) and inventorying.
- Package: 364 .lean files, 46,965 lines, no lakefile (replay.py drives lean). Checking external imports.
- Imports: only Init and Std (no Mathlib). Safety grep for IO/#eval/run_cmd/run_elab/initialize/extern/implemented_by/IO.Process/System.FilePath/unsafe/macro/elab.
- Safety: no IO/#eval/run_cmd/run_elab/initialize/extern/implemented_by/unsafe/import Lean; 2 tactic macros (mem_tac, params_tac) inspected; no axioms. Safe to compile. Locating definitions.
- Reviewed Form/Prov/BProv/ZFax_s/Choice_form (standard ND calculus with LEM, De Bruijn; Ext/Pair/Union/Pow/Inf/Reg + Sep/Repl schemas sealed; Zermelo choice). Now K211Physical / K211Frame.
- K211Physical: Configuration (state,left,right : Nat stacks, head : Int); step via packed table; halt = state ≥ 211 fixed point. Checking main file, receipts (timings).
- Setting up separate scratch lake package lean/scratch-K211/pkg (copy of sources, toolchain v4.30.0-rc2; our lakefile untouched).
- Test-compiling FirstOrder/Fol.lean alone under 4.30.0-rc2.
- Fol.lean compiles under 4.30.0-rc2. Launching full lake build of the scratch package in background (log: lean/scratch-K211/pkg/build.log).
- Relaunched build without -k.
- lakefile roots = all 364 modules; build relaunched.
- Build progressing (119/366 after 90 s). Reading licenses/notices meanwhile.
- Licenses: Glazer MIT, ProveIt & Wade MIT-0; no explicit license for Patel's own K211 files (risk). Build at 119/366, checking running jobs.
- Heavy modules compiling: C212CFG, K211Blank (kernel runs 613,447 steps).
- While building: gathering facts (soundness/completeness theorems, sealF) for the review.
- K211Blank built (kernel run of 613,447 steps OK under 4.30). C212CFG still compiling. Drafting K211-PORT.md.
- Draft K211-PORT.md written with placeholders for build/Mathlib results. Checking build.
- C212CFG done; guard shards compiling in parallel. Listing their namespaces for Mathlib clash test.
- Probe: tape-encoding lemmas (bridge step 5) in lean/scratch-K211/BridgeProbe.lean against Mathlib (independent of K211 build).
- BridgeProbe.lean compiles (mk_bits, step_right, step_left, tapeOf_blank: ~45 lines). Build at 261/366.
- Probe 2: stdToTM0 index lemmas (bridge step 1) in scratch-K211/IndexProbe.lean.
- IndexProbe.lean compiles (flatMap block indexing, stdToTM0_main, stdToTM0_mid). Build 349/366, no errors yet.
- Wrote scratch-K211/MathlibTest.lean (Mathlib + ZFMachine + K211 in one file; table agreement decide).
- Waiting for build end with a background until-loop.
- ControlCases done; AXCompose running 11 min, 77 GB RSS (watching).
- AXCompose: memory grows ~2.5 GB/min (83 GB at 14 min) under 4.30. Meanwhile testing Mathlib coexistence with already-built modules (K211Physical, Choice, Completeness, Blank211).
- Mathlib + ZFMachine + K211 core modules load together; k211_tables_agree (our k211Std = their table) by decide +kernel, no axioms.
- AXCompose at 26 min / 110 GB. Diagnosing with a heartbeat-limited copy (scratch-K211/AXComposeDiag.lean).
- AXCompose killed at 45 min / 173 GB. Diag: through_gate -> (kernel) deterministic timeout at maxHeartbeats 400000. Kernel blow-up under 4.30 in this 47-line file.
- Build summary: 358/364 modules OK under 4.30 (51 min wall incl. 45 min AXCompose); AXCompose + 5 dependents (AXCommand, Source211, K211Program, EndpointAudit, K211) not built. Probing which step of through_gate blows up (low heartbeats).
- eqStack rfl alone: cheap (0.5 s). Trying variant of through_gate with dsimp only instead of simp only (AXProbe2.lean, maxHeartbeats 200000).
- dsimp variant also kernel-timeouts (3 min at 200k). Installing official Lean v4.32.1 toolchain via elan (user env only) to test whether AXCompose is a 4.30-specific kernel regression.
- No elan binary here (cannot install 4.32.1 without downloading a toolchain manually) -> left as first step of K1. Finalizing K211-PORT.md.

## Result (2026-11-30)
- docs/executable/K211-PORT.md written (inventory, review, build probe, bridge plan, milestones, recommendation).
- 358/364 modules build on 4.30.0-rc2 unchanged; AXCompose.through_gate kernel blow-up blocks 6 modules.
- Probes compile: IndexProbe.lean, BridgeProbe.lean, MathlibTest1.lean (k211_tables_agree, no axioms).
