# E2E (A) journal: computable LinN pieces for decidePolyN

Owner: helper "A" (files lean/QuiverMutation/E2E/A_*.lean, namespace QuiverMutation.E2E.A).

## 2026-11-30 session 1
- Read E2E-LINN, LINN, LIN28 blueprints. Next: read LinN/StrategyN, Batched, FinalN, EveryRun; then Costed infra
  (AccelReduce*, ExactSign/Root/Search, AccelCaps, CapsClosed, DecideWildRoot, AccelPoly, UGTest).
- Read StrategyN/Batched/Lin28 defs, AFFINE-LEAN-NOTES, Affine/SpecF. Key issue for task 1: affCont chains can be
  exponentially long (affine level > 0, ~2^b firings), so a closed-form jump is needed; the relational block also
  stops at a BIN DROP of y (FoldStep clears control), which affMacroF does not know. Plan: phantom node zeta in S
  with <y,zeta> = 1 (dual basis vector), <c,zeta> = 0, height theta = 2^b hmin, so TPos_zeta <=> h(y) <= theta.
- Coordinator: B's interface E2E/Strategy.lean compiles (GCfg, GStep, GCounted, gtrace, StepSpec, HaltSpec).
  Target: `next : GCfg n -> Option (GCfg n)` + Costed wrappers with StepSpec/HaltSpec. Reading it now.
- Design decided (task 1): phantom node in dimension n+2. vx u a b = (u, a, b); extA A = A ⊕ [[2,0],[0,0]];
  y' = (Γy, 1, 1), ζ = (0, 1, 0) (position n, in S'), dummy position n+1 = 0; extφ = (φ, θ/2, −θ/2), so
  h(y') = h(y), <y', ζ> = 2, h(ζ) = θ/2: TPos at ζ <=> h(y) <= θ. Oracle: one query on 2D•u + (a−b)•w
  (θ = ev φ w / D). Then affMacroF_spec in dim n+2 gives a legal play with h(y) > θ before each firing (TReach)
  and EndT (blocked ∨ h ≤ θ ∨ P exhausted). Files: A_Ext.lean (this), A_Fold.lean (GFoldStep chain), A_Bits.lean,
  A_Prims.lean. Since a single-step `next` cannot jump, I will provide a `jump` with JumpSpec (chain of GSteps).
- A_Ext.lean compiles (affJump, affJump_spec, cost_affJump_le, reach_back, extOracle). Next: A_Fold.lean: GPath (paths
  with >= k counted steps), AgreeOff transfer lemmas (glow/gAS/ghαS/GClean/GFoldRoot frozen while only y moves),
  gpS_fire, affCont_step (one GFoldStep affCont), affCont_chain (TReach -> GPath), cont_spec (macro + boundary
  fix firing + maximality: no affCont step from the end config).
- A_Fold.lean compiles (affCont_step, affCont_chain, cont_spec, NoCont); committed d676c2da.
- B final: EveryRunOK (every GRun from start: gcount <= N, halted => certStage). It does NOT export validity of
  run states (heights >= hminU etc.), which the macro preconditions need. Plan: jumpN (noncomputable spec of the
  macro-step function) with JumpSpec under Inv (Diag2, hmin <= heights <= hmin 2^X), HaltSpec unconditional,
  trace theorem (jumps <= gcount + 1 via GPath unfolding). Validity along YES runs = wiring item (copy of
  Wild.wild_core every-run part exporting DInv of trC L (g t)). File A_Jump.lean.
- A_Jump.lean compiles, committed 3fe8d3f5: jumpN (macro-step), jumpN_halt (unconditional HaltSpec), jumpN_spec
  (GPath, >=1 counted step from NoCont configs, NoCont at the end; under Inv + JHyp), jtrace_run, jtrace_halts
  (halts within N+2 jumps given every-run gcount <= N). Axioms standard.
- Next: A_Bits.lean (coordinate caps via cofactors), then blueprint status, then costed primitives.
- A_Bits.lean compiles (coord_bound, cone_coord_bound, tuple_coord_bound). Imports appended to QuiverMutation.lean,
  12 #print axioms lines to Tests/Axioms5.lean; full lake build OK; check_axioms 5 OK (222/222); strict closure
  clean (A_Jump 205 modules, A_Bits 185). Blueprint (A) status section written.
- Next (if context allows): costed primitives (A_Prims.lean): generic macroNewC/thickC val lemmas, bin computation.
- A_Prims.lean compiles: bins (binC/binsC val+cost), bin-parametrized predicates, foldRootC, blockedC,
  generic macroNewC/thickC val lemmas, psdTest_gAS. Library build OK, axioms part 5 OK (230), strict closure clean.
- Stopping here (context). Status written to E2E-LINN-BLUEPRINT.md (A) section.

## A_Wild agent (2026-11-30)
- Task: item 1 of remaining (A): validity along input-frame runs. New file E2E/A_Wild.lean exporting, for every
  GRun from ginit (startU ψ) on YES inputs at the good (σ, ch): Inv (norm 2, hminU ≤ heights ≤ hminU·2^X) and
  cone data for cone_coord_bound; then every_run_of_yes'. Read blueprint + journal. Next: read Wild.lean,
  Decide.lean, A_Jump (Inv/JHyp), A_Bits (cone_coord_bound).
- Read Wild.lean, Decide.lean, A_Jump (Inv/JHyp/jtrace_halts), A_Bits (cone/tuple_coord_bound). Design:
  `wU ψ` (sign vector, also the signs s), `DW n β = n·BnC`, `XW n β = size(DW)+1`; structure `RunsValid U β ψ`
  (JHyp at D = DW, w = wU; Inv at XW for end states of runs from ginit (startU ψ); cone data P = L⁻¹w0, M, with
  run states in the cone and heights ≤ hminU·DW). Proof split: `wild_frame` (copy of wild_core up to Setting,
  start DInv, hcert), `frame_runs` (validity + heights nonincreasing), `runsValid_of_frame`,
  `wildRunFacts_of_frame` (copy of wild_core's tail), `wild_core_valid`, `wild_every_run_valid`,
  `every_run_of_yes'`. Writing A_Wild.lean now.
- A_Wild.lean drafted (~700 lines: ~300 copied from wild_core for `wild_frame`). First compile in background
  (`lake env lean`), log in scratchpad.
- A_Wild.lean compiles cleanly (`lake env lean`, ~30 s, no warnings). Next: append import + #print axioms lines,
  lake build the module, check_axioms part 5, strict closure check, commit.
- lake build QuiverMutation.E2E.A_Wild OK; axiom check on the 12 new declarations OK (standard only); strict
  closure clean (293 modules). Import appended to QuiverMutation.lean, 12 #print axioms lines to Tests/Axioms5.lean.
  Now: library build + check_axioms 5 in background.
- Library build OK (lake build QuiverMutation); check_axioms 5 OK (242/242). Blueprint (A) item 1 marked DONE.
  Committing A_Wild.lean + my lines in QuiverMutation.lean, Tests/Axioms5.lean, blueprint, journal.
