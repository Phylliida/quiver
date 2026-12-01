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

## A_Step agent (2026-11-30)
- Task: item 2 of remaining (A): computable jumpC with (jumpC …).val = jumpN … and a polynomial cost bound per call.
  Files: E2E/A_Step*.lean only. Read blueprint + journal. Next: read A_Jump.lean (jumpN def), A_Prims.lean,
  A_Fold (fixCfg), A_Ext (affJump), Strategy.lean (GStep defs).
- Read A_Jump (jumpN), A_Prims, A_Fold (fixCfg/contCfg/endCfg/cont_spec), A_Ext (affJump), Strategy, Batched
  (BStep/Good), PSDComp (compOf/PDon/pd_of_proper), UGTest (psdTest), AccelImpl/AccelCost (macroNewC/thickC/
  divKC, cost lemmas with E = entry cap = divK range), Affine/CostF (WB invariant).
- Design: A_Step.lean = combinatorial tests: compOfC (closure iterated n times, = compOf), pdTest (play from the
  indicator of C for 4n² firings; = PDon on connected PSD C: PD => play_length_sq on subM; not PD => null vector
  z > 0 on C (pd_of_proper) gives an invariant Σ z_i p_i > 0), goodNB (= GoodN under GCM), findC val.
  A_StepJ.lean = jumpC (bins, fold root, blocked scan/move, view control, batch/fold/affStart/round, contC =
  affJump + fixC, within search) with val_jumpC under JHyp, Inv and GDivOK (divK range, like ACCEL-R's DivOK:
  needed because divKC is a bounded search; holds along runs by the entry caps). A_StepCost.lean = cost bound.
- A_Step.lean compiles (compOfC_eq, pdTest_iff, goodNB_iff, firstOf_eq, firstPair_eq, val_findC). A_StepJ.lean
  definitions compile (jumpC, restC, contC, fixC, fireOutC, withinC, blockedMoveC, ctlOf, rndCtl, batCtl).
  Next: val lemmas piece by piece (moves, scans, fireOutC, noBlkC, fixC, contC, restC, jumpC).
- A_StepJ: val_blockedMoveC, val_withinC, val_fireOutC, val_noBlkC, TReach.ht, cont_reach, val_fixC, val_contC
  compile. Next: gbcfg_eq, restN (copy of jumpN's no-blocked branch) + jumpN_eq (rfl), start_block (BlockData
  after an affine start, copy of afterStart_case), val_restC, val_jumpC.
- A_StepJ.lean: val_restC and **val_jumpC** compile ((jumpC A O D w X E c).val = jumpN A φ hmin O D w X c under
  JHyp, Inv c, GDivOK A φ E c.st). Committing A_Step + A_StepJ. Next: A_StepCost.lean (cost per call).
- Cost plan (A_StepCost.lean): entry bounds E1 = E + n²aE³ (fired vectors), Ee = max E1 1·(2^(X+1)+1) (affine jump
  output, from the WB invariant of affMacroF), E2 = Ee + n²aEe³; one query bound VJ n a E X D W ≤ V; per-call cost
  cJump n a E X Co = bins + fold root + blocked branch + rest branch (cCtl + fire + CFP(n+2) affine jump + fixC)
  + within branch, on every input with state entries ≤ E.
- A_StepCost.lean compiles: cost_jumpC_le (every input with state entries ≤ E: cost ≤ cJump n a E X Co, query
  bound VJ n a E X D W ≤ V). fixC refactored with fixTail (val proofs unchanged in substance).
  Next: imports, Axioms5 lines, full build (background), check_axioms 5, strict closure, commit, blueprint status.
- DONE: full lake build OK; check_axioms 5 OK (258/258); strict closure clean (211 modules) for A_Step, A_StepJ,
  A_StepCost. Imports appended to QuiverMutation.lean, 16 #print axioms lines to Tests/Axioms5.lean. Blueprint (A)
  item 2 marked DONE with the GDivOK caveat and the item-3 handoff (discharge GDivOK along runs; instantiate
  cost_jumpC_le with E = n!·DW^n, D = DW, W = 1, X = XW).

## A_Div agent (2026-11-30)
- Task: GDivOK along runs (E = n!·DW^n). New file E2E/A_Div.lean: RunsValid.gdivok, every_run_of_yes''.
  Read blueprint §(A) + status, then A_StepJ (GDivOK), A_Wild (RunsValid/frame_runs/entry_cap), Accel.divOK_of_entries,
  Accel.euclid_root, Transport.divK_tr.
- Read A_Wild, A_StepJ (GDivOK), AccelEntry (euclid_root, divOK_of_entries), A_Bits (cone_coord_bound). GDivOK is
  NOT derivable from RunsValid alone (the remainder x − k(y−x) is not a run state; its cone membership needs the
  frame). Design: `frame_entry` (explicit cone P = L⁻¹w₀: every x with L x ∈ PosSys, ψ(x) ≤ hminU·DW has entries
  ≤ n!·DW^n), `gdiv_of_caps` (|k| ≤ 2E from entry caps of x and r), `gdivok_of_frame`; structure
  `RunsDiv U β ψ extends RunsValid` with field `gdivok`; copies `wild_core_div`, `wild_every_run_div`,
  `every_run_of_yes''` (EveryRunOK ∧ RunsDiv). Writing E2E/A_Div.lean.
- A_Div.lean drafted (~230 lines). First compile (lake env lean) in background.
- A_Div.lean compiles cleanly first try (no warnings). Messaging main with the statements; next: import, axioms lines, lake build module, check_axioms, strict closure.
- Appended import + 8 #print axioms lines (Axioms5). Strict closure checked. Building module in background.
- lake build QuiverMutation.E2E.A_Div OK (no warnings in A_Div). Running check_axioms on scratch file with the 8 new lines.
- Axioms of the 8 new decls standard (scratch check). Full library build (lake build QuiverMutation) in background, then check_axioms 5.
- lake build QuiverMutation: root module + A_Div built; lib target fails only in the other agent's in-progress A_Decide.lean (glob). Running check_axioms 5.
- check_axioms 5 OK (266/266). Blueprint (A): item 3(a) GDivOK line added (DONE). Committing A_Div.lean,
  my import/axiom lines, blueprint line and my journal lines only.

## A_Decide agent (2026-11-30)
- Task: item 3/4 of remaining (A): runner runWildC (jumpC iterated ≤ NN+2 times from ginit (startU ψ), entry
  check ≤ E each step, certStageC at the end), decidePolyN (as decidePoly), correctness iff, cost ≤ (n+s+3)^k.
  Files E2E/A_Decide*.lean. Read blueprint + journal. Next: read DecideFinal, DecideP*, DecideWildRoot, A_StepJ
  (jumpC, val_jumpC, GDivOK), A_StepCost (cost_jumpC_le, cJump, VJ), A_Jump (jtrace_halts), A_Wild, Decide.lean.
- Read DecideFinal/DecideP/DecideTop/DecideComp/DecideConn/DecideWildRoot/DecideWildPoly, E2E/Decide, A_Jump,
  A_Wild, A_StepJ, A_StepCost. A_Div landed (RunsDiv, every_run_of_yes'', wild_core_div). Problem: completeness
  needs an exact `Accel.Oracle (beaconN U ch)` whose raw part is `rawO …` at the SAME (σ, ch); every_run_of_yes''
  is existential, so I copy `wild_every_run_div` and add the oracle construction of `decidePW_complete`
  (`seed_oracle_inputs`, `Exact.mkOracle`, `exists_oracle`). Design: own decideCompN/decideConnN (DecideTop's are
  hard-wired to decidePW'), decidePWN' = candidatesC × runSeedN (berk/adj as runSeed') × choices × runOneN
  (normPosC start, w = diag of start, runWildC with fuel NN+2, certStageC'). Oracle cost on general V: CoV
  (copy of cost_rawO_lin with lam = 3 gW n n V betaB²).
- A_Decide.lean compiles (no errors): runWildC (+ sound/cost/complete), wild_every_run_oracle,
  every_run_of_yes_oracle, EW, cParamN, runOneN, runSeedN, decidePWN', decideConnN, decideCompN,
  decidePWN'_sound/complete, decideConnN_iff, decideCompN_iff. GDivOK discharged by A_Div's RunsDiv (no hypothesis
  left). Next: cost file A_DecideCost.lean (CoV oracle cost for general V, cost chain, polynomial bound).
- Found: cost_jumpC_le's cJump contains CFP (n+2) (max a 2) … which is LINEAR in a = 2β (exponential in the
  input size). Fix in my file: cost_affJump_leS via Affine.cost_affMacroF_le + CF_le_CFPS (size a), and copies
  cost_contC_leS / cost_restC_leS / cost_jumpC_leS with cJumpS (CFPS (n+2) (size (max a 2)) …).
- decideConnN now answers true for n ≤ 2 (mutationAcyclic_of_le_two), so the wild branch only runs for n ≥ 3
  (Z = n+s+3 ≥ 6 makes the constants cheaper). A_Decide.lean compiles.
- Next: A_DecideCost.lean part 1 (cost chain), then the polynomial bound with coefficient tracking.
- lake build showed errors hidden by a silent `timeout` (careful: always check exit codes). Split: A_Decide.lean
  (runner, algorithm, soundness, n ≤ 2 lemma) and A_DecideYes.lean (oracle, completeness, iff). Fixing: kernel deep
  recursion in decidePWN'_sound, n = 2 lemma (simp_all looped on IsSkew), `set` duplicates in completeness.
  Background check script: scratchpad/adec/chk.sh (logs in scratchpad/adec/).
- Cost plan (A_DecidePoly.lean): Z = n+s+3 ≥ 6 (n ≥ 3); bit sizes via `x < 2^k` calculus; size VN ≤ ~1015 Z^7;
  CoN ≤ 2.77e11 Z^33; cJumpS ≤ 20700 (C+3) Z^42; total wild ≈ 1.84e26 Z^89 ≤ Z^123; cert stage via RP_capW_le
  ≤ Z^117; expected final k ≈ 125.
- Root cause of the 190 s kernel "deep recursion": the kernel reduced the structural recursion of runWildC on the
  fuel `NN n s + 2` and unfolded `4·10⁹ * …` by Nat.add recursion. Fix: `irreducible_def fuelN n s := NN n s + 2`
  (tested: 6 s); runWildC_complete now takes any fuel `f ≥ N + 2`.
- A_Decide (6 s), A_DecideYes (5 s), A_DecideCost build. A_DecidePoly part 1 compiles: PH (n ≥ 3, β ≥ 1,
  n + size β + 2 ≤ Z), t2-calculus, PH.sVN (size VN ≤ 1030 Z^7), PH.CoN_le (CoN ≤ 289·10^9 Z^33). Next: CFPS in
  dim n+2, cJumpS, cRunN, cSeedN, cost_decidePWN'_poly ≤ Z^123, final assembly (A_DecideFinal.lean).
- CFPS_le' (dim d, d+1 ≤ Z, Co ≤ Z^48): CFPS ≤ 7 Z^63 compiles. Correction to estimate: cJumpS ≈ Z^63 (Co's Z^33
  is inside); the certificate stage (RP_capW_le: Z^105) now dominates: cCert' ≤ 61 Z^110, grid ×8Z³ → decidePWN'
  ≤ 498 Z^113 ≤ Z^117, final k = 118. (A sharper size bound for capW would lower this to ~100.)
- DONE (pending library build): A_DecidePoly (PH.cJump ≤ 9 Z^63, PH.cCert ≤ 37 Z^110, PH.cRun, PH.cSeed,
  cost_decidePWN'_poly ≤ (n+s+3)^117 for n ≥ 3), A_DecideFinal: decidePolyN, decidePolyN_iff,
  cost_decidePolyN_le, **mutationAcyclic_in_P_N with k = 118**. Axiom check of 30 new declarations OK (standard
  only); strict closure 303 modules, clean. Imports + 30 #print axioms lines appended; library build + check_axioms 5
  running in background.
- Library build OK (lake build QuiverMutation); check_axioms 5 OK (296/296). Committed c926dadd, 9cb8758b. Stopping.
