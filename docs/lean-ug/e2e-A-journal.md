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
- Committed d2b13dc1 (A_Wild.lean, import, axiom lines, blueprint item 1, my journal lines). Done.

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
- Committed dad2d4f5 (A_Div.lean, import, 8 axiom lines, blueprint item 3(a), my journal lines). Done.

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

## A_Two agent (2026-11-30)
- Goal: certTwoC (Gram acyclic-up-to-sign + λ₊ sign test) in place of certStageC' → decidePolyN2,
  mutationAcyclic_in_P_N2 with smaller k2. Files: E2E/A_Two*.lean only.
- Reading A_Decide/A_DecideFinal/TwoTest. Next: blueprint, A_DecideYes, A_DecidePoly cost, Frames/Defs, A_Wild.

## A_Sharp agent (2026-11-30)
- Goal: audit the cost chain of decidePolyN (oracle CoN Z^33, cJump Z^63, cRun Z^88, entry cap Z^7) and prove
  sharper per-macro-step / per-run bounds in E2E/A_Sharp*.lean; blueprint subsection "(A3) cost audit".
- Reading: A_DecidePoly, A_DecideCost, A_StepCost, A_Wild, RawO/Exact*, Affine cost. Locating blueprint.
- Audit findings: (1) `CFPS_le'` is applied with the crude `Co ≤ Z^48` (from `CoN ≤ 289e9 Z^33`); CFPS is
  affine in Co with coefficient ≈ d·(d+1)·nbPS ≈ 20649 Z^9, so cJumpS ≈ 6e15 Z^42 (not Z^63), descent run
  ≈ (NN ≤ 4e9 Z^11)·cJump ≈ 2.4e25 Z^53 (not Z^88). (2) Co = signCost: k ≈ qn·log X bisection steps,
  Taylor shift cost (k+1)(d+2)²(q(d+1)b)² ≈ 4n^6 k³, k ≈ 4n²σ_V ⇒ Co ≈ 256 n^12 σ_V³, σ_V = size VN ≈ 9 size EW
  ≈ Z^7 ⇒ Z^33 honest. (3) queries/step ≈ d²·nb (affine jump, T-test per bisection step) + n²·divFuel (within).
  (4) entry cap size ≈ n·size(BnC) ≈ 103 n(n+1)^5(s+1): Cramer, honest without new math.
- Plan Phase 1: E2E/A_Sharp.lean: CFPS_affine (CFPS = CFPS₀ + Co·coef by ring), CFPS_sharp, PH.cJumpSharp
  (≤ 6e15 Z^42), cost_jumpC_sharp, PH.cRunD (≤ 241e23 Z^53), generic runOneG/runSeedG/decidePWG (certificate
  as parameter) with cost bounds, `decidePWN' = decidePWG certN` (rfl). Phase 2 (if room): constants (AM-GM).
- A_Sharp.lean drafted (CFPS_affine, CFPS_sharp, cJumpS_eq, PH.cJumpCo/cJumpSharp, cost_jumpC_sharp, cRunD,
  PH.cRunD, runOneG/certN/runOneN_eq, cost_runOneG_le/_sharp, cost_runOneN_sharp, runSeedG/decidePWG,
  decidePWN'_eq, cSeedG, PH.cSeedG, cost_decidePWG_le/_sharp/_pow). Compiling.
- Design (after reading TwoTest, certStageC, CertFactsAlg, wild_frame, ExactOracle, tri_order):
  * certTwoC U Oλ Γ: tri_order on ΓUΓᵀ (sound: perm π, unitri, obtuse; D = I suffices since at the halted
    chamber basis the obtuse order exists), Q := quiverOfGram G', closure Q 0 = univ (connected),
    psdTest (cartan Q) univ = false (⇒ wild), λ₊ signs via Oλ = rawO fch S Bs r r 1 0 0 (= psiF with ε=0,j=0,
    i.e. row r = ch.1 of adj(ρI−Φ)): all nonzero and StOk(U, ±sgn).
  * Soundness needs IsFrame: columns P⁻¹e_k real roots of cartan Q ⇐ e_k ∈ RR(U+Uᵀ, Γ) (roots generated by
    reflections in Γ). Not checkable cheaply for arbitrary Γ, so: new runner runWildC2 checks Inv (norms 2,
    heights in [hmin, hmin 2^X]: 2n queries) and GDivOK (3n² queries) before each jumpC, plus ψ(w) > 0 once.
    In soundness the certificate gives Q,L,sd ⇒ the beacon oracle is exact (seed_oracle_inputs with this L) ⇒
    val_jumpC + jumpN_spec ⇒ every runner step is a GPath ⇒ RR grows (fire / macro moves preserve RR, any k).
  * Completeness: copy of wildRunFacts_of_frame with a generic halted-state predicate (need L Γ = w₀ e_π to get
    connectivity/non-PSD of Q); PassPlus + hp0 at rp = ch.1; Caps.adj_rows/ell_ne ⇒ all λ entries nonzero.
- Files: A_TwoRR (RR invariant), A_TwoCert, A_TwoRun, A_TwoDecide, A_TwoCost, A_TwoFinal.
- Phase 1 DONE: A_Sharp.lean compiles (lake build QuiverMutation.E2E.A_Sharp OK), 18 declarations standard
  axioms. Results: CFPS ≤ 20649 Z⁹ Co + Z³³, cJumpS ≤ 20758 Z⁹ Co + 6 Z⁴² ≤ 6·10¹⁵ Z⁴² (was 9 Z⁶³),
  cost_jumpC_sharp, cRunD ≤ 241·10²³ Z⁵³ (was Z⁸⁸), decidePWG (cert parameter) ≤ 217·10²⁴ Z⁵⁶ + 9 Z³ Cc
  ≤ Z⁹⁰ + 9Z³Cc. Import + 18 #print axioms lines appended; full library build + check_axioms 5 next (bg).
- Phase 2 plan (constants → pure-power exponent): AM-GM by exact factorizations
  k^k(a+b)^{k+1} − (k+1)^{k+1}a^k b = (a−kb)²·G (G positive coefficients, k = 5, 6, 10): size BnC ≤ 7 Z⁶,
  size EW ≤ 6 Z⁷, XW ≤ 7 Z⁶, σ_V ≤ ~60 Z⁷ (was 1030), CoN ≤ ~6·10⁷ Z³³, nbPS ≤ ~1250 Z⁷, NN ≤ 1.4·10⁸ Z¹¹.
  Target: run ≈ 10¹⁹ Z⁵³ (≤ Z⁷⁸), wild ≤ Z⁸². File E2E/A_SharpC.lean.
- Library build: fails only in another agent's untracked Collatz/AffineAction.lean (globbed submodule, not mine);
  root olean fine: check_axioms 5 OK (314/314); strict closure of A_Sharp: 302 modules, clean. Committed Phase 1
  (A_Sharp.lean + import + 18 axiom lines). Messaged main with the per-run bound + decidePWG interface.
- Phase 2 constants computed: kE ≤ 6Z⁷, BS ≤ 7Z⁶, XW ≤ 8Z⁶, sE ≤ 19Z⁷, σ_V ≤ 61Z⁷, CoN ≤ 64011000 Z³³,
  coefCF ≤ 1303 Z⁹, coefJ ≤ 7 Z⁹, cJumpS ≤ 8386·10⁷ Z⁴², NN+2 ≤ 140197561 Z¹¹ (AM-GM k=10),
  cRunD ≤ 11757·10¹⁵ Z⁵³ ≤ Z⁷⁸, wild ≤ 10582·10¹⁶ Z⁵⁶ ≤ Z⁸². Writing E2E/A_SharpC.lean.
- Coordinator: A_Sharp landed (decidePWG certF, cost_jumpC_sharp ≤ 6e15 Z^42, cRunD ≤ 241e23 Z^53). My runner
  must differ from runWildC (per-step Inv/GDivOK checks are what make RR provable for ARBITRARY inputs: a
  final-state-only certificate cannot see the history, and the generic certF gets neither the start nor ch),
  so decidePWG is not usable verbatim; I reuse cost_jumpC_sharp / PH.CoN_le in my own run cost. Expected
  c·Z^57 overall (pure power ≈ Z^91, the 2e26 constant costs ~34 powers of Z ≥ 6). Will state both forms.
- A_TwoRR.lean compiles (RR, fire_RR, move_RR, gstep_RR, gpath_RR, RR_transport). Writing A_TwoCert.lean.
- A_SharpC.lean drafted (amgm5/6/10, PH.bsC/nbsC/xwC/ewC/e1C/sE1C/sVNC/CoNC, sumC, coefCF_le21, CFPS_sharpC, coefJ_leC, cJumpCoC/cJumpC, cost_jumpC_sharpC, NN_le_C, cRunDC, cost_runOneG_sharpC/powC, cSeedGC, cost_decidePWG_sharpC/powC). Compiling.
- A_SharpC.lean compiles (exit 0, no warnings). Building olean + axioms.
- A_TwoCert.lean (certTwoC, lamO, lamO_exact, oracle_data, certTwoC_facts, certTwo_sound, certTwo_complete)
  and A_TwoRun.lean (posOkC/pairOkC/validC, validC_iff, runWildC2, TraceV, runWildC2_sound, traceV_RR,
  runWildC2_complete, cost_runWildC2_le, cost_validC_le) compile. Committing; next A_TwoDecide.lean.
- Phase 2 DONE: A_SharpC builds, 16 decls standard axioms, strict closure 303 clean; committed. Lib build + check_axioms 5 in bg. Next: blueprint (A3) subsection, message main.
- Full library build OK (8991 jobs), check_axioms 5 OK (330/330 = 296 + 18 + 16). Blueprint subsection
  "(A3) cost audit" written (table, declarations with lines, remaining slack: cached root approximation ⇒
  run Z⁴⁶, lin/quad split, nbBnd, entry cap). Committing blueprint (journal left uncommitted: it holds other
  agents' uncommitted lines). Messaging main with the AM-GM bounds. DONE.
- DONE: A_TwoDecide (pipeline, soundness for all inputs, completeness via wildRunFacts_chamber), A_TwoCost
  (cost = cRunD + cXTwo per run, reusing A_Sharp's cSeedG and A_SharpC's PH.cSeedGC/NN_le_C/CoNC/cJumpC),
  A_TwoFinal: **mutationAcyclic_in_P_N2, k2 = 83** (sharp: 10585·10¹⁶ Z⁵⁷; 57 = 42 + 11 + 3 + 1, 26 for the
  constant). Axioms standard on a scratch check, strict closure 315 clean. Imports + 27 #print axioms lines added;
  blueprint subsection (A2) written. Full library build + check_axioms 5 running in background.
- Library build OK (an earlier failure was another agent's untracked Tang/CompileN.lean, transiently imported);
  check_axioms 5 OK (357/357). Commits dc5eecce, 1cf…(decide), 6354ebfa (cost/final), ceb7d385 (imports, axioms,
  blueprint). Journal left uncommitted (shared with the A_Sharp agent's section). Stopping.

## A_Rows agent (2026-12-01)

- Start: reading blueprint (sections 2, A, A2, A3, Interface) and journal head for build/axiom commands.
- Reading A_TwoFinal/A_TwoDecide/A_TwoCost and line counts of relevant files.
- Reading wild_frame / exists_nonzero_rows in DecideWildCert and choices in DecideWild.
- Reading Exact.psiF, rawO, signOf, lamO, lamO_exact to see how to test lambda- rows.
- Reading A_TwoCost.lean (cost chain to reuse).
- Reading cSeedG (A_Sharp) and PH.cSeedGC, cost_decidePWG_sharpC (A_SharpC).
- Searching existing uses of signOf / adjugate_scalar_sub_eq / psiF_split for a lambda- oracle.
- Found Sel.sgnAt/adjEntry/goodRow (SelectSigns). Reading SelectCost costed versions (signOfC, goodRowC?).
- Plan: files A_RowsFrame (wild_frame_rows copy), A_RowsDecide (rowsC via Sel.sgnC/adjEntry + reversed adjEntryM, choicesR, decidePWN3, sound/complete), A_RowsCost, A_RowsFinal. Checking journal for build/axiom/closure commands.
- Creating E2E/A_RowsFrame.lean: wild_frame_rows = copy of A_Wild.wild_frame (lines 286-613) with rows as parameters.
- Editing statement of wild_frame_rows (rows as params, drop rp-nonzero conjunct).
- Compiling A_RowsFrame.lean (lake env lean, background).
- lake not on PATH; using ~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin. Recompiling A_RowsFrame (bg).
- A_RowsFrame compiles (exit 0, no output). Building its olean (lake build module, bg) while writing A_RowsDecide.
- Checking signatures: cost_tupG_le, cost_anyL_le, PH, rowS_Phi_le, abs_adjC_le, sign lemmas.
- A_RowsFrame olean built. Writing A_RowsDecide.lean (adjEntryM, pickRow/pairRows, rowsC, choicesR, runRows, runSeedN3, decidePWN3 ... decideCompN3_iff).
- Compiling A_RowsDecide.lean (bg).
- A_RowsDecide compiles (one unused simp arg, removed). Building its olean (bg); writing A_RowsCost.lean.
- Writing A_RowsCost.lean (cRows, cost_rowsC_le, cSeedR, cost_runSeedN3_le, cost_decidePWN3_le, cRows_le, PH.cSeedRC, cost_decidePWN3_sharp 9406e16 Z^54, Conn/Comp costs).
- A_RowsDecide olean built. Compiling A_RowsCost.lean.
- A_RowsCost compiles cleanly. Building its olean (bg) and writing A_RowsFinal.lean (K = 9407e16, exponent 55; k = 81).
- A_RowsCost olean built. Wrote A_RowsFinal.lean; compiling.
- A_RowsFinal compiles. Appending imports to QuiverMutation.lean and #print axioms lines to Tests/Axioms5.lean; checking git state of these files first.
- Imports (4) and 24 #print axioms lines appended. Building A_RowsFinal module, then scratch axiom check (lean/Tests/AxiomsRowsScratch.lean, moved to old/ afterwards).
- Scratch axiom check OK (24/24 standard); main theorems [propext, Classical.choice, Quot.sound]. Moving scratch file to old/, running strict closure.
- Strict closure 318 modules, forbidden []; no sorry/native_decide/axiom in A_Rows*. Running full library build + check_axioms 5 (bg).
- Lib build running. Drafting blueprint section (A4) row-free grid (insert before "## 3. Status").
- Lib build: root QuiverMutation built OK; lib target fails only in another agent untracked Collatz/Tern/Britton.lean (not imported). check_axioms 5 OK (381/381). Removing unused rowsTick def from A_RowsDecide, rebuilding.
- Blueprint (A4) line numbers updated after removal. Rebuilding root module + check_axioms 5 again.
- Blueprint (A4) build line added. Checking git diffs of shared files before committing.
- Journal reorganized: A_Rows lines moved out of the A_Cache section (they had been appended after its heading).
- Staging only my lines: A_Cache agent has appended to QuiverMutation.lean / Axioms5.lean too; building staged blobs from HEAD + my lines.
- Staged: 4 new Lean files, blueprint (A4), my 4 import lines, my 24 axiom lines, my journal section only. Committing.
- DONE: committed fa511fdb (4 new files, blueprint (A4), my import/axiom lines and this section only; A_Cache lines left
  unstaged). mutationAcyclic_in_P_N3_sharp: 9407e16 Z^55; mutationAcyclic_in_P_N3: Z^81. Stopping.


## A_Cache agent (2026-12-01)

- Start: reading blueprint (A),(A3), RAWO notes, ExactOracle, SelectCost, A_Sharp/A_SharpC to design cached-root oracle.
- Read blueprint (A3) + journal. Now reading ExactOracle.lean in full.
- Read ExactOracle (signOf = bisect k(G) steps then signAt; plan: split signOf into bracket + evaluation-at-a). Next: AccelImpl RawO, SelectCost signOfC, rawO def.
- Read ExactCost (signCostB, signCost_le, Gv/Gquad length/lnorm), A_DecideCost (CoV, cost_rawO_lin_V). Next: how completeness builds the Oracle from rawO (exists_oracle, oracle_data).
- Design: signAt (decision at a point), precK/precKB, signCacheC (hit test len<=l0 & lnorm<=lam0 -> eval at cached a0, charge evalCostB; else signOf/signCost), rawOC (sg twist), rootCacheC setup (charge = bisection term of signCostB). Reading A_SharpC PH.CoNC for constants style.
- Read A_SharpC PH.CoNC (T2 = eval term <= 331822656 Z^26 already inside), A_DecidePoly PH/t2 calculus, runOneN2. Note: t depends only on the seed (fch), so phase 2 can cache once per seed. Checking PH.cJumpCoC statement.
- Finding: PH.cJumpCoC has a Co-free term 6 Z^42 (constJ: 2 psdCost = 2(n+1)^12 231^10 bounded by Z^42); phase 2 must re-bound constJ (~1.1e6 Z^35) to reach macro-step Z^35.
- Writing lean/QuiverMutation/E2E/A_Cache.lean (precK/precKB, signAt, signAt_spec, signCache, rootCache, cacheRaw, rawOC, val equalities, oracleOfVal, seed-level oracle_data_cache).
- A_Cache.lean drafted (~430 lines). Compiling with lake env lean (log in scratchpad/cache/).
- Fixes: h2k rewrite, mkCacheOracle noncomputable. Recompiling.
- A_Cache.lean compiles (exit 0, no warnings). Writing A_CacheCost.lean (lamV, CoS/CoE split of CoV, rootV/rootN, rawON, hit/miss/max/V cost lemmas, PH.CoENC <= 331822656 Z^26 by copying PH.CoNC bit calculus).
- A_CacheCost.lean drafted. Building A_Cache olean (lake build module) then compiling A_CacheCost.
- A_CacheCost.lean compiles (exit 0, no warnings). Next: build module olean, scratch axiom check of new decls, then append import + #print axioms lines.
- Both modules build (lake build). Writing scratch axiom file with the new declarations.
- Scratch axiom check: 48/48 standard. Running strict closure check.
- Strict closure: 313 modules, clean; no sorry/native_decide/axiom. Appending imports to QuiverMutation.lean and 48 #print axioms lines to Tests/Axioms5.lean.
- Full library build (lake build QuiverMutation) running, log scratchpad/cache/full.log.
- Full library build OK (9042 jobs). Running check_axioms 5.
- check_axioms 5 OK (429/429). Writing blueprint section (A5).
- Blueprint section (A5) written. Next: commit my files only.
- Journal: moved two A_Rows lines (appended after my heading) back into the A_Rows section. Committing my files: A_Cache.lean, A_CacheCost.lean, 2 import lines, 48 axiom lines, blueprint (A5), this section (staged blob = HEAD + my section; A_Rows' 3 uncommitted journal lines left unstaged).
- DONE: committed f2c3e1cd (A_Cache.lean 581 lines, A_CacheCost.lean 379 lines, imports, 48 axiom lines, blueprint (A5), this section). Stopping phase 1; phase 2 waits for the coordinator.

### A_Cache phase 2 (2026-12-01)

- Start phase 2: decidePolyN4 = decidePolyN3 with cached oracle; target cost K*Z^48. Reading A_Rows* (Decide, Cost, Final), A_TwoDecide/Run/Cost/Cert for structure.
- Plan: soundness/completeness via cert_seed (seed data from an accepting certTwoC) + rawOC_seed_val + certTwoC_congr; completeness gets seed data from the exact run acceptance (runOneN2_complete). Reading A_TwoCost and A_RowsCost.
- Read A_TwoCost (cost_runOneN2_le = cRunD + cXTwo, PH.cValidTwo, PH.certTwoB, PH.cXTwoB) and A_RowsCost (cSeedR, PH.cSeedRC, cost_decidePWN3_sharp, comps). Reading A_RowsFinal + cRunD def.
- Read A_RowsFinal, cRunD/cRunDC. Cost plan: cRunC/cXC/cSeedC with Co = CoEN; constJ re-bound (psd 2*231^10 Z^12 <= 1095648 Z^35); expected K ~ 4.9e20, k = 75. Reading A_TwoRun statements.
- Constants: cJumpS(CoEN) <= 434688775010 Z^35 (constJ <= 1095649 Z^35), run <= 60943e15 Z^46, seed <= 487545e15 Z^47, K = 487546e15, k = 75. Writing A_CacheRun.lean (runOneN4, runSeedN4, decidePWN4, cert_seed, certTwoC_congr, soundness, completeness).
- A_CacheRun.lean drafted (~330 lines). Compiling.
- A_CacheRun.lean compiles (exit 0). Writing A_CacheRunCost.lean (PH.constJ35, PH.cJumpCache, PH.sLamC, cRunC/cXC/cSeedC, cost_runOneN4_le, cost_runSeedN4_le, cost_decidePWN4_le, Z-bounds, conn/comp cost).
- A_CacheRunCost.lean drafted. Building A_CacheRun olean, then compiling A_CacheRunCost.
- A_CacheRunCost.lean compiles first try (exit 0). Writing A_CacheFinal.lean (decidePolyN4, iff, sharp K = 487547e15 at Z^48, single power Z^75).
- Scratch axiom check: 35/35 standard. Strict closure, then imports + axiom lines, full build, check_axioms 5.
- Imports (3) and 35 axiom lines appended. Full library build running.
- Full library build OK (9049 jobs). Running check_axioms 5.
- check_axioms 5 OK (464/464). Writing blueprint (A5) phase 2 section.
- Blueprint (A5) phase 2 written. Committing: A_CacheRun/A_CacheRunCost/A_CacheFinal, 3 import lines, 35 axiom lines, blueprint section, this journal section.
- DONE phase 2: committed 4f031ad6. mutationAcyclic_in_P_N4_sharp (K = 487547e15, Z^48), mutationAcyclic_in_P_N4 (Z^75). Stopping.


## A_Comp agent (2026-12-01)

- Start: reading A_CacheFinal/A_CacheRunCost (decidePolyN4, decideCompN4, cost lemmas) and blueprint (A5).
- Read A_CacheFinal and cost_decideCompN4_le. Reading cSeedC, cost_runSeedN4_le, decideConnN4/decideCompN4 defs.
- Plan: A_Comp.lean = generic compRec D (same recursion), compRec_iff, cost_compRec_le (3nF + nG + n(n+1)^4); A_CompN4.lean = decideCompN4 = compRec, per-component bound F = 243772e15 Z^46 (4*runCC), G = 64011002 Z^33, K = 731316e15 at Z^47, k = 74 (case n<=2 separately).
- Writing E2E/A_Comp.lean (generic compRec, compRec_iff, cost_compRec_le).
- A_Comp: omega atom mismatch (set-bound c unfolded). Fix: generalize the two costs, clear_value c c'.
- A_Comp: restructure step without set (generalize costs, then lengths).
- A_Comp compiles. Checking pw6, PH fields; then writing A_CompN4.lean.
- Writing E2E/A_CompN4.lean (decideCompN4_eq_compRec, PH.cSeedC_split, cost_decideConnN4_comp, cost_decideCompN4_sharp47, final theorems K=731316e15 Z^47, k=74).
- Building A_Comp olean then compiling A_CompN4.
- A_CompN4 compiles cleanly. Building module; checking git state of aggregator/Axioms5 before appending.
- Scratch axiom check of 11 new decls (lean/Tests/AxiomsCompScratch.lean, then retired to old/), strict closure.
- Axioms OK (11/11), strict closure 324 clean. Appended 2 imports + 11 axiom lines; root build + check_axioms 5 (bg).
- Drafting blueprint (A7) section while the build runs.
- Blueprint (A7) inserted before "## 3. Status".
- Root QuiverMutation built; lib glob fails only in untracked SmallCancel/Band/Faces.lean (another agent, not imported). check_axioms 5 OK (475/475). Staging only my lines and committing.
- DONE (pending commit): A_Comp + A_CompN4; mutationAcyclic_in_P_N4_sharp47 731316e15 Z^47, mutationAcyclic_in_P_N4_pow74 Z^74.
- Committed 933e81eb (A_Comp.lean, A_CompN4.lean, 2 imports, 11 axiom lines, blueprint (A7), this section). Stopping.

### A_Closed phase 3 (2026-12-01)

- Start phase 3: decidePolyN5 = decidePolyN4 with closed-form divKC and affine-jump amplitude search; target K*Z^44. Reading AccelImpl (divKC, floorSearchC), Affine/Play (flagC), Affine/CostF, CorrectF, CFPS/coefCF.
- Analysis: amplitude search is bisectC over a RATIONAL shear parameter t with raF (per-coordinate rounding + tailSort); the state is not affine in t, so the prescribed closed form has no direct implementation. CFPS0 true size ~6e6 Z^20 (A_Sharp bound Z^33 is crude). Plan (F): keep both searches, make every cached query cheap: per run precompute rounded basis values c_b ~ eval(a1, Gv e_b) at precision P ~ 250 Z^9 bits; lin query y = sum v_b c_b, quad via products; decision signY with error <= L/8 + bisection L/8 (a1 one bit finer). Per query ~1e7 Z^19 => macro-step dominated by constJ (psd 2*231^10*Z^12 <= 1.42e9 Z^31) => Z^31/step, Z^44 total, k ~ 68. Reading ListPoly.
- Writing lean/QuiverMutation/E2E/A_ClosedOracle.lean (rnd, signY, signY_spec, linearity of eval in v, quad eval, eval bound, apxRaw/rawOA, exactness, rootA, seed-level).
- A_ClosedOracle.lean drafted (~560 lines). Compiling.
- A_ClosedOracle.lean compiles (exit 0). Writing A_ClosedCost.lean (X0N, apxP, bA, CoAN charge, rootAN setup, cBasN, rawOAN, cost lemmas, PH bounds CoAN <= 9e6 Z^19).
- A_ClosedCost.lean drafted. Building A_ClosedOracle olean then compiling.
- A_ClosedCost.lean compiles (CoAN <= 9e6 Z^19, apxP <= 250 Z^9, setupA <= 512088000 Z^33, cBasN <= Z^39). Next: A_ClosedRun.lean (runOneN5 with rawOAN + lamOC, soundness, completeness).
- A_ClosedRun.lean drafted. Building A_ClosedCost olean, compiling A_ClosedRun.
- A_ClosedRun.lean compiles. Writing A_ClosedRunCost.lean: CFPS0_le30, PH.constJ31 (1419959762 Z^31), PH.cJumpA (1474543097 Z^31), cRunA/cXA/cSeedA, run <= 20673e13 Z^42, seed <= 165385e13 Z^43, wild <= 165386e13 Z^43; final K = 165387e13, k = 68.
- A_ClosedRunCost.lean drafted. Building A_ClosedRun olean and compiling.
- A_ClosedRunCost.lean compiles. Writing A_ClosedFinal.lean (decidePolyN5, K = 165387e13 at Z^44, k = 68).
- A_ClosedFinal.lean generated. Building A_ClosedRunCost olean and compiling final.
- Added PH.cSeedA_split and cost_decidePWN5_split (per-component form for the A_Rows components lemma). Recompiling.
- Split lemmas compile. Building final module, scratch axiom check, strict closure.
- Scratch axioms 56/56 standard; strict closure 326 clean. Appending 5 imports + 56 axiom lines; full build.
- Full build: root module QuiverMutation built (9067/9069); lib glob fails only in untracked Tang/InstanceSC2E.lean of another agent (not imported). Running check_axioms 5.
- check_axioms 5 OK (531/531). Writing blueprint (A6).
- Journal: moved my phase-3 heading below the A_Comp section (A_Comp lines had been appended after it). Committing: 5 A_Closed files, 5 imports, 56 axiom lines, blueprint (A6), this section.
- DONE phase 3: committed f02c9026. mutationAcyclic_in_P_N5_sharp (K = 165387e13, Z^44), mutationAcyclic_in_P_N5 (Z^68); per-component cost_decidePWN5_split. Stopping.
- New task (N5 at Z^40): reading A_Closed* files (A_ClosedFinal, A_ClosedRunCost, A_ClosedCost) and blueprint (A6).
- Reading A_ClosedRunCost.lean (CFPS0_le30, constJ31, cJumpA, cRunA, cXA, runAC, cSeedA_split).
- Read A_ClosedRunCost fully. Plan: CFPS0_le20 (copy, stop at 5344001 Z^20), constJ28 (PSD 2*231^10*Z^12/6^16), cJumpA28, cRunA39, cXA39, run39, cSeedA_split39, cost_decidePWN5_split39, conn/comp via compRec. Checking cJumpS_eq, CFPS_affine, certTwoC', cBasC, CoANC statements.
- Constants: constJ28 <= 3068e8 Z^28 (PSD 2*231^10 <= 306711308257*6^16), cJumpA28 <= 3186e8 Z^28, cRunA39 <= 44667e15 Z^39, cXA39 <= 226e8 Z^39, run39 <= 44668e15 Z^39, F = 178672e15 Z^39, G = 579e6 Z^33, K = 536016e15 (Z^40), k = 67.
- Checking cBasN definition and PH.cBasC proof (per-run basis values).
- cBasN true size 844358418 Z^27 (stated as Z^39). Writing E2E/A_CompN5.lean.
- A_CompN5.lean assembled (507 lines). Building A_ClosedFinal + A_Comp oleans, compiling A_CompN5.
- A_CompN5 compiles cleanly. Module build, scratch axioms, strict closure.
- Axioms OK (15/15), strict closure 328 clean. Appended import + 15 axiom lines; root build + check_axioms 5 (bg).
- Writing blueprint (A8) section while build runs.
- Blueprint (A8) inserted and numbers corrected.
- Full library build OK (lib exit 0); check_axioms 5 OK (546/546). Committing.
- Committed d7f858d0. Stopping.


## A_X agent (2026-12-02)

- Start: reading A_XDefs.lean, prover write-up (xbound-response-3), PROVER-INSIGHTS RX3, and the caps proof (CapsClosed, exists_good_grid, caps_height).
- Read write-up + RX3. Locating caps_height, gstar, exists_good_grid, psiF_phiU, caps_closed, rows_facts statements.
- Read caps_height and gstar statements. Reading CAP-LEAN-BLUEPRINT headings and key Lean API (SpectralData, ellP/ellM, pF/qF, tu, axis_chamber).
- Mapping: step5 via posSys_phiU' classification (tclass / -tclass / regular). Looking at tclass, SecFrame, qF_tclass, ArrowIneq.
- Plan components C1-C9 (adj transport, psiB=kappa*phi_u, max rows, grid, numerator, ab via Leibniz, D via matrix-tree elimination, normalization, denominator via posSys classification + iterates + pi_i). Reading PsiLink (adj_coxeter, eigen uniqueness).
- Found eq_smul_of_eigvec (AdjEigen), adj_coxeter, adj_coxeter_inv. Writing E2E/A_XBase.lean (XN, DX, hminX, psiX) and a scratch check of the wild_frame_X / caps_X statements (sorry, scratchpad only).
- Both statements elaborate (scratch, sorry). Writing blueprint (A9) interface section; committing it with A_XBase.lean.
- Committed 4b4a081d: (A9) interface section + A_XBase.lean. Journal lines moved into this section (were interleaved with A_N6). Next: proofs, file A_XAlg.lean (adjugate transport C1-C3).
- Key simplification: no normalization needed (choose r = i1, the projective index, in D*ym_r*yp_r bound; ratio cancels). Looking up API: U*c = -U^T, IsUnitri, companion entries, EigEq, stepS/closure, pF/qF_tclass, seed weight bound, PosRoot, wPos_or_neg, pq_ne_zero.
- pq(tclass m i) = ym_i*yp_i exactly. M0 offdiag = -rho^-1 ppR(B_ab) - ppR(B_ba) (companion_real). Per-arrow: y-_l <= R y-_k for adjacent (EigEq). Searching U*c = -U^T lemma, closure/connected, IsUnitri, IsW inverse.
- Found mul_reflProd_simple (V*c = -V^T, general unitri), companion_mul_coxeter, IsW.exists_inv. Reading SecFrame.sliceChamber + rest of gstar proof + caps_closed seed-weight bound (hwt).
- Design A_XAlg: M0X = rho^-1 U0 + U0^T, adj(M0X) = D ym ypT (adj_coxeter_inv + companion_mul_coxeter), MUX = LT M0X L, adj(MUX) = D w xT, adj(rho-c) = rho^(n-1) D x (wT U), adj(rho^-1 - c) = D w (xT U), psiB split, sigma/eps choice, kappa = rho^(n-1)|D| s |x_rp|, u = |w_rm|/(|x_rp| s^2). Checking toReal lemma names.
- A_XAlg part 1 compiles (adjM0, adjMU, adj_rho_input, adj_rhoinv_input, ellP_L, ellM_L). Writing part 2: psiB_split, psiX = kappa*phi_u o L, maximal rows, numerator, Leibniz |D|ab <= n!(2b)^n.
- A_XAlg compiles fully (psiB_split, adj_rows_X, psiX_phiU, max_rows_X, ell_L_le, abs_adj_MUX_le). Writing A_XTree.lean: det_schur (row ops + Laplace), det_ge_of_forest (induction, eliminate argmax rank), ym_adj_le (per-arrow), dist from r via stepS iterates, adjM0_diag_ge.
- A_XTree part 1 compiles (det_schur, det_ge_of_forest). Writing part 2: M0X entries, M0X*ym = 0, ym_adj_le, distance ranking, adjM0_diag_ge.
- A_XTree compiles (adjM0_diag_ge: adj(M0)_rr >= (rho^-1/(1+rho))^(n-1)). Planning A_XHeight (H1 J-bounds via PSetT cases, H2 iterates, H3 coordinate lower bound, H4 g(Phi) Cayley-Hamilton argument, H5 full support via slice quiver sd, H6 coefficient sum <= (1+T)^(n-1), H7 TF.heights at pi_i). Looking up rho uniqueness, eq_smul_of_eigvec, charpoly lemmas.
- Writing A_XHeight.lean part 1: jbound (H1), iter_bound (H2), coord_lower (H3, via integer inverse N of w), sum_le_of_rec + coef_bound (H6), heights at pi_i (H7).
- A_XHeight part 1 compiles (sum_le_of_rec, jbound, iter_bound, coord_lower). Next A_XHeight2: fin recursion, coef_sum_le (H6), pi_height (H7), full_support (H5, slice quiver sd, rho uniqueness), iter_coord (H4, g = charpoly /m (X - rho), Cayley-Hamilton), heights_X assembly.
- A_XHeight2 compiles (fin_sum_le_of_rec, coef_sum_le, pi_height). Next A_XHeight3: full_support, iter_coord, heights_X.
- A_XHeight3 compiles first try: full_support, iter_coord, heights_X done. Next A_XFrame: xi_le (numeric Xi <= 2^XN), caps_X, wild_frame_X. Exponent budget: 6n^2 sb + 8n sn + 4sn + 2n sb + sb + n + 5 <= XN.
- xi_le compiles (needed explicit steps; nlinarith timeouts in big context). Writing caps_X and wild_frame_X.
- caps_X compiles. Writing wild_frame_X (copy of wild_frame_rows tail: Setting, DInv via TF.descent_start_inv, chamber_order).
- wild_frame_X compiles. All A_X files done. Building modules, strict closure, scratch axioms.
- Strict closure 302 clean; no sorry. Line counts: Alg 395, Base 45, Tree 361, Height 209, Height2 157, Height3 222, Frame 411 (1800 total). Scratch axioms (26 decls).
- Axioms 26/26 standard. A_N6 committed decidePolyN6 conditional on WildFrameXStmt (A_N6Run.lean:155, same statement). Writing A_XN6.lean: wildFrameXStmt_holds and unconditional mutationAcyclic_in_P_N6X(_sharp).
- A_XN6 compiles. Building it, closure, axioms of discharge lemmas; then imports + Axioms5 + root build + check_axioms 5.
- A_XN6 closure 343 clean; axioms standard. Appended 8 imports + 29 axiom lines; root build + check_axioms 5 (bg).
- Updating blueprint (A9) section: status proved, declarations, XN, line counts.
- Library build OK (lib exit 0); check_axioms 5 OK (636/636). Committing.
- Committed 9b46b266. Stopping.

## A_N6 agent (2026-12-02)

- Start: decidePolyN6 = N5 + balanced grid (psiB) + maximizing rows + budget XN; target K*Z^28. Reading blueprint (A8),(A9), A_XDefs, A_CompN5, A_RowsFrame, and where DW/EW/XW/NN enter.
- A9 interface not posted yet (A_X just started). Plan: (1) A_N6Poly balanced query polys GvB/GquadB (+eval, linearity, length/lnorm); (2) A_N6Oracle cheap balanced oracle with exactness + seed Oracle; (3) A_N6Rows maximizing rows (argmax scan with exact signs at rho, proportional rows via Caps.adj_rows); (4) A_N6Frame generic-denominator copies of RunsValid/RunsDiv/wildRunFacts_chamber; (5) after A9: run/soundness/completeness, cost chain, final. Writing A_N6Poly.lean.
- A_N6Poly.lean drafted. Compiling.
- A_N6Poly.lean compiles (GvB/GquadB, eval_GvB, eval_GquadB, linearity, sizes, ellB). Writing A_N6Oracle.lean (apxRawB with spec = sign of psiB, rawOAB, oracle_data_apxB, hit/cost lemmas).
- A_N6Oracle.lean assembled (generated from A_ClosedOracle + E2E level). Compiling.
- A_N6Oracle.lean compiles (apxRawB_lin/quad_spec, rawOAB, oracle_data_apxB, hit_GvB/GquadB, cost_rawOAB_lin/quad). Checking for (A9).
- Writing A_N6Rows.lean: cmpRow (2 exact sign queries of P_r -+ P_b at rho), argmaxC scan, rowsMaxC, spec at a seed (maximality at column 0, then all columns via Caps.adj_rows + ell_ne), cost (<= 2n(2n + 2 sigP)).
- A_N6Rows.lean drafted. Building A_N6Oracle olean and compiling.
- A_N6Rows.lean compiles (cmpRow, argmaxC(_spec), rowsMaxC, rowsMaxC_spec, rows_max (all columns + nonzero rows), cost_rowsMaxC_le <= cRowsMax). Checking (A9); next A_N6Frame (generic-denominator frame theory).
- (A9) posted: XN, DX, hminX, psiX, wild_frame_X (Setting at hminX, chamber-order facts). Note: lamOC/rootN use OLD params (CoEN Z^26 per query, CoSN Z^33 per seed) -> too big for Z^28; N6 must use a lambda+ oracle from rawOAB at (r,r,1,0,0) and only the new point. Reading A_Wild 81-115, A_Div 33-152 for the generic copies.
- A_N6Frame.lean generated (RunsValidX, RunsDivX, wildRunFactsX_chamber, NNX/le_NNX). Building A_N6Rows + A_XBase and compiling.
- A_N6Frame.lean compiles. Next: A_N6Param.lean (VX, X0X, apxPX(+spec), bAX, CoAX, setupAX, rootAX, bitsBX, cBasX, rawOAX, lamOX (+ lamOX_exact at a seed), fuelX irreducible). Then A_N6Run (procedure, soundness, completeness conditional on WildFrameXStmt).
- A_N6Param.lean drafted. Compiling (needs A_N6Frame olean; setupCost1 from A_ClosedCost via imports?).
- A_N6Param.lean compiles (VX, lamX, X0X, apxPX(+spec), bAX, CoAX, setupAX, rootAX, bitsBX, cBasX, rawOAX, lamOX, fuelX, cParX, lamOX_exact). Writing A_N6Run.lean (beaconX, EveryRunOKX, WildFrameXStmt, procedure, soundness, completeness conditional on WildFrameXStmt).
- A_N6Run.lean drafted. Building A_N6Param olean and compiling.
- A_N6Run.lean compiles (procedure, soundness, completeness given WildFrameXStmt, decideCompN6_iff). Cost plan: CoAX ~4.9e7 Z^13, coefCF+coefJ ~3491 Z^6, constJ psd 2*231^10 Z^12 ~3.09e18 Z^19 dominates, NNX+2 <= 5.1e8 Z^8, run ~1.6e27 Z^27, K ~2e28 at Z^28. Reading A_CompN5 for the components wiring.
- Writing A_N6Cost.lean: structured costs (cost_runOneN6_le, cSeedX, cost_runSeedN6_le, cost_decidePWN6_le).
- A_N6Cost.lean compiles. Computing constants for the bit calculus (A_N6Bits) and the chain (A_N6Final).
- Constants: constJ <= 3090943324372303400 Z^19, cJump <= 30909435e11 Z^19, run R <= 15764e23 Z^27, F = 4R, G <= 13e9 Z^24, K = 189168e23 at Z^28, k = 65. Writing A_N6Bits.lean.
- A_N6Bits.lean drafted. Building A_N6Cost olean and compiling.
- A_N6Bits.lean compiles. Writing A_N6Final.lean (constJ/cJump/run/seed bounds, components via cost_compRec_le, final theorems; correctness conditional on WildFrameXStmt until A_X lands).
- A_N6Final.lean drafted. Building A_N6Bits olean and compiling.
- A_N6Final.lean compiles: cost_decidePolyN6_sharp (189168e23 Z^28, unconditional), cost_decidePolyN6_le (Z^65), mutationAcyclic_in_P_N6_sharp_of_X / _of_X (correctness given WildFrameXStmt). Checking A_X status.
- A_X status: no A_XFrame.lean yet (A_XAlg/Base/Defs/Height/Tree only); wild_frame_X not proved. Proceeding with integration (imports, axioms, build, blueprint, commit) of the conditional result, then report.
- Adding N6 imports to QuiverMutation.lean and #print axioms lines to Tests/Axioms5.lean; then full build.
- Full build OK (9694 jobs). Running check_axioms 5 and strict closure.
- check_axioms 5: 607 lines, 0 problems. Strict closure of A_N6Final: 336 modules, forbidden []. Re-checking WildFrameXStmt against the current (A9) statement.
- WildFrameXStmt matches the (A9) wild_frame_X statement binder-for-binder. Writing (A10) blueprint section.
- Inserting (A10) section before "## 3. Status" in the blueprint.
- (A10) section inserted (blueprint lines 781-847). Reorganizing journal: separating A_X lines from the A_N6 section before staging.
- Journal already has A_X lines in its own section. Staging HEAD journal + this section only; committing 9 A_N6 files + imports + axioms + (A10).
- Committed cc8f1e15 (13 files, journal staged with this section only). Stopping: wild_frame_X not yet proved by A_X; unconditional theorem to be assembled when messaged (new file A_N6X.lean: WildFrameXStmt from wild_frame_X, then mutationAcyclic_in_P_N6_sharp).
