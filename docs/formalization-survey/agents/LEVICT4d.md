# LEVICT4d (costed descendEv, O(n⁴Z) on every input; started 2026-12-23)

## Goal (coordinator)
Formalize `LEVICT-PROOF.md` §8 (item 5, Corollary 8.2): a computable costed version of local eviction with an
explicit operation count in the `Costed` tick model of `lean/QuiverMutation/DecideCost.lean`.
- Implementation per §8.1 (data: resident flags, resident-neighbour lists, outsider buckets by degree, base vector
  `β` for lazy pairings, `U_call`, `h(Y)`; per-step costs: insertion/eviction O(n), firing O(1), pruning test O(n)
  incl. the radius-9 ball, selection, snapshots, close-pair moves and frame writes O(n²)), and step 5 through the
  oracle `sortBlockC` that LEVICT4c is building in parallel (`EvictSort5*.lean`). Until it exists, write your rule
  against an explicit interface (a structure with the oracle's value equation and cost bound as fields) and
  instantiate at the end; the final headlines must be unconditional.
- Variant `descendEvK`: the counter-limited rule of LEVICT3/LEVICT4b (`descendEvL` + event limit
  `N_ev = 2^25 n³ Z`, admission limit, incidence limit `N_inc = 4096 b² n³ Z` from LEVICT4b's EvictInc* files when
  ready) plus any further cheap local budgets needed for every-input costs. **Lesson from PCOST (PHASE):** on invalid
  inputs fuel-bounded loops can run their whole fuel and degree bounds fail, so every-input O(·) bounds need explicit
  budgets/cutoffs (e.g. per-call or per-phase firing budgets, a degree check where §8.1 uses Lemma 2.6); see
  `docs/formalization-survey/agents/PCOST.md` and `SimpleDesc/PhaseCostK*.lean` for the pattern (`descendPhK_eq`:
  budgets never fire when U has unit diagonal; `descendPhKL_valid`).
- Headlines: value equality of the costed run with `descendEvK` on every input; **every-input cost
  `≤ C·n⁴·Z`** (1 ≤ n, 1 ≤ Z, explicit C) at the standard fuels; and **`descendEvK … = descendEv …` on valid
  inputs** (via `descendEvL_valid`, LEVICT4b's incidence result, and "your extra budgets never fire").
Files: new `lean/QuiverMutation/SimpleDesc/EvictCost*.lean` only. Everything else is read-only (LEVICT4b: EvictInc*,
LEVICT4c: EvictSort5*).

## Current state
- 2026-12-23 **LEVICT4d DONE.** 17 files EvictCost*.lean (4070 lines), all build via
  `lake build QuiverMutation.SimpleDesc.EvictCostCheckAxioms`; every checked theorem depends only on
  [propext, Classical.choice, Quot.sound]; no sorry/admit/axiom/native_decide/implemented_by.
  Headlines (EvictCostMain / EvictCostRule / EvictCostOuter):
  * `descendEvK_valid`: hU, Valid U h₀ P, |h₀ j| < 2^Z, 1 ≤ Z, AdmGood F n ⇒
    descendEvK F U h₀ fuel (2^25n³Z) (2^28n³Z) = descendEv F U h₀ fuel.
  * `descendEvKC_val` (every input, AdmGood F n): (descendEvKC F U h₀ fuel Ne Na).val = descendEvK F U h₀ fuel Ne Na;
    `descendEvKC_val_std` at evFuel n Z, outerFuel n Z, 2^25n³Z, 2^28n³Z.
  * `descendEvKC_cost_le` (every input, 1 ≤ n, 1 ≤ Z): (descendEvKC (evFuel n Z) U h₀ (outerFuel n Z) (2^25n³Z)
    (2^28n³Z)).cost ≤ 2^49 · (Nat.log 2 n + 1) · n^4 · Z.
  * general: `descendEvKC_cost` ≤ 2n+2+4n³+2n² + fuel·Qit n F + Aa n·Na + Ae n·Ne (every input, AdmGood).
  descendEvK = unit-diagonal check + LEVICT3's descendEvL (no incidence limit; coordinator decision).
  Oracle: LEVICT4c's sortBlockC (val sortBlockC_val, cost sortBlockC_cost with IdOK discharged by idOK_of_block).
- Cost-model conventions (documented in file headers): arrays = functions updated at entries (Function.update),
  ticks count entries written; Finset membership O(1) (flag arrays, as PCOST); St.W/St.R/newR values with ticks on
  changed entries; pair choice ticked 9n²+1 as PCOST; initial sign normalization naive 4n³+2n² once; frame write via
  explicit row/column formula conjM/vecM (16n²+2n) proved equal to Mᵀ E M, h ᵥ* M.
- Log factor: only from descendEv's fixed least-first PD replay (tournament tree O(log m)/firing) and comparison-
  sorting affine folds; exact O(n⁴Z) for a rule = descendEv would need an O(1)-amortized least-first structure.

## Analysis (2026-12-23)
descendEv fixes the *(any)* places differently from §8.1; descendEvK = descendEv (valid) forces reproducing them.
- (A1) PD replay `pdSort` = least positive label first; stopping state depends on the order. Tournament tree:
  O(log m) per firing; replay at most once per call (a replay returning cont made no firing: `pdSort_cont`).
- (A2) witnessSet = one-pass shrink over all residents (increasing). Top-down rounds (≤ 10/event, each a growth
  vector over A ∪ {x} inserting rest from the top until indef): O(n + r) per round.
- (A3) fill = argmin of nbr count (least label on ties): scan d = 0,1,…: O(n(1+r)), r ≤ 4 + #events of the step
  (each event evicts a neighbour of x; Lemma 2.6 at the end).
- (A4) growLoop least-first replaced by a worklist (outcome order-independent: Below/indef, `growT_eq`).
- (A5) No per-call check needed: descendEvK rejects non-unit-diagonal U; on unit-diagonal runs FInv holds at every
  call (finv_init, stepEv_frame; a .next of stepEvL is a .next of stepEv), hence CtxOK (ctxOK_of_frame) and CI at
  every selection time (ci_init, sel_spec).
- (A6) the oracle takes maintained pairings pv on C.

## Design
- descendEvK F U h₀ fuel Ne Na := if unitDiag U then descendEvL … else .rejected. Standard: evFuel n Z,
  outerFuel n Z, Ne = 2^25n³Z, Na = 2^28n³Z.
- Call data `Dat` (EvictCostData): β = c.p (W − R) (R = maintained residence totals, zero off A), packed resident-
  neighbour arrays (len/arr/pos; swap-remove), `pval` = c.p W (cost 2 len + 3); ops Dat.evict (β column update,
  R_i = 0, swap-remove), Dat.ins, Dat.addW (W change on residents added to R; β unchanged). Arrays = functions updated
  at entries; ticks count entries written (St.W, St.R likewise: new St.R = newR … expression, ticked on changed
  entries). At selection times D.R = s.R.
- Selection step (to write): block start = evaluate all (O(n²)); service = first unserved snapshot label (positive
  by CI.snapI ⇒ one evaluation); fill scan by degree; exhaustion when fill finds nothing (O(n²), ends the call).
  Prune: growT over insert x A with adjP (O(Σ(24|adj|+24)) = O(n + r)); indef ⇒ witR (n+1) {x} (toL A) (= witnessSet)
  then evict K.erase x. Limits check after prune (evN = #events, admN = 1). Admission: Dat.ins, fire x, hcheck.
  Step 5: bfs (2n+1) [x] {x} [x] (= Phase.comp), pv on C, oracle; affine: p ≤ 0 on C → cont, else chk W'';
  PD: hcheck W'' cont → commit, else replayC over build (toL C) with ps = idxOf.
- Frame write O(n²) by explicit column-operation formula (PCOST ticked 4n³; too much).

## Log

- 2026-12-23 (coordinator) Restored from commit 4d3b83e0 after LEVICT.md was overwritten by a concurrent full-file write; the agent's own notes in this section (Analysis, state) were lost and must be re-added.
- EvictCostRule.lean (56 l): unitDiag, descendEvKRun/descendEvK, descendEvK_eq, **descendEvK_valid**.
- EvictCostGrow.lean (~560 l): worklist growth wloop/insG/insL/growT, AdjOK, GW, gi_unique, wloop_spec, insG_spec,
  insL_spec, **growT_eq** ((growT c adj P).val.toGO = test c F P), costs Ψg, wloop_cost, insG_cost, **insL_cost**.
- EvictCostWit.lean (~420 l): tdIns, witR, shrink_drop, shrink_split, tdIns_spec, witR_eq, **witR_witnessSet**,
  Dw, tdIns_cost, witR_sub, **witR_cost** (≤ (|res|+1−|B|)·3·Dw(B ∪ rest)).
- EvictCostTree.lean (~200 l): TT, mn_eq, setFl, build (depth ≤ clog 2 len), upd (cost ≤ depth+1), updAll.
- EvictCostReplay.lean (~215 l): pvFire, replayC, NbOK, RI, **replayC_val** (= c.pdSort C k W), **replayC_cost**
  (≤ k(5D+23)+1, |nb| ≤ 4), **pdSort_cont**.
- EvictCostData.lean (~320 l): Dat, PK, DI, rl lemmas, pval, **pval_eq**, Dat.evict/ins/addW + DI preservation,
  len_eq_card, **deg_le_four** (Lemma 2.6 via star witness), adjP, adjP_ok, adjP_length.
- EvictCostComp.lean (~150 l): bfs, BI', bfs_spec, **bfs_comp**, bfs_mono, **bfs_cost**.
- EvictCostPrune.lean (~250 l): evictL, DI.evictL, pruneC, **pruneC_spec** (= prune; GI on insert x A', maintained
  G b, DI for A', A' ⊆ A, |A \ A'| ≤ 9·#events, R zeroed off A'), pruneIt, Dw_adjP_le (≤ 200(n+1)),
  **pruneC_cost** (≤ pruneIt·7000(n+1)).
- EvictCostEnt.lean (~410 l): posC, servC, scanD, fillC, snapC, entC; posC_val, servC_val, nbr_eq, scanD_val,
  argmin_of_find, fillC_val, **entC_spec** (none ⇔ exhausted; some x ⇒ x = entOf c s; snap/srv = snapOf/srvOf);
  nbrD, Tsum, posC/servC/scanD/fillC costs, **entC_cost** (≤ [k%n=0]n(2n+5) + 5n+3 + (none: n(5n+8) | some x:
  n(5·nbr A x + 6)); needs snapI).
- EvictCostAdm.lean (~300 l): corrLoop_supp, pdSort_supp, bulkJ_supp, **sortJ_supp**, sortC (bfs, pv, affine test,
  oracle, chk, replay), **sortC_val** (= sortJ), admTail/admC, **admC_val** (= admitStep continuation; DI, R = newR,
  hY = ht for the next state).
- EvictCostAdmCost.lean (~250 l): IdAll (oracle IdOK for every block — hypothesis to discharge), tailCost, poCont,
  srNext, replayC_none, ri_mn, sortC_cost (≤ 30n+10+K+tailCost(cont)(F.pd(5clog n+23))), admTail_cost, **admC_cost**
  (≤ 40n+30+K+tailCost(srNext)(…)), K = sort5K(n(log n+1)+1).
- EvictCostSel.lean (~290 l): selC (budgeted selection step), pruneC_it_le, **selC_val** (none ⇔ budgets exceeded;
  some r ⇒ r = sel c F s ∧ counts = selCnt; next ⇒ DI/R/hY), selNext, Xend, **selC_cost** (≤ [k%n=0]n(2n+5) +
  7200(n+1)(e+1) + K + tailCost(selNext)(Xend n F)). Lean tip: omega atoms must be syntactically identical —
  derive bounds via le_trans/Nat.add_le_add_left so the RHS is in your own syntax; avoid `generalize … at *`.
- EvictCostCall.lean (~250 l): evLoopC, Dat.init, callC, di_init, sel_eq_admit, sel_next_k, evLoopC_val, **callC_val**,
  Pot (block potential), pot_step, callBound, callBound_step/last, selC_none_cnt, sel_next_adm, evLoopC_cost,
  **callC_cost** (≤ callBound n F K n e a + 3n + 2).
- EvictCostOuter.lean (~250 l): conjM/vecM (frame write O(n²)), UnitOff, conjM_eq, vecM_eq, unitOff_colOp/pdivMat,
  stepEvLC, loopEvLC, descendEvKRunC, descendEvKC, evLoopL_ok, stepEvL_next, stepEvLC_val, loopEvLC_val,
  **descendEvKRunC_val**, **descendEvKC_val** ((descendEvKC F U h₀ fuel Ne Na).val = descendEvK … on every input,
  AdmGood F n).
- EvictCostBound.lean (~135 l): idAll_of (via EvictSort5.idOK_of_block), Kor, Qit, Aa, Ae, stepEvLC_cost,
  loopEvLC_cost, **descendEvKRunC_cost**, **descendEvKC_cost**.
- EvictCostMain.lean (~85 l): admGood_evFuel, **descendEvKC_val_std**, **descendEvKC_cost_le** (2^49·b·n⁴·Z).
- EvictCostCheckAxioms.lean: 20 #print axioms, all clean.
- Honesty pass: insG tick 5|adj|+3, pop tick 3, eviction 6n+1, step-5 pv tick 2len+5 (constants cascaded:
  Dw 34, prune 8000(n+1), selC 8200(n+1)).
