# LEVICT journal

## Goal
Phase 1 (paper only, no Lean): complete proof of LOCAL-EVICTION.md (local-eviction schedule for PHASE):
(a) soundness/correctness on valid inputs, (b) O(n^3 Z) admission/event count with constants,
(c) A/D coordinate sorts = positive sorting, (d) O(n^4 Z) op count (large-sort incidence, cutoffs).
Outputs: docs/adjacent-descent/simple-poly/LEVICT-PROOF.md, levict_check.py. Then one status message to main, stop.

## Current state
- 2026-12-13: PHASE 1 DONE. docs/adjacent-descent/simple-poly/LEVICT-PROOF.md (776 lines, §§0-11: rule, Theorem
  LEVICT items 1-5, proofs, gaps, checks, Lean plan) and levict_check.py (1142 lines; passes seeds 74841, 20261213).
  Status message sent to main; waiting for coordinator's Phase-2 decision. Proposed upstream note: LPB-PROOF Lemma 4.3
  tracking range should end before the operation ending call f(R) (tallness fails after a stopping op there).

## Plan
1. Read LINEAR-PHASE-BOUND.md, LPB-PROOF.md, PHASE-PROOF.md (selectively), phase_check.py API.
2. Write LEVICT-PROOF.md section by section.
3. Write levict_check.py.
4. Status message.

## Log
- EvictTrace.lean DONE (778 l, builds): snapOf/srvOf/entOf, esqFrom/esq/ewsq/nadm/ewend (Phase.Ctx dot names),
  pA, evN, admN, SR.toCO; esq_next, nadm_le, evCall_eq, evCall_ok, ewend_eq; prune_trace, pA_card; step_facts,
  ci_esq, step_at, esq_k, esq_R0, esq_R_nonneg, ewsq_mono/nonneg/supp/big/legal, **res_pay**, **first_entry**,
  **service** (Lemma 3.4, 2n), prune_count, evN_le_card, evN_step, **evN_window** (Σ_{Icc α₀ α₁} evN + 1 ≤ n + α₁−α₀),
  **nadm_le_events** (nadm + 1 ≤ n + 9Σ_{α<nadm} evN), EQ, chk_cont, affOp_stop, pdSort_stop, adm_stop, **end_spec**.
  Section variables: hU hF hc (hG : 6n < F.grow) hcall; pass `(F := F)` when F is not inferable.
- Read LINEAR-PHASE-BOUND.md and LPB-PROOF.md fully (LPB-PROOF complete: Thm LPB, facts F1-F5, C1-C6, R1-R4,
  Lemmas 2.1-2.5 endpoint, 3.1 deficit, 4.2-4.4 survival/monotone/payment, 5.1-5.7 groups, 6.1-6.8 segments, 7.1).
  Plan: LEVICT-PROOF reuses these by number, adapting C1-C3 to the eviction schedule.
- Read PHASE-PROOF §§0-11 (rule PHASE, growth vector Cor 2.5, Lemma 2.6, §3 sorts Lemma 3.2, Thm 4.1 fold=R*, §5 call
  lemmas P1-P3, Lemma 5.4, §6 soundness, §7 valid, §8 outer count, §11 costs).
- Analysis done (all note claims verified on paper, details below in LEVICT-PROOF). Key adaptations:
  E1 p_i > -2W_i (old residents), E2 p_x>=1; Lemma 3.1 analog V<=9240u; payment via disjoint residences of j;
  groups/segments = LPB §5/§6.1-6.3 verbatim with events; propagation via service guarantee (B=4n cutoffs);
  exceptional <= 46n-10 per segment; events < 20 053 882 n^3 Z; admissions <= (n-1)#calls + 9 events.
  PD uniqueness: extension trick (adjoin node o, Lemma 2.4 of PHASE-PROOF) + Affine.sorted_unique.
  Coordinate sorts: endpoint invariance (PHASE-PROOF §4.2) + words (translations, permutations); total via norm identity.
  Large sorts: Q=|λ-λ'|^2>225mL^2, min t>64mL; incidence: V_J=h(8m-(Y,d)) monotone via positivity for d
  (Lemma 7.1 argument) + imaginary direction for d; same support same segment => L'<L/2 (box argument);
  incidences <= n^3Z(581+342b+45b^2) <= 968 b^2 n^3 Z.
- Wrote LEVICT-PROOF §0 (rule, theorem, status), §1 (facts; call axioms CA1-CA5), §2 (PD uniqueness, invariance, replay).
  Next: §3 call invariants + service guarantee + witness lemma; §4 items 1-2; §5 counting.
- Wrote §3 (Lemmas 3.1 invariants, 3.2 witnesses, 3.3 snapshot, 3.4 service guarantee, 3.5 events/admissions,
  3.6 calls end) and §4 (items 1,2). Next: §5 event count.
- Wrote §5 (event count: Lemmas 5.1-5.9, totals 20 053 882 n^3Z events, < 2^28 n^3Z admissions). Next: §6 coordinate sorts.
- Wrote §6 (models, Lemmas 6.1-6.5, Thm 6.3 item 4). PD classification derived from affB_classify via extension.
  Next: §7 large sorts + incidence count; §8 op count + cutoffs; §9 gaps; §10 checks; §11 Lean plan.
- GAP FOUND in LPB-PROOF Lemma 4.3 (harmless): tracking range includes the moment after the stopping operation of
  call f(R), where xi may be short (tallness fails). Fix: restrict range to moments before the operation ending call
  f(R); all uses (payments, propagation) only need moments before some later reset/event. Put remark in LEVICT §5.1.
- Large-sort same-support drop is L' < L/16 (not just 1/2): ||lambda||^2 <= m L^2 vs 256 m L'^2.
  Incidence bound recomputed: I <= (n^3Z/4)(869+477b+45b^2) < 348 b^2 n^3 Z.
- Wrote §7 (Lemmas 7.1-7.6, Thm 7.7 incidences < 348 b^2 n^3 Z) + tracking-range remark. Next §8 op count, §9-11.
- Wrote §8 (implementation costs, Lemma 8.1 bucket merge, valid O(n^4Z), Cor 8.2 cutoffs) and §9 (gaps list).
  Next: levict_check.py, then §10 checks, §11 Lean plan, status message.
- Writing levict_check.py: own outer loop (copy of pc.phase_descend logic) + LEVICT call with checks
  (I1-I3, exterior formula, service <=2n, Lemma 3.5 windows, witness props, star R3/Lemma 5.1, PD uniqueness vs
  random-order plays, commit/replay, coord sorts vs pc.fold, large flag min t>64mL, trackers for Lemma 7.5/7.6);
  part B standalone coordinate sorts (seed 87413) incl. bucket merge; part C box argument synthetic (seed 90541).
  Families: valid (Hurwitz), affine strings, reset, random arbitrary, dense stars, tall affine strings, theta.
- levict_check.py written (1141 lines); smoke test (trials=1, seed 5) passes all parts. Not yet exercised:
  PD replay, E-type PD, Lemma 7.6(c) in runs; part C large states (patched walk to drive level down).
- Part C patched (every third walk drives level down): 276 large states, all L'<L/16. Full run started in
  background: trials=60 seed 74841 -> /tmp/levict/full60.log. Writing §11 Lean plan meanwhile.
- Full run trials=60 seed 74841 PASSED (2m35s): 1943 runs (360 valid/affine/reset/random, 300 tallaff, 180 theta,
  23 stars); 2176 events (453 nonempty A), 13919 admissions, pd_replay 85, large folds 705 (283 continuing, 1144
  incidences), Lemma 7.6(b) checked 78x, 7.6(a)/(c) not exercised in runs (part C synthetic: 276 large states).
  Part B 1296 sorts (648 fin, 648 aff: 299 small/bucket, 349 large). Running a second seed.
- Second seed 20261213 PASSED. Wrote §10 (checks) and §11 (Lean plan) into LEVICT-PROOF.md. Next: final proofread,
  journal state, status message to main, stop.

## LEVICT2 (Lean Step 1: correctness, items 1-2)

### Goal
Lean files `lean/QuiverMutation/SimpleDesc/Evict*.lean` (+ `EvictCheckAxioms.lean`): computable `descendEv`
(PHASE outer loop around a local-eviction call), `descendEv_sound`, `descendEv_valid`, `descendEv_terminates`,
Lemma 2.1 (PD sort uniqueness via one-node extension + `Affine.sorted_unique`), Lemma 2.2 (endpoint invariance).
Do not touch PhaseLin*.lean (LPB4), nor any existing file.

### Design (2026-12-13)
- `EvictRule.lean`: `EvFuel` (grow, pd, corr, adm, prune); call state `St` (W, A residents, R residence totals,
  k admissions, snap, srv); PSD test = `insertAll` over the sorted list of a set from `(∅,0)` (ok ⇒ GI ⇒ PSD,
  indef ⇒ ¬PSD); eviction set = one-pass minimization (`shrink`, keep x, drop l if rest still indefinite) ⇒
  minimal non-PSD ⇒ x ∈ K, |K| ≤ 10 (pattern lemma), connected; `prune` loop; service choice guarded by p>0
  (Lemma 3.3 makes the guard vacuous; Step 2); fill = argmin of resident-neighbour count; admission = chk(fire x)
  then `sortJ` (affine: PHASE `affOp`; PD: bulk `corrLoop` + endpoint check, else replay `pdSort`).
- Outer: `stepEv` copies `stepPh` with the call replaced; `stepEv_cases`: non-call branches equal `stepPh F'`
  (any F'), so close-pair cases reuse `stepPh_frame`, `Phi_step`, `stepPh_ne_reject`.
- Call invariant `Inv` (all inputs): Legal, big, W ≥ 0, supp W ⊆ S, residents ⊆ S with W ≥ 1, start.
  Validity per firing/affine op via PHASE `fire_valid`/`aff_valid` with a *virtual phase start*
  W₀' = W − 1 on the residents (VP has no p2/p3 fields). Affine op on all inputs: own copy of `aff_tp` with Inv.
- Call fuel: admissions ≤ H (each admission lowers ht by ≥ 1); fuel `adm > 2^Z` (heights ≤ max|h₀| < 2^Z).

### Log
- Read COMMON.md, LEVICT-PROOF §0-4, §11, PhaseRule, PhaseGen/TGen/TP/Sound/Valid/Outer interfaces.
- EvictRule.lean (defs, builds), EvictPrune.lean (test exact, shrink/witnessSet minimal+connected+≤10 via
  pattern lemma, prune_spec; builds), EvictOps.lean (EOk outcome predicate, BI invariant, chk_e, corrLoop/pdSort/
  pdEv lemmas, aff_e = copy of aff_tp for BI, sortJ_e; builds). NOTE: inside namespace Evict plain `comp` resolves
  to SimpleDesc.comp (Graph.lean) — always write `Phase.comp`, `Phase.comp_subset`.
- Next: EvictCall.lean (vp_virt, sortJ_sound/valid, adm_e, entrant_spec, CI, sel_spec, evLoop_spec), then
  EvictOuter.lean (stepEv_cases, frame/Phi/ne_reject/ne_oof, descendEv_* theorems).
- 2026-12-13 MILESTONE: EvictCall.lean (CI invariant, vp_virt, sortJ_sound/valid, adm_e, admit_spec, sel_spec,
  evLoop_spec, evCall_spec), EvictOuter.lean (stepEv_eq, stepEv_frame, loopEv_frame, descendEv_sound, Phi_stepEv,
  stepEv_ne_reject, descendEv_valid, EvFuelOK/evFuel, descendEv_terminates, descendEv_evFuel) and
  EvictCheckAxioms.lean all build; axioms = [propext, Classical.choice, Quot.sound]. Renamed `admit` -> `admitStep`.
- Next: EvictSort.lean — Lemma 2.1 (PD sort uniqueness via one-node extension + Affine.sorted_unique), Lemma 2.2
  (endpoint invariance), and Lemma 2.3 (pdEv = pdSort, i.e. bulk+replay equals checked play) if feasible.
- EvictSort.lean (abstract ι): affData_of_affB_univ, pd_posPlay_length(_sq), pd_sort_exists, lift/extension lemmas,
  pd_sort_unique (Lemma 2.1 via extG + sorted_unique; finiteness of N(q̂) comes free from Sorted.ncard),
  pd_pre_letter/pd_pre_word (Lemma 2.2 PD), pd_word_endpoint. EvictOps: pdEv_eq_pdSort (Lemma 2.3 for the fixed
  play order: bulk+replay = checked play). All axioms clean.
- Remaining ideas (optional): faithfulness extras for Step 2 — (I3) residence totals p_i ≥ 1−2R_i, Lemma 3.3 guard
  vacuity, PD step fires R*(p_J) (pd_word_endpoint applied to qW). Not required for Step 1.
- CI extended with (I3) `res` (R_i ≥ 1, p_i ≥ 1 − 2R_i) and Lemma 3.3 `snapI`; `service_guard`, `entrant_service`
  (guard of the service choice is vacuous), `p_lower`, `p_mono_out`; adm_e now also exports locality and
  `p_x ≤ ΔW_x`. EvictTotal.lean: `cutConn_GJ`, `pdSort_sort`, `pdEv_sort`, `pdEv_sortedTotal` (PD step fires R*(p_J)).
- 2026-12-13 STEP 1 DONE. 8 files, 1978 lines, all build (`lake build QuiverMutation.SimpleDesc.EvictCheckAxioms`),
  every checked theorem depends only on [propext, Classical.choice, Quot.sound].

### Current state (LEVICT2, final)
Step 1 complete. Headline: `Evict.descendEv_sound`, `Evict.descendEv_valid`, `Evict.descendEv_terminates`
(`descendEv_evFuel` with `evFuel n Z`, `outerFuel n Z`); Lemma 2.1 `pd_sort_exists`, `pd_posPlay_length_sq`,
`pd_sort_unique`; Lemma 2.2 `pd_pre_word`, `pd_word_endpoint` (affine case = PHASE `pre_word`); Lemma 2.3
`pdEv_eq_pdSort`, `pdEv_sortedTotal`; Lemma 3.2 `witnessSet_spec`; Lemma 3.3 `service_guard`/`entrant_service`;
Lemma 3.1 (I1)-(I3) as fields of `CI`; Lemma 3.6 via `evLoop_spec` (admissions ≤ H, fuel `adm ≥ 2^Z`).
Not done (Step 2/3 by design): polynomial event/admission bound (item 3), coordinate sorts (item 4), op count (item 5).
For Step 2: a traced version of `sel`/`prune` will be needed (events with witness, residence totals at eviction);
`PR.ok` already returns the evicted sets in order; `CI.res` gives (I3).

# LEVICT3 (Lean step 2: counts; started 2026-12-23)

## Goal (coordinator)
Formalize Theorem LEVICT item 3 (`docs/adjacent-descent/simple-poly/LEVICT-PROOF.md` §5): on valid inputs (unit
diagonal, `Valid U h₀ P`, `|h₀ j| < 2^Z`, `1 ≤ Z`, the fuel conditions of `EvFuelOK` except the admission fuel),
the number of events of `descendEv` is `< 2^25 n³ Z` and the number of admissions is `< 2^28 n³ Z`. Then the
cut-off variant: a computable `descendEvL` with explicit event/admission counters (`N_ev = 2^25 n³ Z`,
`N_adm = 2^28 n³ Z`) that rejects when a counter is exceeded, with `descendEvL … = descendEv …` on valid inputs and
the every-input counter bounds by construction (pattern: `descendPhL`, `descendPhL_valid`, `descendPhL_cnt_le` in
`SimpleDesc/PhaseLinTotal.lean`). This replaces the exponential admission fuel `2^Z` of `evFuel`.
Reuse the LPB layer (`SimpleDesc/PhaseLin*.lean`, now complete: deficit/payment, groups, overlap, causal anchors,
segments, propagation, BFS, scale counts). The LEVICT2 notes above say a traced version of `sel`/`prune` is needed.
Files: new `lean/QuiverMutation/SimpleDesc/Evict*.lean` files (you may also edit the existing Evict*.lean files and
EvictCheckAxioms.lean, which are yours); PhaseLin* are read-only (import them; if a lemma there is too specific,
make a generalized copy in your own file). Sibling agents work in PhaseCost* and PhaseBits*; don't touch those.

## Current state
- 2026-12-23: read COMMON, LEVICT2 sections, LEVICT-PROOF §0-5, §11, LPB journal, PhaseLin{Run,Seg,Call,Count,Groups,Bfs}
  (parts), Evict{Rule,Call,Outer,Ops,Prune}. Design below. Next: EvictTrace.lean.

## Plan (LEVICT3)
Strategy: the LPB layer is tied to `stepPh`/`traj`; make **sed-copies** of PhaseLin{Run,Pay,Seg,Groups,Causal,Prop,
Bfs,Ratio,Total} with `stepEv` and LEVICT's call model, keeping the LPB *shape*: moments of a call = selection times
`α ≤ nadm` with `ewsq α = (esq α).W` (replacing `wsq φ ≤ nres`), `ewend` (replacing `wend`). Items = events
`R = (τ, code)`, code = `α * n + e` (`α` = admission/selection time, `e` = index in the prune list); moment `R.2 / n`.
Names get an `E`/`e` prefix (no clash with Phase names under `open Phase`).
Files (in order):
1. EvictTrace.lean — per call: `Ctx.esq` (iterate `sel`), `admCnt`/`nadm`, prune trajectory `pA` (residents before
   event e), `evN` (#events at α); CI along esq; BI facts (nonneg, supp S, mono, big, legal); residence invariant
   `w(α)·R_i(α) ≤ Σ_{β∈[γ,α)} w(β+1)ΔW_i(β)` for antitone w ≥ 0 when `i ∉ A_γ`, γ ≤ α; (S1) `(esq α).k = α`;
   (S2) service: `p_i(α₀) > 0`, `α₀ + 2n ≤ nadm` ⇒ some α ∈ [α₀, α₀+2n) fires `≥ p_i(α₀)` at i;
   (S3) `Σ_{α∈[α₀,α₁]} evN α ≤ n − 1 + (α₁ − α₀)`; per-call admissions ≤ n + 9·events;
   end predicate on valid inputs (pre-flip `Wp`, `Flip c Wp W`, `hcheck` stop) for admission stops; exhausted end ⇒
   `W = ewsq nadm`.
2. EvictCount.lean — `selCnt` (events, admissions) per selection step, `evCnt`, `stepEvCnt`, `loopEvCnt`,
   `descendEvCnt`; limited `evLoopL`/`stepEvL`/`loopEvL`/`descendEvLRun` with two budgets, `descendEvL`;
   `_eq` lemmas (pattern PhaseLinCount).
3. EvictRun/EvictPay/EvictSeg/EvictGroups/EvictCausal/EvictProp/EvictBfs/EvictRatio/EvictCountTotal — copies.
   Payment (Lemma 5.2): `payA τ β = ht(W_{β+1})·Σ_K ΔW(β)` over admission steps after the event's moment; event amount
   `u = ht(W_α)·R_j(α)` ≤ Σ of payA over the residence interval [γ_r, α_r) (γ_r = last time ≤ α_r with j ∉ A);
   intervals disjoint. Lemma 5.1: `Vt(W_α) ≤ 8778·u` (via CI.res, v ≤ 231, |O| ≤ 9).
   Propagation with factor 2 (thresholds `2^d M`, spacing `Bk = 4n` in ranks):
   `Coef_j(Rb,Rp) ≤ 2 Coef_i(Ra,Rq) − 1` for Ra < Rb ≤ Rp < Rq, i,j ∈ K_Rb adjacent, i ∈ K_Ra, rk Rp ≥ rk Rq + 4n;
   uses Lemma 5.4 (`p_i(Rb) + 2 Coef_i(Ra,Rb) ≥ 1`), Lemma 5.5 (`p_i(Rp) ≤ Coef_i(Rp,Rq)` via S2/S3 or exhausted end),
   window_ge. Exceptional per segment ≤ 10(n−1) + 36n.
   Admissions: per call ≤ n + 9 E_c ⇒ total ≤ n·#calls + 9·#events; need events ≤ ~29.8M n³Z (2^28 = 268M).
4. EvictCheckAxioms.lean: headlines `descendEv_counts_le` (events ≤ 2^25 n³Z, admissions ≤ 2^28 n³Z) and
   `descendEvL_valid`, `descendEvL_cnt_le`.
Hypotheses: Valid, unit diag, |h₀| < 2^Z, 1 ≤ Z, grow > 6n, pd > 4n², corr > 96n², prune > n (any adm/outer fuel).

## Log

# LEVICT4a (Lean step 3: coordinate sorts; started 2026-12-23)

## Goal (coordinator)
Formalize Theorem LEVICT item 4 (`LEVICT-PROOF.md` §6) and the bucket merge Lemma 8.1 (§8.1), as standalone
results in new files `lean/QuiverMutation/SimpleDesc/EvictCoord*.lean` (this prefix is reserved for you; LEVICT3
works in the other Evict* files at the same time — do not edit those).
1. Computable coordinate procedures for a connected block `J` of type `A_m`, `D_m`, `Ã_{m−1}`, `D̃_{m−1}` (models of
   §6, identified by the `O(m)` walk; bounded types use the PHASE routines), returning the sorted total `R*(p)` and
   the final functional `p − G_J R*(p)`; theorem: this is exactly the endpoint of every positive sort (PD case:
   `pd_sort_unique` / `pdEv_eq_pdSort` / `pd_posPlay_length_sq`; affine case with level `−L < 0`: the rounded fold
   endpoint `pd_word_endpoint` / PHASE `pre_word`). Reuse `AffClass.affB_classify` for the type classification.
2. Lemma 8.1 (bucket merge): the merge procedure returns the sorted residual list of §6, with an explicit
   operation count O(m) in the `Costed` model of `DecideCost.lean`; and the `A_m`/`D_m` step-5 procedures with O(m)
   counts (runs by running differences, at most five runs, Lemma 6.5).
Add headlines to a new `EvictCoordCheckAxioms.lean`. Journal: this section (Current state / Log).

## Current state
- 2026-12-23: started. Read COMMON, LEVICT2 sections, LEVICT-PROOF §0-2, §6, §8.1, §11. Next: survey Lean API
  (EvictSort, DecideCost header, AffClass, Affine) and write a design here.

## Log
