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
- EvictCount.lean DONE (240 l): selCnt=(evN,admN), evCnt, evLoopL (budgets Ne Na, check before step), Fits,
  evLoopL_fit/le/rej, evCnt_eq (= Σ_{α<min(admCnt+1,k)} selCnt), stepEvCnt/stepEvL(_fit/_le/_rej), loopEvCnt/loopEvL
  (_fit/_le), descendEvCnt, descendEvLRun, descendEvL, **descendEvLRun_fit**, **descendEvL_cnt_le**.
- EvictRun.lean DONE (≈375 l): eostep/etraj/EIsNext/EAlive (sed of PhaseLinRun), loopEvCnt_eq_sum, eostep_frame,
  ealive_frame, ERunOK (hU hV ag:AdmGood fi), finv/hmono/hanti/alive_le, ectxAt, ECallAt, ecallAt_data, IsEvent,
  card_events, ERs (pairs (τ, α*n+e) in range B × range (F.adm*n)), mem_ERs, stepEvCnt_eq, evN_lt_n, adm_le_events,
  **loopEvCnt_le_ERs** (events ≤ #ERs, admissions ≤ n·B + 9#ERs, B = Phi+1). NOTE: EvictCoord* prefix reserved for
  LEVICT4a — do not use.
- EvictPay.lean DONE (565 l): estep_cases, ESurv, EventW (call, le: α ≤ nadm, inS, ne, card, wit), transfer, ebAt,
  eh_colAt, eG_colAt, tall, imag, at_call, other_step (sed of PhaseLinPay); etrace_tall, etrace_deficit, eend_deficit
  (copy of PhaseLinCall for ewsq/EQ); payA, ecallAt_next, call_facts, **EventW.payment** (Σ_{(τ,β)∈𝓑} payA <
  Vt(ewsq α₀), 𝓑 admission steps lex-≥ (τ₀,α₀) on ℓ with Surv).
- EvictLabel.lean DONE (≈380 l): est/ex/eA/eK/eTot/eamt (need [NeZero n]); ev_prune, ev_resid, ev_K, ev_KS,
  ev_wit, **event_deficit** (Lemma 5.1), **old_twice**, gam (Nat.findGreatest), gam_le/out/great, amt_le_pay,
  gam_sep, **event_payment** (Lemma 5.2: Σ_{R∈𝓡} eamt R j < 9240 eamt R₀ j; 𝓡 ⊆ ERs, j old at R, same slot,
  lex after R₀, ESurv of eK R₀ up to R.1).
- EvictSeg (377 l), EvictGroups (≈300 l; EWOK fields rw Keq mem old max conn; ekey n F R = R.1*(F.adm*n+1)+R.2;
  dyadic_le via event_payment), EvictCausal (179 l), EvictRatio (≈270 l) DONE, all build. Generic sed script for the
  renames: /tmp/evsed.txt (may be lost; renames = prefix e/E on run/group names, ewsq/nadm/ewend, ERs, ekey n F).
- EvictProp DONE (166 l): ekap, ESeg, ECoef (moments R.2/n, no +1), eseg_nodrop, emom_mono, ekey_mom, edepth0.
- EvictBfs design: EQual M i dd R := i ∈ K R ∧ ∀ R' ∈ seg, key R ≤ key R' → dd*(4n) ≤ rk R' → Coef_i(R,R') < 2^dd M.
  epropagate: Ra<Rb≤Rp<Rq, rk Rq + 4n ≤ rk Rp, i ∈ K Ra ∩ K Rb, j ∈ K Rb, G i j ≠ 0 ⇒ Coef_j(Rb,Rp) ≤ 2Coef_i(Ra,Rq) − 1.
  Pieces: fired_le (call: p_i(α₀)>0, α₀≤α₁≤nadm, (p_i(α₁) ≤ 0 ∨ α₀+2n ≤ α₁) ⇒ p_i(α₀) ≤ W_{α₁} i − W_{α₀} i);
  resid_bound (Lemma 5.4: p_i(Rb) + 2Coef_i(Ra,Rb) ≥ 1; cases incoming/old, same call via old_twice, res_pay w≡1);
  next_cut (Lemma 5.5: p_i(Rp) ≤ Coef_i(Rp,Rq); same call: inject [Rp,Rq] ∩ seg into (Icc α_p α_q).sigma (range evN),
  evN_window ⇒ α_q ≥ α_p+2n; later call: non-drop end ⇒ EQ last clause + QC case 3 ⇒ p ≤ 0 at W_nadm).
- EvictBfs part 1 builds: sum_Ico_tele_int, res_le, fired_le, erk, nodrop_exhausted, ecoef_same, ecoef_nonneg,
  resid_bound (5.4), seg_count, next_cut (5.5). NOTE regular_bound must use etot_le_coef (R_k(R) ≤ Coef_k(R'',R) for
  an earlier qualifier R''; x has R = 0) instead of LPB's Coef R R = Tot. Next: etot_le_coef refactor, epropagate,
  rank section (EQual spacing 4n, enext_memk, qual_prop, qual0, regular_bound, marked_card, egrp_card).
- EvictBfs DONE (≈665 l): etot_le_coef, resid_bound, seg_count, next_cut, exi_p, ecol_G, eG_self, **epropagate**,
  EQual (spacing 4n), EMarked, EDd, erk_lt/inj, enext_mem, elow_rank_card (≤ 36n), enext_memk, equal_prop, equal0,
  **eregular_bound** (rank ≥ 36n, unmarked ⇒ ∀ k ∈ K, eTot < 2^9 M), emarked_card, **egrp_card** (#Grp ≤
  (EDd+1)(10(n−1)+36n) + #{∀ k ∈ K, eTot < 2^9 M}).
- EvictCountTotal part 1 DONE (346 l, builds): eexists_wdata, egood_card, egrp_total, esum_split, card_ERs_grp,
  eslot_sum, ers_bound (#ERs ≤ (46n−10)(G+22n(n−1)Z) + 18480(n−1)(13G+n(4n−1)Z)). Renamed Groups' dyadic_le →
  edyadic_le. NEXT: headline descendEv_counts_le (#ERs ≤ 11.2M n³Z ⇒ events ≤ 2^25, admissions ≤ n·B+9#ERs ≤ 2^28),
  descendEvL_valid, EvictCheckAxioms.
- (old) NEXT: EvictCountTotal = copy of PhaseLinTotal: exists_wdata (events: K = eK, v from ev_wit, j = argmax eTot over
  K.erase x), good_card (scales of eamt), grp_total, card_ERs_grp, slot_sum, rs_bound, headline.
- (old) NEXT: EvictProp (kap, ESeg, ECoef between moments (no +1), seg_nodrop, emom_mono, depth0), EvictBfs (propagate
  with Lemmas 5.4/5.5, Qual with spacing 4n, regular_bound, marked_card, grp_card), EvictCountTotal.
- (old plan line) EvictLabel.lean: est/ex/eA/eK (concrete: witnessSet of pA), eTot (= R at the moment), eamt; event_facts;
  event_deficit (Lemma 5.1: Vt ≤ 9240·eamt); residence disjointness; event payment_label (via res_pay with
  w = ht∘ewsq, γ_R = Nat.findGreatest (j ∉ A_γ) α_R, intervals disjoint). Then EvictGroups (copy, Phase.WData
  reused, EWOK with K_eq/mem (label old member)/max/conn).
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
- 2026-12-23 **LEVICT3 DONE.** Headlines (all in EvictCheckAxioms.lean, axioms = [propext, Classical.choice,
  Quot.sound]; no sorry/admit/axiom/native_decide):
  `descendEv_counts_le` (EvictCountTotal): Valid U h₀ P, U i i = 1, |h₀ j| < 2^Z, 1 ≤ Z, AdmGood F n ⇒
    (descendEvCnt F U h₀ fuel).1 ≤ 2^25 n³ Z (events) ∧ .2 ≤ 2^28 n³ Z (admissions); proof gives #events ≤ 11.2M n³Z.
  `descendEvL_valid`: same hyps ⇒ descendEvLRun F U h₀ fuel (2^25n³Z) (2^28n³Z) = (descendEv …, descendEvCnt …) and
    descendEvL … = descendEv …; `descendEvL_cnt_le` (every input: counters ≤ budgets); `descendEvLRun_fit`.
  `descendEv_terminates_poly` / `descendEv_evFuelP` (EvictPoly): valid inputs, AdmGood, F.adm > 2^28 n³Z, outer fuel
    > 22n(n+1)Z+n ⇒ no outOfFuel (replaces the exponential admission fuel 2^Z).
  New files (4981 lines): EvictTrace 778, EvictCount 248, EvictRun 371, EvictPay 565, EvictLabel 359, EvictSeg 377,
  EvictGroups 306, EvictCausal 179, EvictRatio 269, EvictProp 166, EvictBfs 665, EvictCountTotal 486, EvictPoly 165;
  EvictCheckAxioms 47. Build: `lake build QuiverMutation.SimpleDesc.EvictCheckAxioms`.
- 2026-12-23 MILESTONE: **descendEv_counts_le** (events ≤ 2^25 n³Z, admissions ≤ 2^28 n³Z; Valid, unit diag,
  |h₀|<2^Z, 1≤Z, AdmGood F n; any adm/outer fuel) and **descendEvL_valid**, **descendEvL_cnt_le**, descendEvLRun_fit
  proved; EvictCheckAxioms builds, all [propext, Classical.choice, Quot.sound]. Next (optional, doing it):
  EvictPoly.lean — descendEv_terminates_poly (valid, AdmGood, F.adm > 2^28 n³Z, outer fuel > 22n(n+1)Z+n ⇒ no oof),
  replacing the exponential admission fuel. Then final report.
- (earlier) 2026-12-23: read COMMON, LEVICT2 sections, LEVICT-PROOF §0-5, §11, LPB journal, PhaseLin{Run,Seg,Call,Count,Groups,Bfs}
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
- 2026-12-23: started. Read COMMON, LEVICT2 sections, LEVICT-PROOF §0-2, §6, §8.1, §11, EvictSort, PhaseEnd.
  Design below. EvictCoordBasic.lean DONE (395 l, builds): dot, castF, Model/coord/refl/reflW/Reach/IsGram,
  coord_fire (L6.1), playG_coord, regG_coord, normId, Reach.trans/symm, refl_eq_swap/negswap, reach_perm,
  endpoint_pd, endpoint_aff, tot_pd, tot_aff (L6.4). Next: EvictCoordModels.lean (integer roots αZ, gramZ,
  GCM/PosDefZ/AffData from coweights, cutConn_of_walk; models A, D, Ã, D̃).
- EvictCoordModels.lean (405 l, builds, no sorry): gramZ/ofZ/isGram_ofZ, Q_gramZ, IsCoweight, posDefZ_of_coweight,
  affData_of_coweight (j₀ affine node, d j₀ = 1), cutConn_of_walk, castZ_ss/sa, sumZ_ss/sa, dot_ss/sa, sum_chain;
  A: aZ, ωA, coweight_A, gram_A, gcm_A, cutConn_A, mA, reach_A (all perms); Model.IsMove (+add/neg/zsmul/sum/
  map/perm); cAff L; Ã: atZ, ωAt, dAt, affData_At (n ≥ 1), mAt n L, two_At, reach_At_perm, move_At_basic,
  move_At (translations L·k, Σk = 0). Next: D (dZ k), D̃ (dtZ k) in a new file EvictCoordModelsD.lean.
  Lean tip: after split_ifs with Fin.ext_iff, use `first | contradiction | omega` (omega ignores `False` hyps).
- EvictCoordModelsD.lean (builds): dZ k (D_{k+2}), dZ_apply, castD, gram_D, gram_D', gcm_D, ωD, coweight_D,
  walkD, cutConn_D (k ≥ 1), mD, flip S l, exists_perm2, DStruct M ν, reach_DS_perm, reach_DS_flipLast,
  reach_DS_flipPair, reach_DS_flipEven, dStruct_mD; D̃: dtZ, dDt, ωDt, theta_D, castNeg_sa, gram_Dt_none_some,
  affData_Dt (k ≥ 1), mDt k L, dStruct_mDt, two_Dt, flip_add/flip_flip/dot_neg_right, move_Dt_basic,
  move_Dt (translations L·v, Σv even). ALL MODELS DONE, no sorry (Basic 396 l, Models 405 l, ModelsD ~440 l).

- EvictCoordProc.lean (builds): lamOf, coord_lamOf, spec_of_endpoint, coordA + **coordA_spec**, dsort,
  reach_dsort, dsort_nonpos, coordD + **coordD_spec** (k ≥ 1). EvictCoordCheckAxioms.lean builds; all clean
  [propext, Classical.choice, Quot.sound]. Next: affine procedures (EvictCoordAff.lean): Ã then D̃.

- EvictCoordAff.lean (builds): card_top, ωAt₀, lamAt (centred), levAt, atSort, totAff (Lemma 6.4(b) formula),
  coordAt, coord_lamAt, atSort_spec, **coordAt_spec** (n ≥ 1, evG p (dAt n) < 0). Next: D̃ procedure
  (coordDt, dtSort with round + correction at argmax|ρ0|, μ = L • dsort ρ) in the same file.

- 2026-12-23 MILESTONE: item 4 DONE for all four types. EvictCoordAff.lean adds levDt, dtShift, dtSort,
  coordDt, ωD_theta, dtShift_spec, dsort_ne_last, dtSort_spec, **coordDt_spec** (k ≥ 1, evG p (dDt k) < 0).
  CheckAxioms: coordA_spec, coordD_spec, coordAt_spec, coordDt_spec all [propext, Classical.choice, Quot.sound].
  Next: Step C (EvictCoordCost.lean): Costed merge of sorted lists, run counting (Lemma 6.5), bucket merge L8.1.

- EvictCoordCost.lean (builds, 230 l): mergeC (tick |l1|+|l2|, List.merge), mergeAllC (+perm/sorted/cost ≤
  #pieces·len), runsOf/desc/runsOf_spec, runsC, sortRunsC (+perm/sorted/cost ≤ (2+desc)·len, sortRunsC_ofFn =
  ofFn (f ∘ Tuple.sort f)), desc_ofFn, suffix/suffix_ofFn (running sums), stepA, **stepA_val**, desc_lamA,
  **stepA_cost** (≤ (m+1)(3+#pos p)), **pos_count_le** (Lemma 6.5), **stepA_cost_entrant** (≤ 7(m+1)).
  Next: EvictCoordBucket.lean — Lemma 8.1 for Ã (stretches by floor, order by increasing |β| (mergeSort),
  mergeAllC; potential Φ(rs) = Σ_s |s|·#{t : key t ≤ key s} bounds the cost; per run keys strictly increasing ⇒
  #{|β| ≤ b} ≤ R(2b+1); rotation of sorted f-list = ofFn (ρ ∘ sort ρ)). Then D step 5 (split runs at 0).

- Bucket-merge design (EvictCoordBucket.lean): frac x = x − ⌊x⌋, lv x = natAbs ⌊x⌋; piecesAt b r = [filter ⌊·⌋=b,
  filter ⌊·⌋=−b (b≠0)] mapped frac; group G_b = mergeAllC (runs.flatMap (piecesAt b)) (cost ≤ 2R|G_b|);
  groups b = c..B, result mergeAllC groups (cost = |G_c| + |flat rest| + cost rest ⇒ ≤ Σ_x (lv x + 1 − c) by the
  pointwise identity φ_c = [lv=c] + [c<lv≤B] + φ_{c+1}); value sorted perm of X.map frac (counts).

- EvictCoordBucket.lean (builds, ~255 l): frac, lv, piecesAt, bucketAux, bucketC; length_filter_eq_sum,
  piecesAt_perm/sorted, pieces_flatten_perm, length_flatMap_piecesAt, bucketAux_spec (perm/sorted/cost potential),
  **bucketC_val** (= ofFn of fractional parts sorted), **bucketC_cost** ((2+2R)|X| + R(B+1) + Σ(lv+1)),
  **bucketC_cost_small** (≤ 115 r + 5 with ≤ 5 runs, Σ|X| ≤ 16r, B = Σ lv).
  rot, rot_eq, **atSort_bucket** (ofFn (atSort/L) = rot (bucketC X B).val (n+1) s: the bucket merge + rotation
  computes exactly the Ã procedure's sorted residual list).
  Remaining (optional): D̃ variant of L8.1 (round, |ρ|); D step-5 cost (split runs at 0); classification link
  (affB_classify ⇒ unbounded affine block ≅ Ã/D̃ model) and the O(m) walk.

- EvictCoordCostD.lean (builds): negAbs, absPieces (+sorted/perm), stepDC, **stepDC_val** (= ofFn (v ∘ sort v),
  v = −|λ|, the list s of dsort), **stepDC_cost** (≤ (4 + 2 desc)·r), **desc_lamD**, **stepDC_cost_entrant**
  (≤ 12 m after the entrant's firing).
- 2026-12-23 FINAL (LEVICT4a): 10 files EvictCoord*.lean, all build via
  `lake build QuiverMutation.SimpleDesc.EvictCoordCheckAxioms`; 27 checked theorems, all
  [propext, Classical.choice, Quot.sound]; no sorry.
  NOT done: (1) D̃ variant of Lemma 8.1 (bucket merge by nearest integers, |ρ| lists, parity re-insertion);
  (2) O(m) cost of the D running differences (coordinates λ for D; A has `suffix`); (3) link from
  `AffClass.affB_classify` / Dynkin classification to the models (a connected block of unbounded size is ≅ one of
  aZ/dZ/atZ/dtZ, plus the O(m) identifying walk) — item 4 is stated for the model matrices `gramZ (…)`.

## HANDOFF / plan for the rest (LEVICT4a)
Step P (EvictCoordProc.lean, import EvictCoordModelsD):
- `lamOf ω p = Σ_j p_j • ω_j`; coord (ofZ αZ 0) (lamOf ω p) = castF p from IsCoweight.
- generic `spec_of_endpoint`: floor-defined outputs ⌊T j⌋, ⌊Q j⌋ equal t, q (Int.floor_intCast).
- A_m: μ = l ∘ Tuple.sort l (Tuple.monotone_sort), coord μ i = μ i − μ(i+1) ≤ 0; `coordA m p` returns
  (⌊ω_j·(l−μ)⌋, ⌊coord μ⌋); thm via endpoint_pd (gcm_A, posDefZ_of_coweight coweight_A, cutConn_A, isGram_ofZ,
  reach_A) + tot_pd.
- D_{k+2} (k ≥ 1): `dsort l` = s := v ∘ Tuple.sort v, v = −|l|; if #pos(l) odd negate s(last). Reach: flip P l = v
  (P = positives) via reach_DS_flipEven; odd case S = P Δ {σ last} gives update v j (−v j). Nonpos: s monotone ≤ 0.
- Ã_n (n ≥ 1, L = −Σ p > 0): center l (Σ l = 0, α ⊥ 1); X = l/L, fl = ⌊X⌋, f = X − fl, s = −Σ fl,
  τ = Tuple.sort f, k_t = fl_t + [n+1−s ≤ τ⁻¹ t], ρ = X − k, μ = L • (ρ ∘ Tuple.sort ρ); translation by −Lk via
  move_At (Σk = 0 needs #{p ≥ n+1−s} = s, 0 ≤ s ≤ n+1), q_none = L(X'_n − X'_0 − 1) ≤ 0 since |ρ_i − ρ_j| ≤ 1.
  Totals by tot_aff (j₀ = none, ω none = 0, hωa from affData proof data).
- D̃_{k+2} (k ≥ 1): round, correction at argmax |ρ0|, μ = L • dsort ρ; move_Dt; q_none ≤ 0 since
  |ρ_i| + |ρ_j| ≤ 1 for i ≠ j.
Step C (EvictCoordCost.lean): Costed merges (cost = |l1|+|l2|), runs, Lemma 8.1 bucket merge, A/D step-5 O(m).
Step X: EvictCoordCheckAxioms.lean.

## Design (LEVICT4a)
Namespace `QuiverMutation.SimpleDesc.EvictCoord`. Coordinates `l : Fin r → ℚ`, `dot`.
- Basic: `Model J r` (roots `α : J → Fin r → ℚ`, offsets `c`), `coord l j = dot l (α j) + c j`,
  `refl l i = l − coord l i • α i`, `reflW`, `Reach` (∃ word). `IsGram G` (`G i j = α i · α j`). Lemma 6.1 =
  `fireG G (coord l) i = coord (refl l i)` (works for ANY offsets); `playG_coord`, `regG_coord`
  (`l − reflW l E = Σ R_i α_i`); casts ℤ→ℚ; Reach symm (α·α = 2), perms from adjacent swaps
  (`Equiv.Perm.mclosure_swap_castSucc_succ`), conjugation; norm identity `RᵀGR = 2pᵀR`; generic endpoint thms
  (PD: `pd_pre_word`/`pd_word_endpoint`; affine: `Phase.pre_word`/`endTot_unique`), totals via coweights `ω`
  (`ω_j·α_i = δ_ij`; affine: `t = w + t₀ d`, `t₀ = (pᵀw − ½|l−μ|²)/L`).
- Models: A_m (J = Fin m, r = m+1), D_n (J = Fin n), Ã_n (J = Option (Fin n), r = n+1, θ = u₀ − u_n),
  D̃_n (J = Option (Fin n), r = n, θ = u₀ + u₁); `none` = affine node 0 with offset −L.
- Procedures computable via `Tuple.sort` (perm ⇒ Reach). D signed sort: ν = −|l| sorted, last negated iff
  #pos(l) odd (Reach via flipping an even set P or P Δ {argmax ν}).
- Costs (Lemma 8.1, A/D step 5): Costed list merges; costed outputs proved equal to `List.ofFn` of the procedure
  output by uniqueness of sorted perms.

## Log

# LEVICT4b (Theorem 7.7: incidences of large sorts; started 2026-12-23)

## Goal (coordinator)
Formalize `LEVICT-PROOF.md` §7: Lemmas 7.1–7.6 and **Theorem 7.7** — on a valid input (unit diagonal,
`Valid U h₀ P`, `|h₀ j| < 2^Z`, `1 ≤ Z`, `AdmGood F n` as in LEVICT3's `descendEv_counts_le`), the sum `I` of `|J_σ|`
over all continuing large folds `σ` of a `descendEv` run (large: `‖λ‖₂² > 256mL²` for the coordinates `λ` of `p_J`
just after the entrant's firing; only components of the unbounded affine types `Ã_{m−1}`, `D̃_{m−1}`) satisfies
`I ≤ ¼(869 + 477b + 45b²)n³Z` (`b = ⌈log₂(2n)⌉`); state it as `I ≤ 348·b²·n³·Z` (or the exact form) with an explicit
definition of the counted quantity on the run (a function of `descendEv`'s trace, like `descendEvCnt`).
Then the incidence-limited variant: extend LEVICT3's `descendEvL` with the incidence limit `N_inc = 4096·b²·n³·Z`
(reject when a large continuing fold would push the sum over `N_inc`; §8.3), prove it equals `descendEv` on valid
inputs and that the counted sum stays `≤ N_inc` on every input (pattern `descendEvL_valid`, `descendEvL_cnt_le`).

Reuse: LEVICT3's e-copies of the LPB layer (EvictTrace, EvictPay, EvictSeg, EvictGroups, EvictCausal, EvictRatio,
EvictProp, EvictBfs, EvictCountTotal: groups `G`, anchors, `M_G`, `D_G`, `s_G`, segment counts and their sums
`Σ s_G`, `Σ D_G`, `Σ log₂ M_G`); §6 facts from LEVICT4a's files `EvictCoordBasic/Models/ModelsD/Proc.lean`
(read-only: `coord_fire` = Lemma 6.1, `tot_aff`/`normId` = Lemma 6.4, models). If you need Theorem 6.3
(`‖λ'‖∞ ≤ L` for the final coordinates) and LEVICT4a has not proved it yet, prove it in your own file from the
definitions, and tell the coordinator.
Files: new `lean/QuiverMutation/SimpleDesc/EvictInc*.lean` only (+ `EvictIncCheckAxioms.lean`). Do not edit any
existing file: Evict* (LEVICT3, committed) and EvictCoord* (LEVICT4a, still running) are read-only for you.

## Current state
- 2026-12-23: read COMMON, LEVICT3/4a sections, LEVICT-PROOF §5-§8, EvictRule/Count/Pay/Groups (parts),
  Lin28 LocalPE (`pe_core` needs only v ≥ 0, v ≠ 0, Gv ≤ 0 — so Lemma 7.3 is available for δ), Affine/Roots
  (`sign_coherent_aff`, `refl_mem_aff`, `Nset`), PhaseFold `fold_endTot`. Design below.
- DONE (build, no sorry): **EvictIncDefs.lean** (321 l): `cnorm`, `IsLarge`, `foldInc`, `incN`, `selCnt3`,
  `evCnt3`(+`_eq`, `_fst`), `evLoopL3`, `Fits3`, `stepEvCnt3/L3`, `loopEvCnt3/L3`, `descendEvCnt3`(+`_fst` = LEVICT3
  counts), **`descendEvInc`** (the incidence sum I), `descendEvL3Run`, `descendEvL3`, **`descendEvL3Run_fit`**,
  **`descendEvL3_cnt_le`**. **EvictIncQuad.lean** (~395 l): `qf/bf/ax/eterm`, `qf_sos`, `qf_add_delta`,
  `adjG`, `reach_aff` (AffData ⇒ connected), `walk_cs`, `path_eterm_le`, **`path_bound`**, `bf_le` (C–S),
  `qf_sub_ge` (Minkowski), **`core_bound`**. **EvictIncLarge.lean** (~386 l): `playG_eq`, `Q_regG` (norm id),
  `qf_cast`, **`large_tot`** (Lemma 7.2 abstract: t_i > 64 m L), `InBox/BoxLe`, `boxLe_fire`, `boxLe_add`,
  `boxLe_nonpos`, `posDef_F`, `posPlay_F_le`, `exists_F_sort`, `play_carry`, **`box_norm`** (Lemma 7.6(c) bound:
  BoxLe p M ⇒ yᵀAy ≤ (m−1)(M − δᵀp)²).
- NEXT: EvictIncRoot.lean (Lemma 7.3: `pe_core`-based PE bound for antidominant v, `imaginary_direction`,
  transport to valid frames as PhaseLinRoot), then the run layer.

## Plan (LEVICT4b)
**Model-free design** (no type identification needed; counts MORE folds than the paper — all affine types — which
only strengthens Theorem 7.7 and the cutoff; reported to coordinator). For an affine component `C` with marks `d`,
`o = c.node1 C d` (least mark-1 label, PHASE's), `F = C ∖ {o}`, `w = G_FF⁻¹ p_F` (`gsolve`, as in `fvec`):
`N(p) = Σ_F p_l w_l` (= `‖λ‖²` for the standard model with affine node `o`). **Large**: `N > 256·|C|·L²`.
Math (model-free proofs):
- SOS: `xᵀG_Cx = Σ_{a<b} (−G_ab) d_a d_b (x_a/d_a − x_b/d_b)²`; path (≤ m−1 edges, `−G d d ≥ 1`) + Cauchy–Schwarz:
  `(x_i/d_i − x_j/d_j)² ≤ (m−1)·Q(x)`.
- CORE: `x_F ≤ 0`, `Σ_F d_i(−x_i) ≤ L` ⇒ `N(x) ≤ (m−1)L²` (y with y_o = 0, (Gy)_F = x_F; N = Σ y_i x_i ≤
  L·max|y_i|/d_i ≤ L√((m−1)N)).
- L7.2: `y(p) − y(q) = t − t_o d` ⇒ `Q(t) = Q(y(p) − y(q))`, Minkowski ⇒ `√Q(t) > 16√m L − √(m−1) L`; norm identity
  `−qᵀt = Q/2 ≤ L·max t/d`; path bound ⇒ `t_i > 97mL`.
- L7.6(c): Φ(p) = max(0, max_{v∈𝓑} pᵀv), 𝓑 = {0 ≤ v ≤ d, vᵀGv = 2}; Φ + L nonincreasing under positive firings at
  k ∈ C (s_k permutes 𝓑∖{e_k, d−e_k}; sign coherence) and nonneg additions; PD-sort trick on F (N invariant under
  F-firings) ⇒ q*_F ≤ 0, q*_o ≤ Φ ≤ L − L' ⇒ CORE ⇒ N(p') ≤ (m−1)L² ⇒ large ⇒ L' < L/16.
- L7.3: `pe_core` (antidominant v) + `imaginary_direction`, transported to valid frames (copy of PhaseLinRoot).
Files (planned): EvictIncDefs (counted quantity `incN`, triple counters, limited run, fit/le), EvictIncCore
(SOS/path/CORE/L7.2/Φ/L7.6c abstract), EvictIncRoot (L7.3), EvictIncDeficit (L7.5), EvictIncGroups (groups/segments
for fold items, G1–G4), EvictIncTotal (L7.4, L7.6, Thm 7.7, `descendEvL3_valid`), EvictIncCheckAxioms.

## Log

# LEVICT4c (step-5 oracle: sorts of actual blocks with costs; started 2026-12-23)

## Goal (coordinator)
Close LEVICT4a's gaps and package step 5 of LEVICT (`LEVICT-PROOF.md` §6, §8.1 "step 5", Lemma 8.1) as one costed
function on the *actual* blocks of a run, so that LEVICT4d (costed `descendEv`, running in parallel) can call it.
1. **Identification + transport** (gap 3): a connected block `J` (a `Finset (Fin n)` with Gram `G = symA E`
   restricted to `J`) that is PD, or affine with marks `d` and level `−L < 0`, of unbounded type, is isomorphic to one
   of the models `gramZ (aZ m)`, `gramZ (dZ k)`, `gramZ (atZ n)`, `gramZ (dtZ k)` (via `AffClass.affB_classify` and,
   for PD blocks, LEVICT-PROOF §6 "Types": `J` = extension `Ĵ` (Lemma 2.1) minus a mark-1 node); a computable O(m)
   walk finds the relabelling; transport item 4 (`coord*_spec`) along it.
2. **Gaps 1–2**: Lemma 8.1 for D̃ (nearest integers, residuals in [−½, ½], parity entry re-inserted), and the O(m)
   running-difference computation of the D coordinates.
3. **Large affine folds**: a costed comparison sort (merge sort) with an O(m·log(2m)) count, giving the sorted
   residual list; the Ã/D̃ procedure via it.
4. **The oracle** `sortBlockC c F C b W : Costed (PO n)` (or the exact signature LEVICT4d needs; agree via the
   coordinator): its value equals the step-5 function used by `descendEv` — `sortJ` in `SimpleDesc/EvictRule.lean`
   (PD sort `pdEv`, rounded fold) — whenever `C` is a connected PSD component as in a run (state the precise
   hypotheses under which `descendEv` calls `sortJ`; bounded types m ≤ 9 / E / Ẽ / Ã₁ keep the PHASE routines at
   constant cost); cost ≤ c·m for PD and small affine folds (`‖λ‖₂² ≤ 256mL²`), ≤ c·m·log(2m) for large ones, plus
   O(m) for identification. If equality with `sortJ` cannot hold on every input (e.g. `sortJ` runs out of fuel on
   inputs where the oracle does not), state equality under the conditions descendEv guarantees and report.
Files: new `lean/QuiverMutation/SimpleDesc/EvictSort5*.lean` only. EvictCoord* (committed) and the other Evict*
files are read-only; LEVICT4b works in EvictInc*, LEVICT4d in EvictCost*.

## Current state
(not started)

## Log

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
(not started)

## Log
