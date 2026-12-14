# LPB — linear phase bound for descendPh

## Goal
Phase 1 (paper): `docs/adjacent-descent/simple-poly/LPB-PROOF.md` — complete proof that on `Valid` inputs
`descendPh` uses <= C n^3 Z phases (explicit C), plus the "every trial with a phase limit" variant; check
script `lpb_check.py`. Then status message to main and WAIT for go.
Phase 2 (Lean, after go): `SimpleDesc/PhaseLin*.lean`, headlines in `SimpleDesc/PhaseLinCheckAxioms.lean`.

## Current state
2026-12-13: started. Reading sources.

## HANDOFF (2026-12-13, paused for harness restart)
- Done: read COMMON.md, LINEAR-PHASE-BOUND.md (source), PHASE-DESCENT.md, PHASE-PROOF.md (all), PhaseRule.lean
  (rule), PhaseOuter.lean tail (fuels, `phase_total_le` = fuel arithmetic only), LINN-BLUEPRINT.md, LinN
  TotalEG/GroupsN/Certificate/BudgetWire/CausalN structure headers, AffClass `affB_classify`/`affB_bound`,
  Lin28 `pe_bound`/`imaginary_direction_wired` statements (setting: B skew, phi, w0 with PosSys=WPos; Valid.lean
  already proves `PosSys B0 φR = WPos B0 1` inside `pair_pos_std`).
- Math audit complete in head and summarized in Log below (endpoint lemma: classification-light proof found;
  V monotonicity incl. flips/close pairs checked; grouping/overlap/anchor/causal/segments/propagation re-derived
  with outer-write time; constants give < 2^25 n^3 Z).
- NO files written except this journal. No Lean touched.
- Next step: (1) skim phase_check.py `phase_descend`/`run_call` (lines 334-617) + `reset_instance` (622) to reuse
  in lpb_check.py; (2) write docs/adjacent-descent/simple-poly/LPB-PROOF.md (sections: 0 statement incl.
  trial-limit variant; 1 setup/phase facts P1-P3, witness; 2 positivity + imaginary direction; 3 endpoint lemma
  (path/concavity proof); 4 deficit V and its monotonicity (phase, flip, close pairs); 5 groups/overlap/anchors via
  causal chain with outer-write time; 6 segments + aggregate propagation (<=10n exceptional); 7 geometric count +
  total; 8 Lean plan); (3) lpb_check.py (phases vs n^3 Z on valid families incl. repeated resets; fold-flip
  (y,z)>=2 and t<=31; V monotone); (4) SendMessage main with Phase-1 status and WAIT for go.

## Plan
1. Read LINEAR-PHASE-BOUND.md (source), PHASE-PROOF.md, PHASE-DESCENT.md.
2. Inventory Lean: Phase*.lean names, LinN (Theorem N) structure.
3. Write LPB-PROOF.md, lpb_check.py.

## Log
- Read COMMON.md, LINEAR-PHASE-BOUND.md, PHASE-DESCENT.md, PHASE-PROOF.md, PhaseRule.lean, PhaseOuter.lean tail.
  Facts: Lean has NO defined phase count; `phase_total_le` is just outerFuel*phaseFuel.phases arithmetic.
  `callLoop F k W` per-call phase fuel `F.phases`; resets = `.reset` outcomes of `phase`. Need a new instrumented
  count (e.g. global-budget variant `descendPhL`) for Phase 2.
- Math audit of the note (all in head, recorded here):
  * Endpoint lemma: note's t_i<=31 uses classification (marks>=4 only in E7~/E8~, arm telescoping). My
    classification-light proof: c=-q>=0, c^T t=Q/2<=3, pick j with c_j>=1 => t_j<=3; along a simple (BFS-shortest)
    path j->i, d is concave (2d_v >= d_u+d_w from Gd=0), so unimodal; nonflat edges: 1/(d_a d_b)<=|1/d_a-1/d_b|,
    TV(1/d)=1/d_j+1/d_i-2/mu; flat edges (only at level mu) cost c_e>=mu|dr|; CS/AM-GM =>
    r_i <= 3/d_j + sqrt(C1*Phi)+C2/mu, C1+C2<=6 => d_i r_i<=31.42<32 for d_i in 4..6; crude r_i<=9 for d_i<=3.
    Needs only d<=6 (affB_bound). Then h(u)<=31 sum_J h < h(y) contradiction.
  * P(y)>0 at a flip is impossible (P(z)<=-P(y) since y'=y-nonneg comb of S); so flip case only P(y)<=0.
  * Propagation (aggregate) re-derived: exceptional resets per segment <= 10(n-1)+9 <= 10n (not 20n).
  * Constants: g<=#calls<=45n^2Z; sum(23+logM+D)<=24g+4n^2Z+nZ<=1085n^2Z; nonexc<=18480*1085 n^3Z ~2.006e7;
    total phases < 2^25 n^3 Z holds.
  * Time model for Lean: outer writes (not phases); LinN RunCore/Resets need phase-quiet bins -> do not fit
    (bin of target may change inside a call). Reuse: causal_chain_N (CausalHypN fits outer writes),
    geometric/overlap arithmetic, pe_bound/imaginary_direction_wired (Valid wiring: PosSys = WPos B0 1 as in
    Valid.lean pair_pos_std). Propagation must be re-proved in aggregate form (Certificate.SegHyp is per-firing).

# LPB2 (successor, 2026-12-13)

## Current state
- Read COMMON.md, LPB journal, LINEAR-PHASE-BOUND.md, PHASE-DESCENT.md, PHASE-PROOF.md §§0,1,5,8,9,10.
- Next: inspect Lean rule (PhaseRule/PhaseOuter: descendPh, callLoop, phase, fuels), then write LPB-PROOF.md
  section by section (write early), then lpb_check.py, then status message.

## Log
- Note: PHASE-PROOF §10 claims N_it <= 23n^2Z+n; actually D+n(D+1) = 22nZ+22n^2Z+n <= 44n^2Z+n (n>=1). Use 45n^2Z.
- Lean rule read (PhaseRule.lean). Phase count definition: #evaluations of `Ctx.phase` = sum over calls of
  (#resets + 1); nonempty phases <= that. Fallback k = (ht - 2h_i)/(2g) (ediv). TR/TP (PhaseTP.lean) give
  per-reset facts: big, mono, fired, supp, p2, p3, not PSD. `callLoop_trace` gives reset sequences Ws/As.
- LPB2 math re-derived (all checks pass):
  * Endpoint lemma, clean closed form: along a simple path j..i in J, r=t/d, mu=max d on path:
    r_i <= 3/d_j + 6/mu + (mu/4)(1/d_j+1/d_i-2/mu) [AM-GM sqrt(C1 Phi)<=C1/mu+mu Phi/4, flat edges |dr|<=c_e/mu]
    => t_i <= 11mu/4 + mu^2/4 + 6 <= 31.5 at mu=6, for ALL d_i (no case split, only d<=6).
  * Flip, P(Y)>0 case needs h(z)<h(Y)/2: simple firing via discriminant (8H/31 < h(Y)/2), fallback h(Y)/4, fold g<h/4.
  * Pair division: ell=y: P(x)<=0 by minimality, P(z)=(j+1)P(y)-(j+2)P(x), h(z)<=t<=h(y)/(j+1); ell=x: x'=(j+1)x-jy,
    P(x')>=P(x) by R4 (P(y)<=P(x)), h(x')<h(x). Pair-division comp_drop: 4h_x'h_y' <= t^2 < h_x h_y.
  * Constants: nonexc <= 18480*(n-1)*sum(23+logM+D) <= 18480*1085 n^3Z = 20,050,800 n^3Z; exc <= (10n-1)*67n^2Z;
    calls <= 45n^2Z; total phase evaluations <= 20,051,515 n^3Z < 2^25 n^3Z.
  * Phase count def: Phi = sum over calls (1 + #resets) = #evaluations of Ctx.phase; nonempty phases <= Phi.
- Next: write LPB-PROOF.md section by section.
- LPB-PROOF.md written: §0 statement (+ LPB-L corollary), §1 facts, §2 endpoint lemma, §3 charges, §4 deficit.
  Next: §5 groups (ref time, anchors, overlap, M), §6 segments+propagation, §7 total, §8 notes, §9 Lean plan, §10 checks.
- LPB-PROOF.md §§0-8 written (statement, facts, endpoint lemma, charges, deficit, groups, segments, total, remarks).
  Next: lpb_check.py: own instrumented PhaseRule-faithful run in current coordinates (P(Y)=sum_K v_i p_i, no ghosts),
  cross-checked vs phase_check.phase_descend; Part A exhaustive Lemma 2.3 + random folds; Part B counts Phi/(n^3Z),
  flips (Y,z)>=2, V monotone/payment (witness = non-PSD comp of A, exact Perron power iteration on 3I-G),
  groups/overlap/anchor ratio, segments/regular charges/scale counts. Then §9 Lean plan, §10 checks in doc.
- lpb_check.py written and passing (trials 1,2,4): Part A exhaustive Lemma 2.3 over 12 affine blocks (275,453 vectors,
  observed max t = 30 <= 31, closed form max 31.5); Part B families valid/affine/reset/multi/foldflip/sharp, all runs
  agree with phase_check.phase_descend; flips (fire, fold) satisfy (Y,z)>=2; V monotone; groups/anchors/segments ok.
  No fallback flips observed (discriminant forces a in {3,4}, L=0). Next: big run in background, write §9 Lean plan, §10.
- Big check run (12 trials, seed 20261213) passed in 27 s; numbers recorded in LPB-PROOF.md §10. §9 Lean plan written
  (estimate 4-6k lines). Next: proofread LPB-PROOF.md, then SendMessage main, then stop.

## LPB2 current state (2026-12-13, Phase 1 DONE, waiting for coordinator)
- Files: docs/adjacent-descent/simple-poly/LPB-PROOF.md (479 lines; §§0-10), lpb_check.py (840 lines;
  `python3 -I lpb_check.py 12 20261213` passes in 27 s). No Lean touched. Proofread done (fixed §-ref, fired-ref,
  slot-drop wording, totals).
- Gaps found vs the note and closed in LPB-PROOF: (1) endpoint lemma now from d<=6 only, closed form t_i<=31.5;
  (2) flip case P(Y)>0 needs h(z)<h(Y)/2 - proved per flip kind (simple: 8H/31 via discriminant); (3) pair division
  with ell = shorter slot x handled (P(x')>=P(x) via R4 with a=2); (4) propagation exceptional count 10n-1 not 20n;
  (5) PHASE-PROOF §10 arithmetic slip N_it <= 23n^2Z+n (true: 22n(n+1)Z+n, Lean outerFuel agrees) - harmless;
  (6) no defined phase count in Lean: Phi := #evaluations of Ctx.phase = #calls + #resets.
- Status message sent to main; STOP until Phase 2 decision.

# LPB3 (Phase 2, Lean; started 2026-12-13)

## Goal
Lean for LPB-PROOF §9: `descendPhCnt`, headline `descendPh_phases_le`, `descendPhL` + `descendPhL_eq` + every-input
bounds. Files `lean/QuiverMutation/SimpleDesc/PhaseLin*.lean`, headlines in `PhaseLinCheckAxioms.lean`.
Order: count/limit defs; then risky pieces early (pre-flip end predicate, Lemma 2.3); then R3/R4 wiring, deficit,
groups, propagation, assembly.

## Current state
- Read COMMON.md, LPB journal, LPB-PROOF.md (all). Next: inspect PhaseRule.lean (descendPh, callLoop, phase).

## Log
- PhaseLinCount.lean DONE (builds): `Ctx.callCnt`, `stepCnt`, `loopCnt`, `descendPhCnt`; limited run
  `Ctx.callLoopL`/`stepPhL`/`loopPhL`/`descendPhLRun` (returns result and #phase evaluations), `descendPhL`;
  `descendPhLRun_eq` (= if cnt ≤ N then (descendPh, cnt) else (.rejected, N)), `descendPhL_cnt_le`, `descendPhL_eq`.
- Next: Lemma 2.3 (endpoint lemma) in PhaseLinEnd.lean. Inspect Affine.AffData, AffClass.affB_bound.
- Lemma 2.3 design (PhaseLinEnd.lean, generic Fintype ι, over ℚ, no sqrt): `diff_anti`/`unimodal` (concave ℤ-seq,
  argmax p, monotone halves, flat edges at max); `sos` (2Q = Σ_ab (−A_ab)δ_aδ_b(r_a−r_b)²); `path_le` (2Σ_path F ≤ ΣΣF,
  two disjoint injective images); `edge_bound` (x ≤ c/μ + μψ/4 per edge: flat via integrality, nonflat via
  x² ≤ cψ ≤ B²); `final_arith`; core `endpoint_core` on a path u:ℕ→ι (u m = j with t_j ≤ 3 ⇒ t(u 0) ≤ 31);
  wrapper from AffData: CutConn univ (proper ⇒ connected), `exists_tree` (Graph.lean), path u k = par^[k] i.
- PhaseLinEnd.lean DONE (builds, ~400 lines): `endpoint_bound` (Lemma 2.3: AffData A δ, δ ≤ 6, Q A t t ≤ 6,
  t j ≤ 3 ⇒ t i ≤ 31; t ≥ 0 NOT needed), via `endpoint_path`, `unimodal`, `sos`, `path_le`, `edge_bound`,
  `final_arith`, `cutConn_of_affData`, BFS tree from `exists_tree`.
- Next: strengthened end predicate (PhaseLinFlip.lean). Design: instance family indexed by phase start W*:
  P W₀ A W := TP c W₀ A W ∧ Legal U Mt c.y W ∧ W* ≤ W₀; R := TR ∧ Legal W ∧ W* ≤ W₀;
  Q W ε := QC c W ε ∧ ∃ W₀ A Wp, W* ≤ W₀ ∧ TP c W₀ A Wp ∧ Legal Wp ∧ Wp ≤ W ∧ (ε = -1 → Flip c Wp W),
  Flip c Wp W := pr c.E (ev y - Wp) (ev y - W) ≤ -2 ∧ 2(-ht W) < ht Wp. Flip lemmas: simple firing (discriminant),
  fold (Lemma 2.4b via endpoint_bound), fallback (h(z) ≤ ... < h(Y)/4 + a ≥ 2). Then own call trace lemma.
- PhaseLinFlip.lean DONE (builds): `Flip c Wp W` (Σ_l (e_y−W)_l p_l(Wp) ≤ −2 ∧ 2(−ht W) < ht Wp), `fire_flip`
  (VP + simple firing ending negative ⇒ Flip), `aff_flip` (VP + GI + affOp = .stop W' ε ⇒ W ≤ W' ∧ (ε=−1 ⇒ Flip);
  fold via endpoint_bound, fallback via a ≥ 2 + discriminant), helpers `chk_stop`, `sum_sub_pair`, `pair_symm'`,
  `self_pair`. Lemma 2.3/2.4 milestone reached.
- Next: PhaseLinTrace.lean: combined ElemT instance (LP/LR/LQ indexed by phase start Ws) + call trace lemma.
