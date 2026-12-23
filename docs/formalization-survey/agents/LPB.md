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
- PhaseLinTrace.lean DONE (builds): `LP`/`LR`/`LQ` predicates (LQ = QC ∧ ∃ W₀ A Wp, Ws ≤ W₀, TP c W₀ A Wp, Legal Wp,
  Wp ≤ W, ε=−1 → Flip c Wp W), `elemT_lin` (ElemT instance; needs hU hV hF hc, 96n² < F.corr), `CallTrace` (resets with
  exact phase outcomes, TR, legal), `call_trace_ok` (N < k, stop phase, LQ, callCnt = N+1), `call_trace_oof`
  (k resets, callCnt = k). DECISION: headline will assume inner fuels `FuelOK F n ∧ 96n² < F.corr` (any F.phases,
  any outer fuel); arbitrary inner fuels would need a POk version of TP and AffData from GrowOK only (aff_flip uses
  GI.below/stab via affine_marks). State this in the report.
- Next: R3/R4 wiring (PhaseLinRoot.lean): Lin28.pe_bound, imaginary_direction_wired through Valid.
- PhaseLinRoot.lean DONE (builds): `posSys_std`, `pe_std`, `imag_std` (standard coords), transport `vback`,
  `vroot`, `vbil`, `zK_mulVec`; `valid_pe` (R3: bil ρ b * h(ρ) < h(b), b = Lin28.zK K v σ), `valid_imag` (R4, real μ),
  `valid_imag_int` (P(y) ≤ 0 → P(y) ≤ P(x); P(y) > 0 → P(x) > 0; (y,x) = 2 → P(y) ≤ P(x)). Names are plain
  (dot-notation `Valid.*` impossible from the Phase namespace).
- Next: PhaseLinDeficit.lean local lemmas: `score_add` (general score step), `tall_ghost` (P(u) < 2310 for u with
  h(u) ≥ max_K h), elementary V step, Lemma 3.1. Then HANDOFF with run-level architecture.
- PhaseLinDeficit.lean DONE (builds): `score_add` (C6 general), `V_step`, `G_bil` (c.G a b = bil col col),
  `h_col`, `score_eq` (score = bil (Mt(e_y−W)) (zK K v (col Mt))), `tall_ghost` (P(u) < 2310 if h(u) ≥ max_K h),
  `reset_deficit` (Lemma 3.1: 0 < 4620 − score W ≤ 9240·T_j), `keep_deficit` (V(Y_b) + h(Y_b)Σ_K(Wb−Wa) ≤ V(Y_a)
  for Wa ≤ Wb on S, h_b ≥ 0, P_a ≤ 4620), `flip_deficit` (Flip + ht W < 0 + z real root ⇒ V(z) ≤ V(Y_p);
  V(z) = (−ht W)(4620 + score W)). All in `PhaseLinCheckAxioms.lean`: only propext/choice/Quot.sound.

## HANDOFF (LPB3 → successor), 2026-12-13
Done files (all build, no sorry): PhaseLinCount (count + limited run, ~200 l), PhaseLinEnd (Lemma 2.3, ~400 l),
PhaseLinFlip (Lemma 2.4, ~330 l), PhaseLinTrace (ElemT instance with pre-flip end predicate + call traces, ~200 l),
PhaseLinRoot (R3/R4 wiring, ~170 l), PhaseLinDeficit (local deficit facts, ~280 l), PhaseLinCheckAxioms.
Build: `lake build QuiverMutation.SimpleDesc.PhaseLinCheckAxioms`.
Fuel decision: headline under `FuelOK F n ∧ 96n² < F.corr` (any F.phases, any outer fuel).

Remaining (LPB-PROOF §9 pieces 3–6 + run model). Proposed Lean architecture:
1. PhaseLinRun.lean — run model. Iterate `stepPh` from the normalized start (finv_init): define
   `st F : ℕ → Mat n × Vec n` (stay constant after a non-`.next` step) and ghost `Mt τ` (Mt(τ+1) = Mt τ * M τ);
   FInv at every τ (stepPh_frame), heights positive and nonincreasing per slot, `#next ≤ 22n(n+1)Z+n`
   (Phi_step). Lemma `loopCnt_eq_sum`: loopCnt F fuel E0 h0 = Σ_{τ < T'} stepCnt (st τ) with T' ≤ min(fuel, #next+1).
   For a call iteration τ (target y, ctx c_τ): choose (Classical.choose) N_τ, Ws_τ, As_τ from call_trace_ok/oof
   (start TP: `tp_start`, `legal_zero`); stepCnt = N_τ + [ok] ≤ N_τ + 1. So Φ ≤ #calls + Σ_τ N_τ.
   Column facts: new column after a call = Mt_τ(ε(e_y − W)) (colOp); other columns unchanged; close-pair moves
   (pairing 1: y ↦ y − x; pairing 2: pdivMat). Need z real root at flips: column of the next frame (FInv.mv.root).
2. Resets R = (τ, φ), φ < N_τ: connected witness K_R ⊆ As_τ φ (reset_witness + restrict to a connected
   component: needs a small lemma "a G-component of a witness is a witness", since G_il = 0 across components),
   label j_R = argmax of T on K_R, u_R = ht(Ws_τ(φ+1))·T_j (≥ 1). Ghost b_R = zK K_R v_R (col Mt_τ).
   V_R(u) := (h₀⬝u)(4620 − bil u b_R) on ghost vectors; in-call values via score_eq/ht_eq.
3. Deficit along outer time (Lemma 4.3/4.4): failure f(R) (Def 4.1), survival (Lemma 4.2: col Mt_τ a = col
   Mt_{τ_R} a and 2h_a ≤ h_ℓ for a ∈ K, τ_R ≤ τ ≤ f(R) ⇒ K ⊆ S_τ, b_R = zK K v (col Mt_τ), score in ctx τ is P_R).
   Per outer step τ ∈ (τ_R, f(R)): call on ℓ: chain keep_deficit over phases (decrement ≥ u_{R'} for resets with
   label j: use T'_j ≤ Σ_K T'), final phase via LQ (unflipped: keep_deficit to final W; flipped: keep_deficit to
   Wp then flip_deficit); other-slot writes: no change; close pair with ℓ = y or ℓ = x: Lemma 4.3 steps 4–5
   (F3 gives P(x) ≤ 0; pairing 2 uses valid_imag_int third part with (y,x) = 2). Positivity: tall_ghost at
   times ≤ f(R). Payment (Lemma 4.4): telescoping sum ⇒ Σ_{R'} u_{R'} < V_R(Y_R) ≤ 9240 u_R (reset_deficit).
4. Groups/anchors/overlap (§5): copy LinN.GroupsN arguments (Resets.overlap_le, sum_dG, sum_lamG, sum_segs) with
   the failure predicate of Def 4.1 and several resets per outer time; causal chain via LinN.causal_chain_N with
   CausalHypN on outer writes (pair division = Comp step, comp_drop: 4h_x'h_y' ≤ h(t)² < h_x h_y).
   Use integer logs (Nat.log 2 / bin22-style) instead of real log₂ where possible.
5. Segments + aggregate propagation (§6): Coef via cumulative subtraction of slot ℓ's calls (sum of Ws), (C2)=TP.p2,
   (C3)=p3_all-type (TP.p3 + p_mono for labels outside A).
6. Dyadic count (§7, ≤ 18480 per (group,label,scale)) and totals; headline + descendPhL corollary with
   N = 2^25 n³ Z.
Estimated remaining: 3000–4500 lines.
- PhaseLinCall.lean DONE (builds): `Vt c K v W := ht W·(4620 − score W)`; `trace_big`, `trace_supp`,
  `trace_tall` (every phase boundary of a call is tall: score < 2310), `trace_deficit` (Vt(Ws φ₁) +
  Σ_{φ∈Ico φ₀ φ₁} ht(Ws(φ+1))·Σ_K(Ws(φ+1)−Ws φ) ≤ Vt(Ws φ₀): in-call payments of Lemma 4.4), `end_deficit`
  (written column ε(e_y−W): ε·ht W·(4620 − ε·score W) ≤ Vt(Ws N), needs z real root when ε = −1),
  `witness_sub`, `witness_comp` (component of a witness is a witness, (C5)).
- HANDOFF addendum: items 2 (witness connectivity) and the in-call half of item 3 are now done; for the payment
  T'_j ≤ Σ_K T' and u_{R'} = ht(Y_{R'})·T'_j ≤ ht(Ws(φ+1))·Σ_K(Ws(φ+1)−Ws φ). Remaining in item 3: outer-step
  monotonicity (other-slot writes, close pairs with ℓ = y or x), survival (Lemma 4.2), telescoping over τ.
  Distance ≤ 9 inside a connected witness (Lemma 6.7): see PhaseGen `mem_comp_path`.

# LPB4 (successor of LPB3, Lean; started 2026-12-13)

## Goal
Headline `descendPh_phases_le` (Valid, unit diag, |h₀| < 2^Z, 1 ≤ Z, FuelOK F n, 96n² < F.corr ⇒
descendPhCnt F U h₀ fuel ≤ 2^25 n³ Z) + corollary descendPhL (N := 2^25 n³ Z) = descendPh on valid inputs.
Items (1) run model, (2) per-reset data, (3) outer-time deficit, (4) groups/anchors/overlap, (5) segments +
aggregate propagation, (6) dyadic count, totals, headline.

## Current state
- Read COMMON.md, LPB journal (all), LPB-PROOF.md (all). Next: inspect PhaseRule (stepPh/loopPh), PhaseLinCount,
  PhaseLinTrace/Call statements, PhaseOuter (FInv, stepPh_frame, Phi_step).

## Log
- Coordinator note (LEVICT): tracking range must end just BEFORE the stopping operation of the failing call f(R)
  (tallness can fail after it). My design only uses phase boundaries Ws_σ(φ), φ ≤ N_σ, inside call f(R), and
  end_deficit only for calls σ < f(R) — consistent with the note.
- Design item 1 (PhaseLinRun.lean): `OSt` (E,h,Mt), `ostep`, `traj F s τ`, `alive τ := ∀ σ<τ, step σ = next`;
  `loopCnt_eq_sum` (= Σ_{τ<fuel, alive} stepCnt); alive τ ⇒ τ + Phi(traj τ) ≤ Phi₀ (so τ ≤ Phi₀).
  Per call: deterministic sequences `Ctx.wsq`/`Ctx.asq` (iterate phase), `Ctx.nres` (= callCnt − [ok]);
  CallTrace for wsq by uniqueness from call_trace_ok/oof. Payment plan (item 3): D_R(τ) = V_R(col Mt_τ ℓ),
  induction over τ ∈ (τ_R, f(R)] with claim B (in-call, trace_deficit), end_deficit for σ < f(R), claim C (other writes).
- PhaseLinRun.lean part 1 DONE (builds): OSt/ostep/traj/IsNext/Alive, `loopCnt_eq_sum`, `alive_frame`
  (FInv + τ + Phi(τ) ≤ Phi(0)), `Ctx.wsq/asq/nres`, `CallTrace.eq_wsq/to_wsq`, `call_spec`.
- Design decisions: `RunOK U h₀ P F s` bundles hU hV corr fuel FInv(s). traj is defined for all τ and frozen after
  the end, so FInv/heights hold for all τ; failures only at real writes. Count the FULL run (alive times ≤ Phi₀),
  fuel-cut prefix ≤ it. `[NeZero n]` at run level (n = 0 trivial: choosePair = none). Per-reset witness data passed
  as a function `wit` with a hypothesis (choice only in final assembly). Groups indexed by listed call times t.

## HANDOFF (LPB4, paused for harness restart, 2026-12-13)
- State: PhaseLinRun.lean (~215 lines) BUILDS (`lake build QuiverMutation.SimpleDesc.PhaseLinRun`), no sorry.
  Contents: `OSt`, `ostep`, `traj`, `IsNext`, `Alive`, `traj_succ'`, `alive_succ/mono/zero`, `loopCnt_eq_sum`
  (loopCnt F fuel s.E s.h = Σ_{τ<fuel} if Alive then stepCnt(traj τ) else 0), `ostep_frame`, `alive_frame`
  (Alive τ ⇒ FInv(traj τ) ∧ τ + Phi(traj τ) ≤ Phi s), `Ctx.wsq/asq/nres`, `CallTrace.eq_wsq/to_wsq`, `call_spec`
  (CallTrace along wsq with N = nres, callCnt ≤ nres+1, ok ⇒ phase(wsq nres) = .stop W ε ∧ LQ).
  Not yet imported by PhaseLinCheckAxioms (add import when headlines exist).
- Next steps (in order): (a) in PhaseLinRun: `RunOK` structure (hU hV corr fuel FInv s), FInv/height-mono for ALL τ
  (traj frozen after end), `ctxAt` (y from choosePair, default 0 under [NeZero n]), `CallAt τ`, reset Finset
  `Rs := (range B ×ˢ range F.phases).filter (CallAt R.1 ∧ R.2 < nres)`, B = Phi₀+1, and
  `descendPhCnt ≤ B + #Rs` (stepCnt ≤ [CallAt](1+nres)); B ≤ 22n(n+1)Z+n+1 as in descendPh_terminates.
  (b) PhaseLinPay.lean: witness data function `wit` + WitOK (K ⊆ As φ, connected comp, card ≤ 10, Witness SG 231,
  label j argmax of T on K), FailA ℓ a σ := col_a changes at σ ∨ h_ℓ(σ+1) < 2h_a(σ+1); payment via D_R(τ) =
  V_R(col Mt_τ ℓ) induction over τ ∈ (τ_R, f(R)] (claims B/C in journal Log above), close-pair steps 4–5.
  (c) groups by ref time (indexed by listed call t), overlap via anchors, causal chain, segments, propagation, count.
- (LPB4 resumed after restart) Item 1 DONE: PhaseLinRun.lean builds: `Ctx.callCnt_le`, `nres_le`, `RunOK`,
  `RunOK.finv/hmono/hanti/alive_le`, `ostep_of_not`, `ctxAt`, `CallAt`, `Rs F s B`, `stepCnt_le`, `card_Rs`,
  **`loopCnt_le_Rs`**: loopCnt F fuel s.E s.h ≤ (Phi s + 1) + #(Rs F s (Phi s + 1)).
- Item 3 plan detail: all tallness via `tall_ghost` at the RESET context c_{τ_R} (b_R = zK K v (col Mt_{τR})),
  u = any real root of height ≥ max_K h_{τR}; witness transfer to later calls via equal columns.
- PhaseLinPay.lean (builds so far): `step_cases`, `col_colOp_mul`, `col_pdiv_mul`, `bil_lin`, `dot_lin`, `Surv`,
  `ResetW` (call, lt, sub, ne, card, wit), `callAt_data`, `ResetW.inS/transfer` (Lemma 4.2), `Vdef`, `bil_zK`,
  `witness_congr`, `pdiv_y_arith`, `bAt`, `h_colAt`, `G_colAt`, `ResetW.tall`, `ResetW.imag` (R4 at reset ctx),
  `ResetW.at_call` (K ⊆ S, witness, Vt = Vdef at later calls on ℓ), `Vdef_lin`, **`ResetW.other_step`** (claim C:
  non-ℓ-call writes don't raise D). Next: call lemmas (B, positivity, end via end_deficit) + telescoping `payment`.
- PhaseLinPay.lean: **`ResetW.payment` DONE** (builds): for 𝓡 of resets (τ,φ) of calls on ℓ, lex-after R, with
  Surv up to τ: Σ payAt F s K τ φ < Vt c₀ K v (Ws₀(φ₀+1)), payAt = ht(Ws(φ+1))·Σ_K ΔW. Also `callAt_next`,
  `ResetW.call_facts`, `sum_call_le`. Item 3 essentially done (Lemma 3.1 link next).
- PhaseLinPay.lean: `amt F s τ φ j` (= ht(Ws(φ+1))·T_j), `reset_basic`, **`ResetW.payment_label`** DONE:
  Σ_{R∈𝓡} amt R j < 9240·amt R₀ j (j ∈ K maximizing T on K; 𝓡 later resets on ℓ with Surv). Items 2–3 DONE.

## LPB4 PLAN for items 4–6 (detailed; follow this)
Global (final assembly): s, hr : RunOK, B = Phi s + 1, Rs = Rs F s B; choice functions K R, v R, lab R with
`ResetW F s R.1 R.2 (K R) (v R)`, K R connected (BFS: closed subsets containing a member are all of K), lab R ∈ K R
maximizing T. ℓ R = (ctxAt F s R.1).y, u R = amt F s R.1 R.2 (lab R) ≥ 1, Surv R τ = Surv F s (ℓ R) (K R) R.1 τ.
(4) Groups: L ℓ = image fst of Rs on ℓ; ref R = max' {t ∈ L (ℓ R) : R.1 ≤ t ∧ Surv R t}; group t = filter (ref = t).
  (G1) R₁ <lex R₂ in group t ⇒ Surv R₁ R₂.1 (payment applies). Dyadic: #{R ∈ group t : lab = j, 2^k ≤ u < 2^(k+1)}
  ≤ 18480 (R₁ = lex-min; payment_label on the rest; holds for ALL resets of the group).
  Failure: Fail R σ := ∃ a ∈ K R, ¬(col_{σ+1} a = col_σ a ∧ 2h_{σ+1} a ≤ h_{σ+1} ℓ); f R = Nat.find (if any);
  anchor R = a failing member at f R (else any member). Overlap: ∀ ℓ τ, #{t ∈ L ℓ : s_t ≤ τ < t} ≤ n−1 via
  t ↦ anchor(first reset of group t) injective into univ.erase ℓ (proof LPB-PROOF Lemma 5.4).
  Anchor ratio (Lemma 5.6) via LinN.causal_chain_N (real logs; heightPot with hmin = 1): CausalHypN on outer
  writes in [t, f R + 1]: pos/mono from FInv/hmono; partner per step_cases; Comp = pair division, comp_drop.
  Use REAL logs (Real.logb 2) for D_t, λ_t, A(τ) = Σ_k logb 2 h_k(τ); integer-log conversions cost too much.
(5) Segments: ℓ-drop at σ: col_{σ+1} ℓ ≠ col_σ ℓ ∧ 32 h_{σ+1} ℓ ≤ 31 h_σ ℓ (each lowers bin22(h ℓ); < 22nZ total).
  Drop lemma: a write changing col ℓ that is not an ℓ-drop is a call on ℓ with ε = 1, exhausted (QC third case).
  Segment key κ(R) = #{σ ∈ [s_t, R.1) : ℓ-drop}; segments = fibers of κ in a group; #segments ≤ 1 + #drops in
  [s_t, t). Moments m = (σ, φ) of calls on ℓ; cum(σ) = Σ_{σ'<σ, call on ℓ, next} wend σ'; mom = cum + Ws(φ);
  Coef_i[a,b] = mom(end R_b)_i − mom(start R_a)_i. WINDOW LEMMA: Λ u = u ⬝ᵥ z; drop-free [τ₁,τ₂], m₁ ≤ m₂:
  Λ(ξ m₁) − Λ(ξ m₂) = Σ_σ Σ_k Δ_σ k · Λ(col_σ k) (Δ ≥ 0 on S_σ, Σ_σ Δ_σ = Δmom); hence with weights w
  independent of σ: (∀σ, ∀k ∈ S_σ, Λ(col_σ k) ≤ w k) ⇒ diff ≤ Σ_k w k Δmom_k (and ≥ version). Uses: heights
  (z = h₀; anchor depth 0: Coef_α h_α < H_{R_a}), pairing (z = S col_i: split at m_b; G(i,i)=2, ≤0 on S, ≤−1 for j).
  Ranks: rk R = #{R' in segment : R' > R}; Qualify(i,d,R) := rk R ≥ d ∧ i ∈ K R ∧ Coef_i[R, mem_d] ≤ 5^d M;
  marked R := ∃ (i,d), Qualify ∧ no earlier qualifying member; regular := ¬marked ∧ rk ≥ 9 ⇒ T^R_k ≤ 5^9 M ∀k∈K R
  (BFS distance ≤ 9 from anchor; Lemma 6.6 propagation uses C2 = TP.p2 at end R_a, C3 at start of mem_d:
  TP.p3 if i ∈ A else p ≤ 0 by posList ⊆ A). Exceptional per segment ≤ 10(n−1)+9.
(6) Scales: regular R ∈ group t: (31/32)h_ℓ(t) < u < 5^9 M_t h_ℓ(s_t); #scales ≤ log₂(5^9·64/31) + log₂M_t + D_t
  + 1 < 23 + log₂M_t + D_t. M_t = 2^(D_t+1+2λ_t) (non-last) or H₀. Sums: Σ D_t ≤ (n−1)·n·Z (overlap), Σ λ_t ≤ n·nZ
  (disjoint windows [t,u_t)), g ≤ #calls ≤ B ≤ 45n²Z. Total ≤ 20,051,515 n³Z < 2^25 n³Z (slack ×1.67: can be crude).
- PhaseLinSeg.lean (builds): `Ctx.wend`, `CallW`, `LDrop`, `ws_facts`, `wend_facts`, **`write_l`** (drop lemma:
  call on ℓ writing ε•Mt(e_ℓ−wend) [ε=−1 ⇒ ℓ-drop] | col ℓ unchanged | ℓ-drop). Next: cum/mom/NoDrop, col_window,
  window_le (window_ge via z ↦ −z).
- PhaseLinSeg.lean DONE so far (builds): `mulVec_dot`, `comb_le`, `cum`, `mom`, `NoDrop`, `xi`, `cum_sub`,
  `col_window`, `xi_dot`, **`window_le`/`window_ge`** (weights w on S at calls on ℓ in [τ₁,τ₂]; moments lex-ordered;
  needs CallAt+y=ℓ at both ends), `drops_le` (#ℓ-drops in range τ + bin22 h_ℓ(τ) ≤ bin22 h_ℓ(0)).
- Next: PhaseLinGroups.lean: `WData` (K v j : ℕ×ℕ → …) + `WOK` (ResetW, j ∈ K, j max of T, K connected wrt
  (ctxAt R.1).G ≠ 0), lslot, SurvR, Lst ℓ (image fst), ref R = sup of {t ∈ Lst : R.1 ≤ t ∧ SurvR R t},
  Grp t; key R = R.1*(F.phases+1)+R.2 for lex-min; dyadic ≤ 18480; Fail/anchor (Nat.find); overlap ≤ n−1;
  generic overlap-sum lemma Σ_t Σ_{τ∈[s_t,t)} f τ ≤ (n−1) Σ_{τ<B} f τ (f ≥ 0, real).
- PhaseLinGroups.lean DONE so far (builds): `WData`, `Tot`, `lslot`, `WOK`, `SurvR`, `Lst`, `ref`, `Grp`, `amtR`,
  `key`, `mem_Rs`, `key_lt/inj`, `lst_spec`, `ref_spec`, `le_ref`, `grp_spec`, **`dyadic_le`** (≤ 18480),
  `FailA`, `survR_iff`, `anchor`, `anchor_mem`, `anchor_fail`, `first`, `first_spec`, **`overlap_le`** (≤ n−1),
  **`overlap_sum`** (Σ_t Σ_{τ∈[s_t,t)} f ≤ (n−1) Σ_{τ<B} f, f ≥ 0 real).
- Next: PhaseLinCausal.lean: A τ = Σ_k logb 2 h_k(τ); CausalHypN instance (g τ k = col Mt_τ k, ht = h₀⬝·,
  Pos = 0 < bil, Comp τ = pdiv step); `anchor_causal`: t call on ℓ, 2h_a ≤ h_ℓ at t, col a changes at σ ≥ t ⇒
  logb 2 (h_ℓ(t)/h_a(t)) ≤ 1 + 2(A t − A(σ+1)). Then M_t: non-last 2^(D_t+1+2λ_t) (λ_t = A t − A u_t, u_t next
  listed), last 2^Z; case (i) unchanged col & 2h_a > h_ℓ: ≤ 1 + λ_t directly.
- PhaseLinCausal.lean DONE (builds): `CompAt`, `Apot` (Σ_k logb 2 h_k(τ)), **`causal_hyp`** (LinN.CausalHypN for
  ghost columns on any window), **`anchor_causal`** (CallAt t, 2h_a ≤ h_ℓ at t, col a changes at σ ≥ t ⇒
  logb 2 (h_ℓ(t)/h_a(t)) ≤ 1 + 2(Apot t − Apot(σ+1))).
- Next (item 4 rest): PhaseLinRatio.lean: next listed time u_t; for R ∈ Grp t (t not last on ℓ):
  logb 2 (h_ℓ(t)/h_{anchor R}(R.1)) ≤ 1 + 2(Apot t − Apot u_t) [anchor_fail gives σ ∈ [t,u_t); case unchanged
  col: 2h_a(σ+1) > h_ℓ(σ+1) ⇒ ≤ 1 + (Apot t − Apot(σ+1)) using per-slot log monotonicity]; Apot antitone;
  Σ_{t non-last on ℓ} (Apot t − Apot u_t) ≤ Apot 0 − Apot B ≤ Apot 0 (windows disjoint, Apot ≥ 0).
- Propagation design (PhaseLinProp.lean): kap t R = #ℓ-drops in [s_t, R.1); Seg t c = Grp t filter (kap = c);
  rk R = #{R' ∈ own segment : key R < key R'}; Coef ℓ R R' i = (mom R'.1 (R'.2+1) − mom R.1 R.2) i;
  Qual M i dd R := i ∈ K R ∧ ∃ R' ∈ seg, rk R' = dd ∧ key R ≤ key R' ∧ Coef_i ≤ 5^dd M (real);
  Lemma A (depth0, via window_ge z = h₀, w = h_α·e_α): R ≤ R' in seg ⇒ Coef_{anchor R}(R,R') < M given
  hM : h_{s_t}(ℓ) ≤ M·h_{R.1}(anchor R). Lemma B via window_le twice (z = (U+Uᵀ)col_i; w = 2e_i, then 2e_i − e_j),
  C2 at end R_a (TP.p2), C3 at start R' (TP.p3 or posList ⊆ A). Lemma C: BFS sets Q_d grow via WOK.conn.
- PhaseLinProp.lean (builds): `kap`, `Seg`, `Coef`, `seg_nodrop`, `mom_mono`, **`depth0`** (Lemma 6.5).
  NOTE: exact decomposition Coef_i(Ra,R') = T_i + Δmom_i(end Ra, start R') + T'_i gives propagation factor 2
  (Coef_j(Rb,R'') ≤ 2·Coef_i(Ra,R') − 1), not 5: use thresholds 2^d·M (strengthening of LPB-PROOF Lemma 6.6).
  Next: `propagate` (Lemma 6.6), then BFS (Lemma 6.7) and exceptional count (Lemma 6.8).

## HANDOFF (LPB4, paused by user, 2026-12-13)
State: all files below BUILD, no sorry (`lake build QuiverMutation.SimpleDesc.PhaseLinProp
QuiverMutation.SimpleDesc.PhaseLinCausal`). Import chain: PhaseLinRun → PhaseLinPay → PhaseLinSeg → PhaseLinGroups →
{PhaseLinCausal, PhaseLinProp}. PhaseLinCheckAxioms not yet updated (add imports + #print axioms when headlines exist).
Files: PhaseLinRun 366 l (items 1), PhaseLinPay 614 l (items 2–3, payment_label), PhaseLinSeg 389 l (write_l,
window_le/ge, drops_le), PhaseLinGroups 311 l (ref/Grp, dyadic_le, anchor, overlap_le, overlap_sum),
PhaseLinCausal 178 l (causal_hyp, anchor_causal), PhaseLinProp 160 l (kap, Seg, Coef, seg_nodrop, mom_mono, depth0).
Half-done: `propagate` (Lemma 6.6) was being written — NOT in the file. Design (verified on paper): moments
m₁ = (Ra.1, Ra.2+1), m_b = (Rb.1, Rb.2), m₂ = (R'.1, R'.2); z = (U+Uᵀ)*ᵥ col_{Ra.1} i; xi⬝z = p_i via
bil_comm + p_eq (helper xi_dot_p); window_le on [m₁,m_b] with w = 2e_i and on [m_b,m₂] with w = 2e_i − e_j
(G_σ(j,i) = G_{Rb.1}(j,i) ≤ −1 by equal columns); C2 = TP.p2 at end Ra (i ∈ asq ⊇ K); C3 at start R' (TP.p3 if
i ∈ A, else p ≤ 0 via posList ⊆ A = TR.2.2.1); Coef_i(Ra,R') = T_i + Δmom_i(m₁,m₂) + T'_i (mom_mono) ⇒
Coef_j(Rb,R'') ≤ Δmom_j(m_b,m₂) ≤ 2·Coef_i(Ra,R') − 1. WARNING: python heredoc with names like h''' breaks
r'''…''' strings — write such Lean with the Write tool or avoid triple primes.
Remaining after propagate: (a) BFS Lemma 6.7 (Q_d sets grow via WOK.conn; unmarked ⇒ earlier qualifier) and
Lemma 6.8 count ((n−1)·10 marked + 9 low-rank per segment; #segments ≤ 1 + #ℓ-drops in [s_t,t)); (b) M_t
(PhaseLinRatio: non-last 2^(D_t+1+2λ_t) via anchor_fail + anchor_causal / unchanged-column case; last 2^Z) and
λ/D sums (overlap_sum, disjoint next-windows, Apot 0 ≤ nZ); (c) scale count per group (≤ log₂(2^9·64/31) + 1 +
log₂M_t + D_t), totals, `descendPh_phases_le` via loopCnt_le_Rs + choice of WData (reset_witness + witness_comp,
label = argmax), descendPhL corollary via descendPhL_eq. Estimated 1200–1800 more lines.

# LPB5 (successor of LPB4, started 2026-12-23)

## Goal
Finish LPB4: `propagate` (Lemma 6.6), BFS Lemma 6.7, count Lemma 6.8, PhaseLinRatio (M_t), λ/D sums, scale count
per group, totals, headline `descendPh_phases_le` (Valid, unit diag, |h₀| < 2^Z, 1 ≤ Z, FuelOK F n, 96n² < F.corr ⇒
descendPhCnt F U h₀ fuel ≤ 2^25 n³ Z) + descendPhL corollary (N = 2^25 n³ Z), in PhaseLinCheckAxioms with #print axioms.

## Current state
- 2026-12-23: **DONE.** Headlines `descendPh_phases_le` and `descendPhL_valid` proved (PhaseLinTotal.lean), checked in
  PhaseLinCheckAxioms.lean: only [propext, Classical.choice, Quot.sound]. No sorry/admit/native_decide/axiom in
  PhaseLin*.lean. Build: `lake build QuiverMutation.SimpleDesc.PhaseLinCheckAxioms` (succeeds).
  New files: PhaseLinBfs (432 l), PhaseLinRatio (274 l), PhaseLinTotal (496 l); PhaseLinCheckAxioms updated (55 l).
  All PhaseLin*.lean: 4983 lines.
  Statement hypotheses: Valid U h₀ P, ∀ i, U i i = 1, ∀ j, |h₀ j| < 2^Z, 1 ≤ Z, FuelOK F n, 96 n² < F.corr; any
  F.phases, any outer fuel (LPB3 fuel decision). Proved constant: Φ ≤ 11,125,686 n³Z (< 2^25 n³Z), thanks to the
  factor-2 propagation (thresholds 2^d M instead of 5^d M).

## Plan (LPB5)
Files: PhaseLinBfs.lean (imports PhaseLinProp): `propagate`, `Qual`, `rk`, marked/regular, BFS, per-segment count.
PhaseLinRatio.lean (imports Causal+Groups): `nxt` (u_t), `lam`, `Dlog`, `mu`, `anchor_ratio`, sums.
PhaseLinTotal.lean (imports Bfs+Ratio): scale count per group, totals, `descendPh_phases_le`, `descendPhL_valid`.
Design decisions:
- propagate (factor 2): members Ra,Rb,Rp,Rq of one segment, key Ra < key Rb ≤ key Rq, key Rp < key Rq, i ∈ K Ra,
  j ∈ K Rb, i ≠ j, G_{Rb.1} i j ≠ 0 ⇒ Coef_j(Rb,Rp) ≤ 2·Coef_i(Ra,Rq) − 1.
- Qual M i d R := i ∈ K R ∧ ∀ R' ∈ seg, key R ≤ key R' → d ≤ rk R' → Coef_i(R,R') < 2^d M  (∀-form avoids
  "member of rank d"; propagation uses Rq := next member after Rp, rk Rq = rk Rp − 1).
- marked R := ∃ i, ∃ d < 10, Qual i d R ∧ no earlier member of seg qualifies for (i,d). Regular: rk ≥ 9, unmarked ⇒
  ∀ k ∈ K R, Tot R k < 2^9 M (BFS sets Q_d = {k ∈ K : ∃ d' ≤ d, Qual k d' R}, Q_d = K ∨ |Q_d| ≥ d+1 via WOK.conn).
- Scales with real logs: x_t = logb h_ℓ(t) − 2 < k < y_t = 9 + μ_t + logb h_ℓ(s_t); #k ≤ y−x+1.
  μ_t = D_t + 1 + 2λ_t (non-last), Z (last); D_t = logb h_ℓ(s_t) − logb h_ℓ(t).
- Arithmetic slack is large (estimate ~1.2e7 n³Z vs 2^25), be crude.

## Log
- PhaseLinBfs.lean: **`propagate` DONE** (builds): helpers `xi_p` (xi⬝(U+Uᵀ)col_i = p_i), `col_G`, `G_self`, `tot_eq`.
  Next in same file: `rk`, `Qual`, `Marked`, `rk_lt`, `next_mem`, `qual_prop`, `qual0`, `regular_bound` (BFS),
  `grp_card` (#Grp t ≤ (Dd t+1)(10(n−1)+9) + #{R ∈ Grp t : ∀ k ∈ K R, Tot R k < 2^9 M}).
- PhaseLinBfs.lean DONE (431 l, builds): `rk`, `Qual`, `Marked`, `Dd` (#ℓ-drops in [s_t,t)), `rk_lt/inj`, `next_mem`,
  `low_rank_card`, `qual_prop`, `qual0`, **`regular_bound`** (Lemma 6.7), `marked_card` (≤ 10(n−1)), **`grp_card`**:
  hM (∀ R ∈ Grp t, h_ℓ(s_t) ≤ M h_{R.1}(anchor R)) ⇒ #Grp t ≤ (Dd t+1)(10(n−1)+9) + #{R ∈ Grp t : ∀ k ∈ K R, Tot R k < 2^9 M}.
  Next: PhaseLinRatio.lean (nxt, lam, Dl, mu, anchor_ratio, Apot facts, sums).
- PhaseLinRatio.lean DONE (274 l, builds first try): `later`, `nxt`, `lam`, `Dl`, `mu` (Z for last), `nxt_spec`,
  `first_le`, `logb_h_nonneg/anti`, `apot_anti/nonneg`, `slot_le_apot`, `lam/Dl/mu_nonneg`, **`anchor_ratio`**
  (h_ℓ(s_t) ≤ 2^μ_t h_{R.1}(anchor R), needs hZ : ∀ k, h_k(0) < 2^Z), `logb_h0_le`, `apot_le` (≤ nZ), `sum_Dl`
  (≤ (n−1) logb h_ℓ(0)), `sum_lam` (any T ⊆ Lst ℓ: ≤ Apot 0), `last_card` (≤ 1 per ℓ).
  Next: PhaseLinTotal.lean: good_card (scales), grp_total, card_Rs_grp, per-ℓ sums, totals, headline.
  Final arithmetic plan: #Rs ≤ 240250·N·G + 294140 N³Z with G ≤ B ≤ 46N²Z ⇒ Φ ≤ 11,345,686 n³Z < 2^25 n³Z.
- PhaseLinTotal.lean design: `comp_conn` (closed nonempty subset of comp c.G K₀ a is all of it; via mem_comp_path +
  iterate induction), `exists_wdata` (reset_witness + witness_sub to comp c.G K₀ a, label argmax Tot), `good_card`
  (scales k = Nat.log 2 u ∈ Ico ⌈logb a − 2⌉₊ ⌈9+μ+logb b⌉₊, ≤ 18480(n−1)(12+μ+Dl)), `grp_total`, `card_Rs_grp`
  (fiberwise by ref), per-ℓ sums, headline.
- PhaseLinTotal.lean part 1 DONE (builds): `logb_two_pow/rpow`, `comp_conn`, **`exists_wdata`**, **`good_card`**.
  Next (part 2): `grp_total`, `sum_split` (Σ_{t<B} = Σ_ℓ Σ_{t∈Tℓ}), `card_Rs_grp`, `slot_sum`, `rs_bound`, headline.
- PhaseLinTotal.lean DONE (builds): `grp_total`, `sum_split`, `card_Rs_grp`, `slot_sum`, `rs_bound`,
  `loopCnt_zero_dim`, **`descendPh_phases_le`**, **`descendPhL_valid`**. Next: PhaseLinCheckAxioms imports +
  #print axioms, full build, final report.
