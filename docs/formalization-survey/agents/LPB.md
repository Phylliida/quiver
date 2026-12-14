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
