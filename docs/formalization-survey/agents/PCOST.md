# PCOST — operation count of the PHASE descent

## Goal (coordinator, 2026-12-23)
Formalize the arithmetic-operation count of the PHASE descent `QuiverMutation.SimpleDesc.Phase.descendPh`
(`lean/QuiverMutation/SimpleDesc/PhaseRule.lean`; paper `docs/adjacent-descent/simple-poly/PHASE-PROOF.md` §11).

Cost model: the unit-cost integer RAM of `lean/QuiverMutation/DecideCost.lean` (read its header): `Costed`, one
unit per integer or rational arithmetic operation or comparison, steps counted by `tick k` next to each computation
(tick method; document the counts in docstrings as DecideCost.lean does). Loops are loops of the monad.

Deliverables (all in new files `lean/QuiverMutation/SimpleDesc/PhaseCost*.lean`, nowhere else):
1. A computable costed version `descendPhC F U h₀ fuel : Costed (Res n)` with
   `(descendPhC F U h₀ fuel).val = descendPh F U h₀ fuel` for **every** input. You may implement a faster
   equivalent algorithm (e.g. components by a breadth-first search instead of `reachStep^[n]`, incremental pairings)
   as long as the value equality is proved.
2. A per-phase cost bound and an outer-iteration cost bound, then the headline, valid on **every** input
   (the fuels are explicit, so no validity hypothesis is needed):
   `(descendPhC (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ C * n ^ 6 * Z ^ 2` for `1 ≤ n`, `1 ≤ Z`, explicit `C`.
   This needs O(n³) operations per phase (with `phase_total_le`: ≤ 520766·n³·Z² phases) plus O(n²)-ish per frame
   write. If the code as written costs more per phase, use a faster equivalent implementation (item 1).
3. Stretch (only after 2 is done): O(n²) per phase via §11's lazy outside pairings and sparse choice, giving
   O(n⁵Z²).
4. Later (the coordinator will tell you when LPB5 has delivered `descendPh_phases_le` / `descendPhL`, the cut-off
   variant with ≤ 2²⁵n³Z phases): a costed `descendPhL` with O(n⁶Z) (or O(n⁵Z)) on every input.

Design so that a later bit-cost version is possible: place each tick next to the actual arithmetic it pays for.
A sibling agent PBITS proves bit-size bounds in `PhaseBits*.lean`; do not edit its files.

## Coordinator decision (2026-12-23, after Log 1)
(a) Do now: item 1 value equality + every-input fuel-based headline C·n⁷·Z² (optimized O(n⁴)/phase). State
    honestly in docstrings that this is the every-input bound for `descendPh` as defined.
(c) Then (instead of a validity-hypothesis headline, which is forbidden): a cut-off variant `descendPhK` with cheap
    local checks derived from valid-input facts that rejects when a check fails (pattern of descendPhL / LEVICT).
    Candidates: per-component firing budget 4|C|²+1 (play_length_sq); Lemma 2.6 degree check (weighted degree ≤ 4);
    forest-with-simple-edges check before a fold (tree solve O(m)); correction budget 96m².
    Prove (i) descendPhK = descendPh on valid inputs (unit diagonal, |h₀|<2^Z, Valid U h₀ P) — reuse PhaseValid,
    PhaseSound, Kinds/KindsAff, PhaseDom, PhaseGrow, LinN.play_length_sq (grep first); (ii) every-input cost
    O(n³)/phase → C·n⁶·Z² (or O(n²)/phase → n⁵Z²).
    BEFORE building (c): write the list of checks and, for each, the existing lemma (or new lemma needed) showing it
    never fires on valid inputs, into this journal.

## Current state (2026-12-23, latest)
ALL OF (a), (c)(i), (c)(ii) AND ITEM 4 (descendPhKL, C·n⁶·Z) DONE; everything builds via
`lake build QuiverMutation.SimpleDesc.PhaseCostCheckAxioms` (imports PhaseCostKMain + PhaseCostBound);
axioms of all headlines: [propext, Classical.choice, Quot.sound]. 17 files PhaseCost*.lean, 3817 lines.
Headlines: descendPhC_val, Ctx.cost_phaseC_le (2130n⁴), descendPhC_cost_le (1.2e9·n⁷Z²) [(a)];
compF_eq; descendPhKC_val, descendPhKLC_val; Ctx.cost_phaseKC_le (800n³); descendPhKC_cost_le (4.2e8·n⁶Z²);
descendPhKLC_cost_le (2.7e10·n⁶Z, N = 2^25n³Z); descendPhK_eq / descendPhK_phaseFuel_eq (unit diagonal ⇒
descendPhK = descendPh); descendPhKL_valid / descendPhKL_phaseFuel_valid (valid ⇒ descendPhKL = descendPh).
Open: stretch O(n²)/phase (n⁵Z) not attempted.

## Earlier state
(a) DONE (2026-12-23), all build, axioms [propext, Classical.choice, Quot.sound]:
- PhaseCostDefs.lean: `descendPhC` etc. (maintained pairing vector in pdSortC/corrLoopC, maintained Gb in
  growLoopC, costed Gaussian elimination `gsolveC`).
- PhaseCostVal.lean: `descendPhC_val : (descendPhC F U h₀ fuel).val = descendPh F U h₀ fuel` (every input).
- PhaseCostBound.lean: `Ctx.cost_phaseC_le : (c.phaseC (phaseFuel n Z) W).cost ≤ 2130 * n ^ 4` (1 ≤ n);
  `descendPhC_cost_le : (descendPhC (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ 1200000000 * n ^ 7 * Z ^ 2`.
- PhaseCostCheckAxioms.lean.
(c) step 1 DONE: PhaseCostComp.lean (frontier search `compF_eq : compF G A j = comp G A j`, `compKC`,
`cost_compKC_le : ≤ 3n²`), builds.
(c) step 2: PhaseCostKRule.lean BUILDS (phaseK with counters `KS` = ⟨fc, fs⟩, `fireK`, `bindK`; generic outer
machinery `callLoopG/stepPhG/loopPhG/descendPhG` and budgeted `callLoopLG/stepPhLG/loopPhLG/descendPhLRunG` for a
phase function `ph`; `descendPhK`, `descendPhKL` (= with LPB phase budget N)). Coordinator's final target (item 4):
descendPhKL = descendPh on valid inputs (via `descendPhL_valid`, PhaseLinTotal, committed af738bba) and every-input
cost O(n³)·N + writes = C·n⁶·Z with N = 2^25 n³ Z.
PhaseCostKDefs.lean (costed K functions + costed generic outer `*GC`, `descendPhKC`, `descendPhKLC`) and
PhaseCostKVal.lean (`descendPhKC_val`, `descendPhKLC_val`, every input) BUILD.
(c)(ii) DONE (every input, axioms clean): PhaseCostKBound.lean + PhaseCostKBound2.lean:
`Ctx.cost_phaseKC_le : (c.phaseKC (phaseFuel n Z) W).cost ≤ 800 * n ^ 3` (1 ≤ n);
`descendPhKC_cost_le : (descendPhKC (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ 420000000 * n ^ 6 * Z ^ 2`;
`descendPhKLC_cost_le : (descendPhKLC (phaseFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z)).cost ≤
27000000000 * n ^ 6 * Z` (1 ≤ n, 1 ≤ Z). PhaseCostCheckAxioms.lean updated.
(c)(i) progress: PhaseCostKOuter.lean BUILDS (`PhaseAgrees ph F` ⇒ `descendPhG_eq`, `descendPhLRunG_eq`; uses
elemT_tp, phase_tok, TR.reset, tp_start, stepPh_frame, finv_init, stepPhL_eq). PhaseCostKInv.lean BUILDS
(Closed + lemmas, comp_eq_of_mem, rpW/PosL, `posL_length_le` (N_fire), AffNull, `not_affNull_of_pd`).
PhaseCostKInv2.lean BUILDS (comp_mono', comp_insert_eq, affNull_comp, affine_adj_not_psd, list lemmas, Q lemmas).
PhaseCostKInv3.lean BUILDS: structure `Ctx.KI` + `KI_init`, `KI_insertFire`, `KI_pdFire`, `KI_affOp`, `KI_fold`.
NEXT: PhaseCostKRun.lean: `KRel`, pdSortK_rel, affOpK_rel, sortCompK_rel, sortAllK_rel, sweepK_rel,
enlargeK_eq (PSD of insert j A via EvictPrune `psd_of_GI` + `affine_adj_not_psd` gives hna), phaseK_eq,
`PhaseAgrees phaseK F`; then final theorems descendPhK_eq / descendPhKL_eq (via descendPhL_valid).
OLD: PhaseCostKInv2.lean: structure KI (i1–i5, with (i5) also AffNull (comp A l) for l ∈ FdF) and step lemmas
S0 init, S1 insert-fire (needs j not adjacent to folded comps), S2 PD firing, S3 affine op (fold/non-fold);
lemma "affine comp + adjacent j ⇒ not PSD" (Q(2d + e_j) = 4s + 2 < 0); then mirror sweep_tok/sortAll_tok/
enlarge_tok/phase_tok (PhaseTGen 240–480) to prove `PhaseAgrees phaseK F`.
OLD NOTE (c)(i) validity: `phaseK_eq : c.phaseK F W = c.phase F W` for valid call contexts at phase starts
(CtxOK c, ElemT c F (TP c) (TR c) (QC c) from `elemT_tp`, FuelOK F n, TP c W ∅ W), then lift through
callLoopG/stepPhG/loopPhG (FInv via `stepPh_frame`) and the L versions; then descendPhK = descendPh (hU, fuels)
and descendPhKL = descendPh (via descendPhL_valid).

## Checks for descendPhK (written 2026-12-23, before building (c))

Why per-component budgets are NOT enough: per-sort budgets (4|C|²+1 firings) still allow Σ_k 4|C_k|² = Θ(n³)
firings per phase in the enlarge loop (components grow C_1 ⊂ C_2 ⊂ …), each O(n) (or O(|C|) with lazy pairings),
and an O(1) "least positive label" structure is not available (the firing order must be exactly least-first, it
changes where the height check stops). So the budgets must be **per phase**. Design:

descendPhK = descendPh with two per-phase counters, reset at each phase start:
* **K1 (firing budget)**: `fc` counts the firings of the sweep, of the enlargement (insertion firing) and of the PD
  sorts (NOT the fold corrections). Before each such firing: if `4n² ≤ fc` then reject; else `fc += 1`.
* **K2 (fold budget)**: `fs` = sum of |J| over the folds (affine operation with L > 0) of the phase. Before a fold
  on J: if `n < fs + |J|` then reject; else `fs += |J|`.
* Implementation changes (exact, no check): components by a frontier search
  (`R_{k+1} = R_k ∪ {l ∈ A : ∃ m ∈ R_k ∖ R_{k−1}, G_lm ≠ 0}`, equal to `reachStep^[k]` because
  `R_k = reachStep R_{k−1}`; cost `n·|frontier| + 2n` per round, total ≤ 3n²); corrections scan/update only the
  sorted list of J (they read pv only on J): `O(|J|)` per correction.

Every-input cost per phase (fuel + budgets only): counted firings ≤ 4n² (each O(n)); corrections ≤ (96n²+1)·O(|J|)
per fold, Σ|J| ≤ n by K2 → O(n³); gsolve Σ|J|³ ≤ n³; ≤ 2n+1 component sorts, each O(n²) overhead (frontier comp,
affine test, pairing vector, fold set-up, reflection); ≤ 2n+1 growth loops × (6n+1) × O(n); ≤ n+1 choices × O(n²).
Total O(n³) per phase → C·n⁶·Z² on every input with `phase_total_le`.

Why the checks never fire on valid inputs (lemmas):
* K1. Invariant along a phase (valid context, TP from `elemT_tp`): ghost history of firings; for every component C
  of the current occupied set A: firings(C) ≤ 4|C|². Pieces:
  - sweep: each posList label fires once (`fc` < |posList| ≤ n during the sweep); components of A₀: firings = |C|.
  - enlarge firing at j ∉ A: fc ≤ Σ_C 4|C|² ≤ 4|A|² ≤ 4(n−1)² < 4n²; merge arithmetic: Σ_i 4|C_i|² + 1 ≤ 4|C_k|²
    for C_k = {j} ∪ ⋃ C_i (NEW, easy) + comp-of-insert lemmas (NEW, from PhaseGen `comp_closed`, `comp_subset`,
    `mem_comp_path`, PhaseDom `comp_sep`).
  - PD sort firing on C (PD by the lemma used in PhaseTGen `pdSort_tok`, ~line 330; GCM by `CtxOK.gcmJ`): the
    whole phase history restricted to C (plus the new firing) is a positive play on G_C (NEW restricted-play lemma
    → `LinN.play_length_sq`), because other firings/affine operations are supported in A ∖ C, not adjacent to C
    (PhaseTGen `p_local`), and an affine J cannot lie inside a PD C (NEW, easy: G_J b = 0 with b ≥ 1).
* K2. Invariant: every folded J is a component of the current A and nonpositive. Pieces: after a fold `corrLoop`
  returned `some W'` (no positive label of J); `p_local` keeps J nonpositive; a later insertion adjacent to J
  makes a connected PSD set ⊋ affine J (NEW: impossible; PSD kernel argument; PSD of a stabilized occupied set by
  `McMullen.psd_of_u`-type lemma as in PhaseLegal `affData_comp`); the reflection branch ends the call (Lemma 5.4,
  in `elemT_tp`). Hence a later fold is on a component disjoint from all earlier folds: Σ|J| ≤ n.
* Equality descendPhK = descendPh on valid inputs: simulation, both run the same steps when no check fires; then
  `descendPh_valid` gives correctness.

Estimated size: K-definitions + costed version + every-input O(n³) bound ≈ 900 lines (certain);
validity (K1, K2, simulation) ≈ 1500+ lines (new phase-level invariants; the hard part).

## Validity design (c)(i) (2026-12-23)
Run alongside the framework invariant TP (ElemT/elemT_tp; note: during the sweep the framework's A = labels fired
so far, so the sweep firing and the enlarge firing are the same "insert-fire" step). Ghost K-invariant
`KI W₀ A W s := ∃ hist Fd FdF,` with `Closed A C := C ⊆ A ∧ ∀ l ∈ A, ∀ m ∈ C, G l m ≠ 0 → l ∈ C`,
`hist|C := hist.filter (· ∈ C)`, replay `rpW W₀ L` (fire the labels of L in order), `PosL W₀ L` (each replayed
firing is at a positive pairing):
 (i1) hist ⊆ A, s.fc = hist.length;
 (i2) ∀ C closed in A, C ∩ Fd = ∅ → PosL W₀ (hist|C) ∧ rpW W₀ (hist|C) = W on C;
 (i3) ∀ C closed in A, (hist|C).length ≤ 4|C|²;
 (i4) Fd ⊆ A, ∀ l ∈ Fd, ∃ J, l ∈ J ∧ J ⊆ comp A l ∧ AffNull J (d ≥ 1 on J, (G d) = 0 on J);
 (i5) s.fs = |FdF|, FdF ⊆ A, ∀ l ∈ FdF, comp A l nonpositive (p_W ≤ 0).
Steps: insert-fire j ∉ A (p_j > 0; C∋j closed in A∪{j} ⇒ C∖{j} closed in A; K1: fc ≤ 4|A|² ≤ 4(n−1)²);
PD firing at l ∈ C₀ = comp A j₀ (PD by `pd_of_GI`, C₀ ∩ Fd = ∅ by (i4), play bound (F1) via `qW_fire'` +
`LinN.play_length_sq`; K1 via the split A = C₀ ⊔ (A∖C₀), both closed); affine op on J (W changes only on J:
ElemT.aff's SortedP; Fd ∪= J; fold: J ∩ FdF = ∅ since folded comps are nonpositive, FdF ∪= J);
enlarge insertion must not touch folded comps (connected PSD ⊋ affine impossible; PSD via `psd_of_u` from GI).
Then mirror sweep_tok / sortAll_tok / enlarge_tok / phase_tok to get `phaseK_eq`; lift via callLoop_trace-style
induction (TR.reset), `tp_start` (PhaseCount 433), `stepPh_frame`, `finv_init`, `elemT_tp`.

## Plan
0. (c) order: (1) PhaseCostComp.lean: frontier component search + equality with `comp` (every input);
   (2) PhaseCostK*.lean: descendPhK definitions, costed descendPhKC, value equality, every-input bound
   C·n⁶Z²; (3) validity (K1, K2) and descendPhK = descendPh on valid inputs.
1. PhaseCostDefs.lean: costed versions of every inner loop, with a *maintained pairing vector* `pv`
   (`pv j = c.p W j` for all j) and maintained height `ht`, maintained `Gb` in the growth loop, BFS components.
   Value equality lemmas loop by loop (invariant: `pv = c.p W`, `gbv = gb G b`).
2. Per-loop cost lemmas from the fuels only (every input).
3. Per-phase bound, call bound, outer bound, headline.

## Log
1. (2026-12-23) Cost analysis of the code as written, every input, from the fuels only:
   - as written: pdSort iteration O(n²) (find? over n labels, each `p W l` O(n)) × fuel 4n²+1 → O(n⁴) per pdSort,
     ≤ n sortComp calls per phase → O(n⁵) per phase; corrLoop likewise O(n⁴) per affOp.
   - optimized (maintained p, maintained Gb, BFS comp): firing O(n), pdSort O(n³), growLoop O(n²),
     comp O(n²), gsolve O(k³). Per phase: sweep O(n²), insertAll O(n³), sortAll + enlarge = ≤ n sortComp calls
     (each enlarge step inserts a new label) each O(n³) (pdSort fuel 4n²+1 / corr fuel 96n²+1 firings × O(n),
     gsolve O(n³)) → **O(n⁴) per phase** on every input.
   - O(n³) per phase on every input seems NOT reachable: the enlarge loop has ≤ n steps, each may run a full
     pdSort (up to 4n² firings on an invalid input; e.g. G_ll = 0 makes the same label fire repeatedly) on a
     component of size Θ(n) with dense G (no degree bound without validity: Lemma 2.6 needs PSD), so Θ(n³)
     firings per phase, each needing Ω(|C|) pairing updates; also Θ(n) folds per phase with gsolve O(|C|³).
     §11's O(n²) uses validity (degree ≤ 4, play_length_sq, Lemma 5.3).
   - Reported to coordinator; proceeding with item 1 and an O(n⁴)/phase bound → headline C·n⁷·Z².
