# TLP4 journal (two-index words in all ranks; polynomial rank-≤4 test)

## Goal
Finish milestones M1 and M4 of `docs/formalization-survey/agents/TLP3.md`, in `lean/QuiverMutation/TLPRank4/` (new
files only; do not change committed headline statements). TLP3's final state and the list of what is missing are in
`TLP3.md` (end) and `docs/formalization-survey/QUEUE.md` (row TLP3).

- **M1 two-index words in arbitrary rank** (`TLPRank4/TwoIndex*.lean`): for indices f ≠ s, a computable
  `twoIndexOK B o f s : Bool` with `twoIndexOK_iff`: `= true ↔` every word on the letters {f, s} has a run from o
  ending linearly proper (`LRun`, `LinProper` from `TLP/Defs.lean`), for mutation-acyclic skew-symmetric B of any size
  and o in the totally proper class. Source: P10-PROOF "Acceleration for words on two indices in arbitrary rank" and
  "Computing the whole table for the two-index restriction"; reference code `checks/p10_alternating.py`
  (`all_two_index_words`). Missing pieces per TLP3: exact update of the reachable cut-set families along the line
  (≤ 4 states per position), exactness of compressing stable stretches (R^j = R² for r ≥ 2), periodicity for r ≤ 1,
  final graph search. Existing tools: `sol_iff_satAll`/`solCons` (exact test for a fixed word), the rank-4 line
  lemmas in `Line/Seq/ZLine`.
- **M4 polynomial rank-≤4 test** (`TLPRank4/DecideFast.lean`): a computable test equivalent to `tlpRank4Test` whose
  number of positions scanned is polynomial in the bit size (the affine skip for weight r = 2 from the source), with
  `tlpRank4Fast_iff` and an explicit bound on the number of positions (state it as a theorem about a step counter,
  as the library does elsewhere, e.g. the `Costed`/tick pattern in `DecideCost.lean`).

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you and
TLPSURF4, which works in `lean/QuiverMutation/TLPSurf/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPRank4.<File>` (background for long builds).
- Never edit `lean/QuiverMutation/Spec/` or `lean/QuiverMutation/TLP/`; never run `scripts/spec_gate.sh`; do not touch
  the CollatzCycle WIP files or `lean/scratch-*`. Update `TLPRank4/Index.lean`/`CheckAxioms.lean` only by appending
  (back up first to `lean/old/TLPRank4/`).
- Context budget: if you approach your limit, stop at a building state, write the exact next step in Current state,
  and send the final report.
- If a statement is false as written, stop and report with evidence.

## Current state
2026-12-20: M4 in progress. `Jump.lean` BUILDS (403 lines): `jumpM`, `jumpM_jumpM`, `jumpM_zero`,
`IsLine.c_cases`, `IsLine.two_step`, `IsLine.jump`, `IsLine.jump_back`. `Walk.lean` BUILDS (stabP, sfe,
jumpK, RecSeq.aff2/rowpos_fwd/rowpos_bwd/posAt_fwd/posAt_bwd, WSt, lwalk, WRel, GoodAt, lwalk_fwd,
lwalk_bwd, window_good). `DecideFast.lean` BUILDS: `lineOKFast`, `allowed_iff_lineOKFast`, `FinCondFast`,
`finCondFast_iff`, `tlpRank4Fast`, `tlpRank4Fast_eq` (= tlpRank4Test), `tlpRank4Fast_iff`. #eval: B_m
(exp. example) false for m ≤ 6 (both tests), m = 10^5, 10^12 fast; walks ≤ 10 states, fuel 28–56.
`WalkBound.lean` BUILDS: `phiR`, `phiR_step`, `phiR_jump`, `WInv`, `phiS_next` (every walk step lowers
the potential), `lwalk_isSome`, `walks_some` (skew B only: both walks return within `walkFuel`).
`DecideFastCost.lean` BUILDS: `lwalkC`, `lineOKFastC`, `condC`, `finCondFastC`, `tlpRank4FastC`,
`val_tlpRank4FastC`, `cost_tlpRank4FastC_le` (skew B: cost ≤ n²(n²(4L+40)+2n+1), L = log₂(Σ|B_ij|+1)).
**M4 DONE** (1,778 new lines; Index/CheckAxioms extended, backups in lean/old/TLPRank4/tlp4-backup/;
24 axiom checks clean). Build: `lake build QuiverMutation.TLPRank4.CheckAxioms QuiverMutation.TLPRank4.Index`.
M1: NOT started in Lean (context budget spent on M4). Plan for a successor below ("M1 plan").

## M1 plan (for a successor)
Reformulation (exact, via `run_iff_sol` with g = cutDeg o, p = 0): ∀ words w on {f,s}, `Sol B g w 0`.
Only p_f, p_s move; exterior–exterior degrees after any prefix are sign-independent (new arrow
u→v via k gets g_uk + g_kv, p_k cancels), so they are fixed tests. State space: position t of the
line of f, s (`IsLine` with c t alternating; arbitrary rank: n-2 exterior rows, each `RecSeq r`),
slot heights (h_t, h_{t+1}); forward move t→t+1: new h_{t+2} with 0 ≤ h_{t+2}-h_t ≤ 1; backward:
inverse (minus gauge, as `bwd1`). Edge constraints at t = unary bounds on h_t, h_{t+1} (exterior
arrows) + central difference bound; end constraints at the final position (two-paths). Words =
walks from 0; lifts may depend on the whole walk (Sol is existential over the whole word).
Steps: (1) word ↔ walk + `Sol` ↔ lift of the walk (fold of `fstep`, `fstep_fstep` for back steps);
(2) r = 0 (B f s = 0): short words [], [f], [s], [f,s], [s,f] suffice (P10-PROOF "Computing the whole
table", first paragraph); needs: commuting mutations, f-incident data unchanged by μ_s, and
path-independence of exterior formal degrees ([f,s] vs [s,f]; uses windings / `isRef_ftrans`);
EndOK is NOT decomposable (two-paths f→u→s), so the end state must be exactly a short test's;
(3) r > 0: reduce to monotone walks to R and R-then-back-to-q (difference-graph distances
0 / ⌈(i-j)/2⌉ on h, P10 "whole table" second part); (4) bounded R: r = 1 period 10 (determinant
invariant B_ij - (x_i z_j - z_i x_j)/r) and shortest failure ≤ 160; r ≥ 2 compression of positive
stretches (R^j = R² for the cut-set relation; reuse `Jump.lean` for r = 2 and the stability bound
for r ≥ 3); (5) `twoIndexOK` = finitely many `solCons` checks (`sol_iff_satAll`), `twoIndexOK_iff`.
Estimate: ≥ 2000 lines.

## Plan
M4 first (smaller), then M1; report after each.

M4 design (2026-12-20). Only the r ≥ 2 branch of `LineOK` changes (r = 0: 1 position, r = 1: 5).
1. `Jump.lean` (IsLine level, exterior = {x, y} via `hall`): `jumpM M c c' k` replaces, for exterior u,
   q = M u c, p = M c' u by q + 2k(q-p), p + 2k(q-p) (and the skew entries); two-step lemma for r = 2:
   if each exterior row is zero or positive on [s-1, s+2] then Bt(s+2) = jumpM (Bt s) 1, same sign
   pattern, Gt(s+2) = Gt s on arrows (exterior–exterior entries unchanged: both rows enter c; G on
   centre arrows via `lam` constancy as in `cfs_step`; central degree 0). Jump lemma by induction;
   backward via jumpM (jumpM M a) b = jumpM M (a+b).
2. `Walk.lean`: state (M, G, c, c', t); forward step (mutate, fstep, swap), backward step (mutate c',
   cob (fstep) (ind c' 1), swap), jumps (r = 2 only, k = ⌊min_u s_u / 2⌋, s_u = ⌊(q-1)/(q... )⌋ number
   of further positive steps of a descending positive row). Stop when both rows `StabF` (resp. reflected).
   `window_good`: 0 ∈ W ∧ (∀ t ∉ W, Good t ∧ Good (t-1)) ⇒ window (Good = PosAt x ∧ PosAt y).
3. `DecideFast.lean`: `LineOKFast` = walks (fuel F) both ways, PTest at visited states; fallback to slow
   `LineOK` if fuel exhausted (correctness independent of bounds). `tlpRank4Fast_iff`.
4. Cost: potential φ_r(p,q) per row (0 stable; ≤4 in the nonpositive phase; r = 2 descending: 5+min(s,2);
   r ≥ 3 descending: log₂ p + 5); every walk iteration lowers φ_x+φ_y ⇒ no fallback for fuel > Φ₀, and
   positions ≤ 2(Φ₀+1) per line.

## Log
- 2026-12-20: M4 done (Jump, Walk, DecideFast, WalkBound, DecideFastCost; Index/CheckAxioms extended). #eval sanity: B_m family false (fast = slow for m ≤ 6), fast handles entries 10^12 instantly; acyclic paths/stars/tournaments true. M1 left as plan.
