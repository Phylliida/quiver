# TLP5 journal (two-index words in arbitrary rank)

## Goal
Milestone M1 of `docs/formalization-survey/agents/TLP3.md` / `TLP4.md`, in `lean/QuiverMutation/TLPRank4/` (new files
`TwoIndex*.lean`): a computable `twoIndexOK B o f s : Bool` with `twoIndexOK_iff`: for skew-symmetric mutation-acyclic
B of any size, o in the totally proper class (InLambda / TotallyProper) and indices f ≠ s, `twoIndexOK B o f s = true ↔`
every word on the letters {f, s} has a run from o ending linearly proper (`LRun`, `LinProper` from `TLP/Defs.lean`).
Follow the step-by-step plan in `TLP4.md`, section "M1 plan" (TLP4 wrote it after finishing M4). Reuse `Jump.lean`,
`Walk.lean` (affine jumps, walks) and TLP3's `sol_iff_satAll` / `solCons` and line lemmas (`Line`, `Seq`, `ZLine`).
Source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "Acceleration for words on two indices in arbitrary rank" and
"Computing the whole table for the two-index restriction"; reference code `checks/p10_alternating.py`
(`all_two_index_words`; agreed 204/204 with brute force). If the cost is reachable, add a step bound in the `Costed`
style of `DecideFastCost.lean`.

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you and
TLPSURF4, which works in `lean/QuiverMutation/TLPSurf/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPRank4.<File>` (background for long builds).
- New files only in `TLPRank4/`; `Index.lean`/`CheckAxioms.lean`: add one import line plus appended lines (back up
  first to `lean/old/TLPRank4/tlp5-backup/`). Do not change committed headline statements. Never edit
  `lean/QuiverMutation/Spec/` or `lean/QuiverMutation/TLP/`; never run `scripts/spec_gate.sh`; do not touch the
  CollatzCycle WIP files or `lean/scratch-*`.
- Context budget: if you approach your limit, stop at a building state, write the exact next step in Current state,
  and send the final report.
- If a statement is false as written, stop and report with evidence.

## Current state
2026-12-20: `TwoIndexLine.lean` BUILDS (~370 lines): EqOnArr.sol_iff, sol_cob, cenH/LEdge/LEnd/WSol,
wstep/wend/WIn/fwdw/bwdw/pathw/testW, wsol_of_fun (realization), wsol_append, wsol_fwdw, wsol_bwdw,
IsLine.sol_iff_wsol. `TwoIndexSlot.lean` BUILDS (~300): dch, Chain, ChainOn, chain_sound,
lowFun, pairwise_feasible, IsCen/slotOf/lowsOf/upsOf/ConstOK/DiffSat, satAll_slot, mem_edgeCons,
mem_endCons, IsLine.diffSat_edge/diffSat_end. `TwoIndexPairs.lean` BUILDS (~355): Src (pin/edge/fin),
lowS/upS/KOK/Cond/CondW/SatSrc, pairOK_of_chain, WIn.mono/exists_WIn, IsLine.wsol_of_cond
(sufficiency, r>0), IsLine.test_pass, IsLine.condW_of_tests (necessity in window [-N,N]).
`TwoIndexReduce.lean` BUILDS (~260): Translate, pairOK_shift_both/right_up/right_lo/left_up/left_lo,
Src.sh, **cond_of_window** (abstract reduction, params ρ v T N, hyps hsl hTr hTr' hK hK' hWK hW).
`TwoIndexStable.lean` BUILDS (~290): Translate.symm, translate_lowsOf/upsOf, constOK_relabel (relabel
by a perm), SameShape, sameShape_mem_edgeCons/endCons, IsLine.PosPos, cen_swap, slot_swap,
**IsLine.shape_step** (positive position ⇒ same shape after swapping the centres).
`TwoIndexGe2.lean` BUILDS (~115): stabT, posPos_far, translate_step, kok_step,
**IsLine.cond_of_condW_ge_two** (r ≥ 2: CondW (stabT+2) ⇒ Cond).
NEXT (exact): `TwoIndexOne.lean` (r = 1): (P1) Bt (t+10) = Bt t (xs period 5 via Seq.period; ext-ext
entries via invariant I_t = B_uv - (x_u z_v - z_u x_v), z_u = -xs u (t-1)); (P2) isRef_unique ⇒ ∃ π,
EqOnArr (Bt 0) (Gt 10) (cob (Gt 0) π), propagate to all t (fwd: fstep_cob; bwd: fstep_fstep);
(P3) π c - π u = -2 for ext u adjacent (lam_of_ne / lam_of_prev + lam_count 10 + cnt_five), π f = π s,
zero-row ext arrows constant ⇒ EqOnArr (Bt t) (Gt (t+10)) (cob (Gt t) δ), δ = -2 on centres;
edgeCons/endCons of cob = map adj ⇒ Translate by (10, 2); cond_of_window ρ=10 v=2 T=0 N=20.
Then `TwoIndexZero.lean` (r = 0: period 4 shift 1, φ from tests [],[f],[s],[f,s]) and
`TwoIndex.lean` (assembly; twoIndexOK via solCons; swap f s when B f s < 0).

## Plan
Route (my own, simpler than P10's state sets): WLOG r := B f s ≥ 0 (else swap f, s: the condition is
symmetric). Gauge G := cob (cutDeg o) (ind s (-g f s)) (central degree 0), pins a₀ = 0, b₀ = g f s.
Line `lineP B G f s` (IsLine). Heights of the centres at position t = slot values h t, h (t+1).
1. `TwoIndexLine`: `P t a b` heights; `WSol t a b w` (line semantics of Sol: forward letter c t →
   (b, y), y∈[a,a+1]; backward → (x, a), x∈[b-1,b]); `sol_iff_wsol`; realization: a global h with
   LEdge at positions [L,R], vertical h(t+2)-h t∈[0,1], LEnd at q gives WSol for every walk in [L,R]
   ending at q; extraction of a function from a monotone pass.
2. `TwoIndexSlot`: translate a constraint list C (p_i - p_j ≤ c) at position t to slot lows/ups/
   consts/diffs; for r>0 all diffs of edgeCons/endCons are implied by the chain (central 0≤h(t+1)-h t≤1)
   (`DiffOK`, windings). Chain on ℤ, D j i := (i≤j ? 0 : (i-j+1)/2); soundness (chain ⇒ h i-h j ≤ D j i);
   **pairwise lemma** (max-construction h t := max_x (x.2 - D t x.1)).
3. `TwoIndexPairs`: sources pin / edge t / fin q; Cond := consts everywhere ∧ PairOK for admissible
   pairs. Sufficiency Cond ⇒ all walks (pairwise lemma + realization). Necessity: test words
   W A B := (0→A)++(A→B) give PairOK for sources at A,B (soundness on the final monotone pass).
4. Window reduction (G): translation σ(p+ρ) = σ(p) shifted by (ρ slots, v values), 0≤v≤ρ/2, for
   p ≥ T (and mirrored p ≤ -T) ⇒ window PairOK implies all. r≥2: ρ=1,v=0, T = stable time
   (SameShape via swap of centres). r=1: ρ=10, v=2 (matrix period 10 by determinant invariant;
   gauge drift via IsRef uniqueness + lam_count).
5. r = 0: tests [], [f], [s], [f,s]; periodic φ (period 4, shift 1) + realization.
6. `TwoIndex`: `twoIndexOK` (finite list of words, each via `solCons`, `SatAll _ 0`), `twoIndexOK_iff`.

## Log
