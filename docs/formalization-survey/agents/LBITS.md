# LBITS — bit sizes in the worklist local eviction

## Goal (coordinator, 2026-12-24)
The analogue of PBITS/PBITS2 (`agents/PBITS.md`, `agents/PBITS2.md`, files `SimpleDesc/PhaseBits*.lean`) for local
eviction with the worklist replay: explicit bounds, on **every** input with `U i i = 1`, `|U i j| ≤ s`,
`|h₀ j| < 2^Z`, at the standard fuels/budgets, for every integer and every rational numerator/denominator in a run of
`descendEvW` / the budgeted `descendEvWK` (`SimpleDesc/EvictCostWOuter.lean`): outer states and frame writes, call
states `(W, A, R, snap, srv)`, pairings and heights, pruning/witness tests (growth vectors), the worklist replay,
the step-5 oracle's internals (`sortBlockC2`: model coordinates `λ`, bucket merge / merge sort keys, totals,
corrections, `largeC`'s `Σλ²` and `256 m L²`), the fallback reflection, and the values tested in a final failing
trial. Target O(log s + n²Z²) bits (LEVICT-PROOF §8.2 "Bit lengths": `U_call ≥ 0`, `Σ U_call h < 3H₀/2` up to the last
operation; coordinate data denominators divide `rL` or `2L`; `w` divides `det G_FF`). Reuse PBITS' statement shape
(`ReachPh`-style reachability + `TP`-style call invariants, `bitV`) and lemmas wherever the operations coincide.
Files: new `SimpleDesc/EvictBits*.lean` only (+ `EvictBitsCheckAxioms.lean`). Everything else read-only.

## Current state
**2026-12-24: core DONE + oracle Ã/D̃ totals; builds; 44 #print axioms all [propext, Classical.choice,
Quot.sound]; no sorry.** Build: `lake build QuiverMutation.SimpleDesc.EvictBitsCheckAxioms`. Files
(lean/QuiverMutation/SimpleDesc/): EvictBitsOuter 222, EvictBitsFold 518, EvictBitsCall 196, EvictBitsLam 342,
EvictBits 222, EvictBitsStep 228, EvictBitsInc 230, EvictBitsDen 144, EvictBitsOrc 159, EvictBitsOrcAt 203,
EvictBitsOrcDt 198, EvictBitsOrcMain 84, EvictBitsCheckAxioms 48 (total 2794).
Headlines (bound `Evict.bitV s n Z = 2^(2000·(size s + n²Z²))`, same formula as Phase.bitV; any EvFuel F, fold
corrections need F.corr ≤ 96n²+1): evBits_outer, evBits_pdiv, evBits_callEnd, evBits_state, evBits_esq,
evBits_grow (EvictBits); evBits_fold, evBits_solve, evBits_fallback, evBits_pdBulk, evBits_replay (EvictBitsStep);
cnorm_bits, evBits_cnorm, evBits_budget (EvictBitsInc); oracle: totAt_bits, totDt_bits (parametric, B^16/B^12),
evBits_orc (units ≤ bitVO = 2^(6000·bitE) at P = K²) (EvictBitsOrc*). Reachability: ReachEv, descendEv_reach,
descendEvWK_reach/loopEvL3_reach, c.esq states (ci_esq), sel_sit, RepR/repLoop_reach, CorrReach.
NOT DONE (oracle only): the PD model totals totAC/totDC (A_m, D_m: suffix sums of p, lamOf (ωD) with den 2,
sorted lists, floors of dot(ω_j, λ−μ)) — same method as totAt_bits (lamOf_denB, ωA_den/ωD_den, listF/ofFn lemmas,
dot_denB, DenB.floor); internal rationals of gsolveC (value = gsolve; PBITS2 covers gsolve's levels); keys inside
bucketC/dtBucketC/sortRunsC/stepDC (they are X, frac X, |ρ|, ½ ± X: closure lemmas DenB.frac/rres/abs apply);
largeC's Σλ² (= dot λ λ, dot_denB) and 256mL² (as in evBits_cnorm).

## Plan (namespace QuiverMutation.SimpleDesc.Evict, `open Phase`; bound `bitV s n Z` of PhaseBitsBudget)
Key facts found: `Phi_stepEv`, `stepEv_frame`, `evCall_spec` (QC at call end) need NO fuel hypothesis, so the
outer bounds hold for every `F : EvFuel`. Call states = `c.esq F α` (α ≤ c.nadm F; `ci_esq`, `step_at` give BI,
monotonicity, R update, GI of the new occupied set; `evCall_eq`: evLoop only evaluates sel at these).
PBITS' `AffSit` contains a `TP` (phase invariant, false in LEVICT); only `AffSit.tp` uses it ⇒ copy the AffSit
lemmas with `StP c W₀ A W := W ≥ 0 ∧ 31H < 32 ht W` in the TP slot (same tuple shape, sed rename AffSit→AffSitE).
Files (all new, lean/QuiverMutation/SimpleDesc/):
1. `EvictBitsOuter.lean`: `ReachEv F U h₀ τ E h` (stepEv), stepEv_colN/bounds, ReachEv.bounds/tau_le/E_le/ctxK,
   loopEv_reach, descendEv_reach, budgeted run (loopEvL3 / evLoopL3) only visits ReachEv / esq states.
2. `EvictBitsFold.lean`: StP, CtxK.stp (state bounds), AffSitE + copies of G_le, inj, lev_le, fold_w, fold_t,
   fold_corr, fold_end, gsolve-internals instance (PhaseBitsSolve copy).
3. `EvictBitsCall.lean`: esq states: W ≥ 0, 32‖W‖₁ < H, 0 ≤ R ≤ W, k = α; sortJ situation (GI from prune_ok,
   StP of the checked entrant firing); PD bulk = CorrReach on a PD block: |G| ≤ 1 off-diagonal (PosDefZ at
   e_a+e_b) so CorrReach.bound (13^i) with i ≤ 4|C|² (playLt_pd via PPlay); replay states `RepR` (each passed a
   check) are StP states.
4. `EvictBits.lean`: headlines `evBits_outer`, `evBits_pdiv`, `evBits_callEnd`, `evBits_state` (+R, k),
   `evBits_grow`, `evBits_fold`, `evBits_solve`, `evBits_fallback`, `evBits_pdBulk`, `evBits_replay`.
5. `EvictBitsBudget.lean`: descendEvWK: counters ≤ budgets, `cnorm` (= Σ p_a w_a, den | det) and 256·m·L².
6. `EvictBitsOrc*.lean`: sortBlockC2 / largeC internals (λ, keys, totals, corrections, Σλ², 256mL²) — last.
7. `EvictBitsCheckAxioms.lean`.

## Log
- EvictBitsOuter.lean (≈220 l) BUILDS: ReachEv, stepEv_colN/bounds, ReachEv.bounds/tau_le/E_le/ctxK, loopEv_reach,
  descendEv_reach, loopEvL3_reach, descendEvWK_reach (evLoopL3_ok/stepEvL3_next exist in EvictCostWOuter).
- EvictBitsFold.lean (≈450 l, namespace Phase) BUILDS: StP, StP.nrm_lt, CtxK.stp, CtxK.fire_stp, AffSitE + copies
  (python-extracted from PhaseBitsFold/Corr, AffSit→AffSitE). Headline shapes sent to main.
- EvictBitsCall.lean (≈196 l) BUILDS: pd_G_le, pplay_snoc, corrReach_pplay, corrReach_len, CtxK.pdBulk, RepR,
  RepR.stp, repLoop_reach, CI.stp, sel_sit, esq_R_le. (Tip: give `(F := F)` to step_at/ci_esq inside recursions.)
- ISSUE: PhaseBitsBudget.lean (Phase.lam) clashes with PhaseLinRatio.lean (Phase.lam), which the Evict rule files
  import ⇒ PhaseBitsBudget/PhaseBits/PhaseBitsSolve cannot be imported with Evict*. Workaround: EvictBitsLam.lean
  (≈340 l) = verbatim copy of PhaseBitsBudget + PhaseBits' Bud section + solve_gB_le in namespace Evict, `lam` →
  `lamE`; `Evict.bitV` = same formula as `Phase.bitV`. (Upstream fix would be renaming one `lam`; not needed.)
  Also CtxK.fallbackS (copy of CtxK.fallback with StP) added to EvictBitsFold.
- EvictBits.lean BUILDS: reachEv_pos, reachEv_ctx, evBits_outer, evBits_pdiv, evBits_callEnd, evBits_state,
  evBits_esq, evBits_grow. Next: EvictBitsStep.lean (fold, solve, fallback, pdBulk, replay).
- NOTE: inside namespace Evict, bare `comp` resolves to QuiverMutation.comp (Graph.lean): write `Phase.comp`.
- EvictBitsStep.lean (≈228 l) BUILDS: TotB, c13_pd, evBits_fold, evBits_solve, evBits_fallback, evBits_pdBulk,
  evBits_replay. EvictBitsInc.lean (≈240 l) BUILDS: cnorm_bits, prune_evs_lt, evBits_cnorm, evBits_budget.
- SNAPSHOT: EvictBitsCheckAxioms.lean (37 #print axioms) BUILDS, all [propext, Classical.choice, Quot.sound];
  no sorry/axiom. Build: `lake build QuiverMutation.SimpleDesc.EvictBitsCheckAxioms`.
- Next: oracle internals (sortBlockC2 / largeC) in EvictBitsOrc*.lean.
- Oracle analysis (2026-12-24): sortBlockCX values: gbL (= gb under NbOK, `gbL_eq`), pv (= p W on C), lev, the
  model totals (tryModelC with totAtC2/totDtC2 for Ã/D̃, totAC/totDC for A/D via pdModelsC), foldTLC (= foldT,
  `foldTLC_val`; its w is gsolveC's value = gsolve), corrL (local corrections: CorrReach states), reflWL (fallback;
  any i), addP (= p (W+t), `addP_correct`). New operands only in the model totals: λ = lamOf ω p (ω entries 0/1,
  ±1/2, (j+1)/(n+1)), L = levAt/levDt, X = λ/L, ⌊X⌋, frac, round, residuals, keys (lv, dkey, rres), sorted lists
  (= permutations, `atSel_val`/`dtSel_val`), rot (entries ±1 shifts), μ = L·entry, v = λ − μ, totAff (dot products,
  `dot v v / 2`, `/L`), floors. Plan: `DenB x D M := ∃ z : ℤ, z = D·x ∧ |z| ≤ M` with closure lemmas (+, ·, /L, ⌊⌋,
  frac, round, |·|), generic `lamOf`/`totAff` lemmas, then instances; constant may exceed 2000 ⇒ oracle headline
  with a larger `bitVO = 2^(C·bitE)` (allowed by the brief: "explicit bound of the same order").
- EvictBitsDen.lean (≈145 l) BUILDS: DenB + bits/nonneg/mono/int/scale/add/neg/sub/mul/div_int/abs/sum/sum_const/
  floor(_le)/round(_le)/frac/rres. EvictBitsOrc.lean (≈160 l) BUILDS: DenB.congrD/zero/div_int', dot_denB,
  lamOf_denB, totAff_denB, ωA_den/ωD_den/ωAt₀_den/ωDt_den, lamAt_denB, listF_denB, rot_denB, ofFn_comp_denB.
- Next: EvictBitsOrcAt.lean: Ã chain of totAtC2 (L, λ, X, ⌊X⌋, frac, s, fr/rot elements, μ, v, totAff, floors) as
  `RB y (B^16)`, B = 4(n+1)²(P+1); then D̃/A/D chains if context allows; headline with bitVO = lamE^10000.
- EvictBitsOrcAt.lean (≈203 l) BUILDS: RB, DenB.rb, RB.mono, bud_at1/2/3, bud_le_pow, **totAt_bits** (all values
  of totAtC2 as RB _ (B^k), k ≤ 16; floors ≤ B^16). TIPS: `clear_value` the `let`s of the statement after
  recording `rfl` equations; use `obtain ⟨x, hx⟩ : ∃ x, x = e := ⟨_, rfl⟩` instead of `set`; keep power
  arithmetic in standalone lemmas (gcongr/linarith time out in the big context).
- EvictBitsOrcDt.lean (≈195 l) BUILDS: bud_dt1/2/3, dtShift_le, **totDt_bits** (B = 8(k+3)²(P+1), all ≤ B^12).
- EvictBitsOrcMain.lean (84 l) BUILDS: bitVO, **evBits_orc**. CheckAxioms extended (44 checks, clean). Stopped
  here (context budget); remaining items listed under Current state.
- (old) Next: oracle headline file EvictBitsOrcMain.lean: instance P = K² (pairings of a state), B ≤ lamE^c, values
  ≤ bitVO := lamE^10000; then CheckAxioms; A/D (PD models totAC/totDC) chains remain (lower priority: their
  operands are suffix sums of p (integers) and lamOf (ωD) (den 2), sorted lists, floors of dot products).

# LBITS2 (successor: the remaining oracle internals; started 2026-12-24)

## Goal (coordinator)
Finish LBITS's "Not done" list (see the HANDOFF above): bit sizes for the internals of the step-5 oracle
`sortBlockC2` / `largeC` used by the costed rule: the PD model totals `totAC`/`totDC` (same method as `totAt_bits`),
the internal rationals of `gsolveC` (value = `gsolve`, levels covered by PBITS2's `gsolve_bits`), the keys inside
`bucketC`, `dtBucketC`, `sortRunsC`, `stepDC` (`X`, `frac X`, `|ρ|`, `½ ± X`), and `largeC`'s `Σλ²` and `256mL²`;
then one packaged lemma `evBits_oracle_all` stating that every value computed inside `sortBlockC2`/`largeC` at a
step-5 call of a reachable state is ≤ `bitVO s n Z`, in the form BCOST2 needs (ask the coordinator to relay BCOST2's
exact need if unsure). Files: new `EvictBits*.lean` (your existing files are yours to edit; keep
`EvictBitsCheckAxioms` building — BCOST2 imports these). Journal: this section, in-place edits only.

## Current state
(not started)

## Log
