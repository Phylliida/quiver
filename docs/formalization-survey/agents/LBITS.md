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
**2026-12-24: DONE.** Build: `lake build QuiverMutation.SimpleDesc.EvictBitsCheckAxioms` (55 #print axioms, all
[propext, Classical.choice, Quot.sound]; no sorry). New files (SimpleDesc/): EvictBitsOrcB 380 (defs),
EvictBitsOrcBVal 206 (toC), EvictBitsOrcBGen 177, EvictBitsOrcBTot 205, EvictBitsOrcBSolve 136, EvictBitsOrcBMag 249,
EvictBitsOrcBFold 105, EvictBitsOrcBFold2 207, EvictBitsOrcBMain 145, EvictBitsOrcBFinal 142, EvictBitsOrcBLarge 237
(total 2189); EvictBitsCheckAxioms extended (imports EvictBitsOrcBLarge). Headlines (namespace EvictSort5):
toC_sortBlockC2B, toC_largeCB (every input), mx_sortBlockC2B, mx_largeCB (EXACT FORM below, c0 = 10000), plus
mx_totAtB2/mx_totDtB2/mx_totAB/mx_totDB, gsolveB_mx, mx_sortBlockCXB, mx_largeCXB. Statements sent to main.
Not done (documentation-level only): per-value lemmas justifying the a-priori X of the A/D totals (`totAX`,
`totDX`) and of `largeQX` (Σλ² prefix sums) are not stated (the Ã/D̃ ones are: totAt_bits, totDt_bits); the X's are
upper bounds by the DenB closure argument, stated in the EvictBitsOrcB docstring. The originally planned
`evBits_oracle_all` was replaced by the instrumented oracle (coordinator, BCOST2 option 3).
2026-12-24: started; read COMMON, LBITS, LEVB2, PBITS2, BCOST.
**DELIVERABLE CHANGED (coordinator relay of BCOST2's option 3; replaces evBits_oracle_all):** write the instrumented
oracle myself in new files `EvictBitsOrcB*.lean`: `sortBlockC2B`, `largeCB : Phase.BC _` (BC monad of
PhaseBitCostDefs); every `tick k` of sortBlockC2/largeC and all callees (totAtC2, totDtC2, totAC/totDC, tryModelC,
gsolveC, foldTLC, corrL, reflWL, addP, bucketC/dtBucketC/sortRunsC/stepDC, merges) ↦ `btick k X`, X = opX(ℓ¹ of
integers read) + Σ hq(rationals read), as in PhaseBitCost*. `toC` lemmas: `toC (sortBlockC2B …) = sortBlockC2 …`,
`toC (largeCB …) = largeC …` on every input. `mx ≤ 2^(c0·bitE)`, explicit c0 ≤ 16000, under EXACTLY: hU hs hZ,
`ReachEv F U h₀ τ c.E c.h`, `choosePair c.E c.h = some (x, c.y)`, `CtxOK c`, `GI c A b`, `j ∈ A`,
`C = Phase.comp c.G A j`, `BlkOK c C W Cl nb pv`, `(∀ V B, StP c V B W)`, `hY = c.ht W`, `F.corr ≤ 96n²+1`,
`4n² < F.pd`; largeCB also `haff : ∀ l ∈ C, gb c.G b l = 0`. Imports: as BCOST2's EvictBitCost*.lean (lam clash).
Send main the exact final statements once fixed.
**EXACT FORM (coordinator relay, BCOST2):** toC as built (toC_sortBlockC2B, toC_largeCB). Sort bound, C =
Phase.comp c.G A j, `{F τ c x A b j W pv Cl nb hY}` implicit, hyps in order: (hU) (hs) (hZ) (hn : 1 ≤ n)
(hZ1 : 1 ≤ Z) (hR : ReachEv F U h₀ τ c.E c.h) (hcp : choosePair c.E c.h = some (x, c.y)) (hc : CtxOK c)
(hgi : GI c A b) (hj : j ∈ A) (hB : EvictSort5.BlkOK c C W Cl nb pv) (hP : ∀ (V : Vec n) (B : Finset (Fin n)),
StP c V B W) (hhY : hY = c.ht W) (hFc : F.corr ≤ 96*n^2+1) (hFc' : 96*n^2 < F.corr) (hFpd : 4*n^2 < F.pd);
conclusion `(sortBlockC2B c F C b W Cl nb pv hY).mx ≤ 2^(c0 * bitE s n Z)`, c0 ≤ 16000. Large bound: same minus
hhY, plus `(haff : ∀ l ∈ C, gb c.G b l = 0)` last; `(largeCB c C b W Cl nb pv).mx ≤ 2^(c0 * bitE s n Z)`.
Fewer hyps fine. (Optional: OrcB in EvictBitCostDefs.lean; VbE in EvictBitCostBase.lean.)
DESIGN (2026-12-24): namespace EvictSort5 (open Phase Evict EvictCoord), files EvictBitsOrcB.lean (defs),
EvictBitsOrcBVal.lean (toC), EvictBitsOrcBBnd*.lean (mx). X conventions: (i) generic sorts/merges take X as a
parameter (`mergeXB X`, `mergeAllXB X`, `bucketAuxB X`) and the caller passes `lq` (= Σ hq) of the top list being
sorted/its frac/dkey/negAbs image (every merged element lies in it) ⇒ mx ≤ max of top-level lq's by construction;
`runsB l`, `msortB l` tick with `lq l`. (ii) model totals use an a-priori X from the input pairings
(P = nrmO p = Σ|p_j|): Ã `2·(4(n+1)²(P+1))^16` (justified by totAt_bits), D̃ `2·(8(k+3)²(P+1))^12` (totDt_bits),
A/D similar (justified by new totA_bits/totD_bits). (iii) integer ticks `opX(Σ ℓ¹ magnitudes read)` as BCOST;
gsolveB reused (PhaseBitCostDefs); fold second tick mirrors foldX. Target c0 = 10000.

## Log
- EvictBitsOrcB.lean (≈385 l) BUILDS: all B-defs (lq, nrmO, nrmJ, mergeXB, mergeAllXB, runsB, sortRunsB, msortB,
  bucketAuxB, bucketB, dtBucketB, stepDB, sortSelB, totAX/DX/AtX/DtX, totAB, dSortB, totDB, atSelB, totAtB2,
  dtSortSmallB, dtSelB, totDtB2, tryModelB (+ex), pdModelsB, affModelsB2, fLW, ccLW, foldLX, foldTLB, corrLB,
  reflLX, sortBlockCXB, sortBlockC2B, largeQX, largeLX, largeWX, largeCXB, largeCB).
- EvictBitsOrcBVal.lean (≈205 l) BUILDS: toC lemmas for all, headlines **toC_sortBlockC2B**, **toC_largeCB**
  (costed_ext for Costed bind-assoc; toC_gsolveBO = copy of Phase.toC_gsolveB).
- mx plan: Gen (sorts by construction; DenB→hq; key DenB: frac/rres/dkey/negAbs), totals mx ≤ totXX (needs
  lq of lists ≤ X via totAt_bits/totDt_bits), tryModel (VChk ⇒ π i ∈ C ⇒ |pv(π i)| ≤ K²; nrmJ gramZ ≤ 4r·|J|²),
  foldTLB (evBits_solve/evBits_fold via delL_eq, levL_eq; generalize F = delL then subst), corrLB (invariant
  ∃ i, CorrReach ∧ pv = p W' on C; evBits_pdBulk / evBits_fold corr part), largeC fallback (evBits_cnorm S-sums,
  evBits_solve GLevel.refl for w_a).
- EvictBitsOrcBGen.lean (≈180 l) BUILDS: mx of merges/sorts (mx_msortB', mx_bucketB, mx_dtBucketB, mx_stepDB,
  mx_sortSelB), hq_le_of_denB, rb_denB, hq_le_of_rb, lq_le_of_mem, lq_(map_)ofFn_le, DenB.dkey'/negAbs' (namespace
  EvictSort5: call as `DenB.dkey' h`, not dot notation), lv_le_of_denB, abs_le_nrmO, arith_*.
- EvictBitsOrcBTot.lean (≈205 l) BUILDS: **mx_totAtB2 / mx_totDtB2 / mx_totAB / mx_totDB** (mx ≤ tot…X p, every p),
  helpers mx_atSelB_le, mx_dtSelB_le. TIPS: give `have a : (hq (rres x) : ℤ) ≤ _ := …` explicit types (else the
  unfolded form appears and linarith misses atoms); avoid nlinarith in big contexts (standalone arith lemmas);
  `exact max_le le_rfl (max_le …)` instead of simp on BC binds. Build logs: write to /tmp/lbits2_build.log.
- NEXT: EvictBitsOrcBMain.lean: opX_le (opX b ≤ lamE^(4k+10) if b ≤ lamE^k), mx_tryModelB_le (generic, VChk ⇒
  π i ∈ C), model bounds (Bo = 8(n+3)²(nK²+1), 2Bo^16 ≤ lamE^6033), foldTLB (gsolveB bound copied from
  PhaseBitCostFold.gsolveB_ok + pivX_le/redX_le/backX_le/hq_le; foldLX via evBits_fold), corrLB (invariant),
  sortBlockCXB, largeCXB, headlines with V = lamE^10000.
- EvictBitsOrcBSolve.lean (136 l) BUILDS: copies pivX_le/redX_le/backX_le/hq_le/sum_fin_le, val_gsolveBO,
  **gsolveB_mx** (levels with pivot + StepB B ⇒ mx ≤ 14(k₀+1)²B). fLW/ccLW/foldLX now take F explicitly (subst).
  tryModelB X = opX(c.cmag + L.length + nrmJ Gm + ex) (pv dropped; walk lengths ≤ Cl.length+4: walk*_length).
- EvictBitsOrcBMag.lean (≈265 l) BUILDS: opX_mono, opX_le_pow, nrmL_le/nrmZ_le/nrmM_le/nrmO_le, call_mag_arith,
  **call_mag** (mI := c.cmag+nrmZ b+nrmL Cl pv+nrmZ W+|hY|+len ≤ Λ^380; |pv| ≤ K² on C; len ≤ n; Λ ≥ 2; CtxK …),
  abs_single_le, aZ/atZ/dZ/dtZ_le, nrmJ_gramZ_le, **mx_tryModelB_le**, **totX_le** (all tot X ≤ Λ^6100).
- EvictBitsOrcBFold.lean (≈105 l) BUILDS: mx_corrLB_le (generic invariant), CorrInv, corrInv_step, corr_opX
  (|W'|,|pv'| ≤ bitV ⇒ opX(cmag+nrmZ W'+nrmL Cl pv') ≤ Λ^8100), **mx_corrLB_pd** (section Call: hU hs hZ hR hc
  hgi hj hB hP hhY; hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv).
- EvictBitsOrcBFold2.lean (≈180 l) BUILDS: solve_arith, marks_out, hq_cast, fold_arith, **mx_gsolveF** (≤ Λ^2020),
  **mx_corrLB_aff** (≤ Λ^8100), **foldLX_le** (≤ Λ^8100). Remaining: reflLX_le, then Main.
- Fold2 also has **reflLX_le**. EvictBitsOrcBMain.lean (≈150 l) BUILDS: lamE_pow_cast, toV, opX_le_V (TIP: never
  let Lean unify `Λ^(4*380+10)` with `Λ^1530` — whnf timeout; pass k explicitly), n_le_cmag, model_h0, tot_le,
  **mx_pdModelsB**, **mx_affModelsB2** (≤ 2^(10000·bitE)).
- **MILESTONE**: EvictBitsOrcBFinal.lean (142 l) BUILDS: mx_foldTLB, mx_sortBlockCXB (TIP: by_cases + rw
  [if_pos/if_neg], not split_ifs), **mx_sortBlockC2B** (EXACT FORM, ≤ 2^(10000·bitE)). CheckAxioms: 53 checks clean.
  Statements sent to main. REMAINING: mx_largeCXB / mx_largeCB (plan: IdAt/IdDt branch: VChk from IdAt.1 ⇒
  tot_le .2.2.2.2 (largeQX) + largeLX bound (|Lz| ≤ 6·nrmL Cl pv; hq of integer = |z|+1); fallback: tick ≤ mI,
  mx_gsolveF (hY := c.ht W), largeWX: subst delL→delList, pv→p W, w = c.foldW; evBits_cnorm S = {a} and S =
  filter for products/prefix sums; w a via a lemma gsolve_out (cases k₀; StepB 7th comp at GLevel.refl);
  hq(q a) ≤ K²+1).
- (old) NEXT: EvictBitsOrcBFinal.lean: mx_foldTLB (opX(n+nrmL Cl d), mx_gsolveF with Fl := delL (delL_eq), foldLX_le
  with w := val (val_gsolveBO)), mx_sortBlockCXB (unfold; mx_bind; rcases Cl; split_ifs; branches via
  gbtest_eq (EvictSort5Final) / levL_eq / leastPos; t-tick via fold_arith; corrLB via mx_corrLB_aff/pd; reflLX_le),
  mx_sortBlockC2B (reorderL_blk), mx_largeCXB/mx_largeCB; then CheckAxioms + message main.
- (old) NEXT (same file): mx_corrLB_aff (start W + foldT, pv' = addP c nb pv t = p(W+t) on C by addP_correct; bounds
  from evBits_fold's last clause with i ≤ F.corr, fuel min F.corr … ≤ F.corr), mx_gsolveF (subst F =
  c.delList C (marks C b); pv on F = c.p W (mem_delList); gsolveB_mx with evBits_solve hU hs hZ hR hc (hP W ∅) …),
  foldLX_le (subst F, w = c.foldW C d W after rewriting pv; fLW = c.fvec via levL_eq; ccLW via sumL_eq; bounds
  evBits_fold), reflLX_le (reflWL_eq ⇒ c.reflW (PhaseCostDefs) = W + a•β; evBits_fallback with i := leastPos…,
  g := Σ_C d h (sumL_eq), hY = ht W; marks_range hgi.range C). Then EvictBitsOrcBMain.lean: mx_sortBlockCXB
  (branches; affine branch: gbL_eq ⇒ haff; models via mx_tryModelB_le + totX_le + mx_tot*; walk*_length),
  sortBlockC2B (reorderL_blk), largeCXB/largeCB, final `≤ 2^(10000 * bitE s n Z)` in the EXACT FORM above.

## Log

# LBITS3 (close the faithfulness gap of three a-priori operand bounds; started 2026-12-24)

## Goal (coordinator)
In the bit-cost model, `btick k X` declares that every operand and result of those `k` operations is ≤ `X`
(`|num| + den` for rationals). `descendEvWKB_bitCost_le` (BCOST2) is unconditional, but it is a faithful bit cost only
if every declared `X` really bounds what it covers. LBITS2 left three a-priori values without that proof
(`EvictBitsOrcB.lean` docstring, LBITS2 HANDOFF): `totAX m p`, `totDX k p` (PD model totals, A_m and D_m) and
`largeQX` (the `Σλ² ` vs `256·m·L²` comparison in `largeC`). Prove, for each `btick … (totAX m p)` / `(totDX k p)` /
`(largeQX …)` site in `EvictBitsOrcB.lean`, that every value read or produced by the operations it covers (the
sorted lists, differences, prefix sums, floors, totals; the squares and partial sums of `Σλ²`, and `256mL²`) has
magnitude ≤ that X, in the same style as `totAt_bits` / `totDt_bits` (Ã, D̃), using `lamOf_denB` and the generic
closure lemmas. Headlines `totA_bits`, `totD_bits`, `largeQ_bits` (names may vary) in EvictBitsCheckAxioms. If an X is
too small, enlarge it in `EvictBitsOrcB.lean` and re-establish `mx_sortBlockC2B`/`mx_largeCB` (c0 may grow but must
stay ≤ 16000, BCOST2's `oracle_le_VbE` needs `c0·bitE ≤ 65536·bitE`), keeping every statement BCOST2 uses unchanged,
and confirm `EvictBitCostCheckAxioms` still builds.
Files: `EvictBits*.lean` are yours. `EvictBitCost*` read-only (must keep building). Journal: this section.

## Current state
**2026-12-24: DONE.** New file SimpleDesc/EvictBitsOrcBX.lean (478 l); EvictBitsCheckAxioms imports it (61 #print
axioms, all [propext, Classical.choice, Quot.sound]); EvictBitsOrcB.lean changed in its docstring only (stale "no
per-value lemma" remark now points to the new headlines). No X changed, c0 stays 10000; mx_sortBlockC2B /
mx_largeCB and all BCOST2-used statements untouched; EvictBitCostCheckAxioms builds. Headlines (namespace
EvictSort5): totA_bits, totD_bits, largeQ_bitsAt, largeQ_bitsDt (+ general largeQ_at_gen (n ≤ m),
largeQ_dt_gen (k ≤ m+1)); each states `hq v ≤ X` for every value v read/produced in the covered ticks, partial
sums over every Finset S (totD also signed sums Σ_S − Σ_S' and halves, for the spin-node totals). Nothing open.
(Initial analysis follows.) Analysis: all three X are large enough (no change to X, c0 stays 10000). Values (P = nrmO p):
A: λ (suffix sums, integers ≤ mP), sorted μ, d = λ−μ (≤ 2mP), subset sums of ω·d (≤ (m+1)2mP), floors: all hq ≤
B = 4(m+1)²(P+1) ≤ totAX = 2B⁴. D: λ halves (DenB 2 (2(k+2)P)), p_k ± p_{k+1} and halves, −|λ|, s, μ, d, ωD·d subset
sums (DenB 4 (8(k+2)²P)), floors, parity count: hq ≤ B = 8(k+3)²(P+1). largeQ: Ã (l0 = lamOf ωA, Σ l0, /(n+1),
lamAt DenB (n+1) (2(n+1)nP)), D̃ (lamD_list intermediates), squares DenB D² M², subset sums D² (|S|M²): hq ≤ 2B³.
Plan: new file EvictBitsOrcBX.lean: headlines totA_bits, totD_bits, largeQ_bitsAt, largeQ_bitsDt stated as
`hq v ≤ X` (ℕ) for every covered value (subset sums over every Finset S, to be implementation-independent).

## Log
- EvictBitsOrcBX.lean (≈300 l) BUILDS: helpers hq_le_X, denB_sq, card_le_fin, arith_le_pow4/sq4/totA/totD/lq;
  **totA_bits**, lamD_denB, dSortB_denB, **totD_bits**. Next: largeQ_at_gen/largeQ_dt_gen + headlines
  largeQ_bitsAt/largeQ_bitsDt (n ≤ m, resp. k ≤ m+1 general forms), then CheckAxioms.
- EvictBitsOrcBX.lean (470 l) BUILDS with largeQ_at_gen, largeQ_dt_gen, **largeQ_bitsAt**, **largeQ_bitsDt**.
  EvictBitsCheckAxioms: imports EvictBitsOrcBX, 61 checks all [propext, Classical.choice, Quot.sound].
- EvictBitsOrcB.lean: docstring only (stale "no per-value lemma" → points to EvictBitsOrcBX). Rebuilding
  EvictBitsCheckAxioms + EvictBitCostCheckAxioms (log /tmp/lbits3_bc.log).
- Both targets BUILD (86 clean axiom lines). Added signed partial sums (Σ_S d − Σ_S' d and halves) to totD_bits
  (spin-node totals ωD k k = ±1/2). Rebuilt EvictBitsCheckAxioms: 61 checks clean. DONE.
