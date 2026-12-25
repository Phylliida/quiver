# BCOST — bit-cost theorems for the simple descents

## Goal (coordinator, 2026-12-24)
Turn the operation counts into **bit-operation** counts.
1. Design (write it here first): a bit-cost model for the costed descents. Look at the existing bill model in
   `Paper/Time/Bill.lean` (+ `CostArith`, `CostMain`) and reuse it if it fits: an arithmetic operation on operands of
   at most `B` bits costs `O(B²)` bit operations (schoolbook) — and optionally `M(B)` with fast multiplication as in
   `Paper/TimeFast/`. Two possible shapes: (a) an instrumented costed version charging per operation from the actual
   operand sizes, with value equality to the existing costed version; (b) a generic theorem "if every operand of every
   ticked operation of a `Costed` computation has ≤ B bits, its bit cost is ≤ ops·c·(B+1)²", plus a proof that the
   operands of `descendPhKLC` / `descendPhKC` (PCOST, `SimpleDesc/PhaseCostK*.lean`) are among the values bounded by
   PBITS/PBITS2 (`phaseBits_*`, `phaseBits_solve`, all ≤ `bitV s n Z`). Choose and justify.
2. PHASE first: headline bit-cost bounds on every input, e.g. `≤ C·n⁶·Z·(size s + n²Z²)²` for `descendPhKLC` at the
   standard fuels (and the n⁶Z² variant).
3. Local eviction afterwards: the same for `descendEvWKC` (LEVB3, `SimpleDesc/EvictCostW*.lean`, ≤ 2⁵²n⁴Z ops), once
   the parallel agent LBITS (`EvictBits*.lean`) delivers the bit sizes; the coordinator will relay its statements.
Files: new `SimpleDesc/PhaseBitCost*.lean` and `SimpleDesc/EvictBitCost*.lean` only (+ CheckAxioms files).
Everything else read-only.

## Current state
**PHASE PART DONE (2026-12-24)**, all build, axioms [propext, Classical.choice, Quot.sound], no sorry.
Build: `lake build QuiverMutation.SimpleDesc.PhaseBitCostCheckAxioms`. Files (SimpleDesc/): PhaseBitCostDefs 494,
PhaseBitCostVal 320, PhaseBitCostBase 205, PhaseBitCostFold 377, PhaseBitCostPhase 347, PhaseBitCostAgree 183,
PhaseBitCostOuter 369, PhaseBitCostCheckAxioms 15 (total 2310).
Headlines (PhaseBitCostOuter / Val), hyps hU : U i i = 1, hs : |U i j| ≤ s, hZ : |h₀ j| < 2^Z, 1 ≤ n, 1 ≤ Z:
* `descendPhKLB_bitCost_le : bitCost (descendPhKLB (phaseFuel n Z) U h₀ (outerFuel n Z) (2^25 n³ Z)) ≤
  2^66 · n^6 · Z · (Nat.size s + n²Z²)²`;
* `descendPhKB_bitCost_le : bitCost (descendPhKB (phaseFuel n Z) U h₀ (outerFuel n Z)) ≤ 2^60 · n^6 · Z² · (…)²`;
* `descendPhKB_toC`/`descendPhKLB_toC` (= PCOST's costed programs, every input), `descendPhKB_val`/`descendPhKLB_val`
  (= descendPhK / descendPhKL); `descendPhKB_mx`/`descendPhKLB_mx` (every recorded operand bound ≤ Vb = 2^(8100 bitE)).
UPSTREAM ISSUE found: `Phase.lam` is defined both in PhaseBitsBudget.lean (PBITS) and PhaseLinRatio.lean, so
PhaseCostKRun2/PhaseCostKMain (import PhaseLinTotal → PhaseLinRatio) cannot be imported with PBITS. Worked around by
PhaseBitCostAgree.lean = verbatim copy of PhaseCostKRun2 lines 15–186 (sweepK_rel, enlargeK_eq, phaseK_eq,
phaseK_agrees, renamed …B). Proposed upstream fix: rename PhaseLinRatio's `lam` (9 uses there + PhaseLinTotal), then
PhaseBitCostAgree can be retired. (LBITS hit the same clash: EvictBitsLam.lean copies PhaseBitsBudget as `lamE`.)
NEXT: eviction part (descendEvWKC), see HANDOFF below; LBITS (2026-12-24) has evBits_outer/pdiv/callEnd/state/esq/
grow/fold/solve/fallback/pdBulk/replay/cnorm/budget built, oracle internals (evBits_orc_*) still pending.

## HANDOFF: eviction part (not started; estimated 4–5× the PHASE work)
* Import `PhaseBitCostDefs` (BC monad, btick, opX, hq, uBill, bitCost, nrmZ/nrmM/nrmL; its import closure has no
  PBITS file, so it is compatible with the Evict files). Do NOT import PhaseBitCostBase/Fold/Phase/Outer (they import
  PBITS → `Phase.lam` clash with PhaseLinRatio). Copy the generic lemmas of PhaseBitCostBase (Vb_cast, le_Vb_pow,
  opX_le_pow, opX_le_Vb, opX_add_le_Vb, le_Vb, nrm*_le, hq_le, KK_le, redX_le/backX_le from PhaseBitCostFold) with
  LBITS's `Evict.lamE`/`Evict.bitV` (EvictBitsLam.lean) into EvictBitCostBase.lean.
* Instrumented copies (`…B`, every `tick k` ↦ `btick k X`) of the call graph of `descendEvWKC` (EvictCostWMain):
  EvictCostWOuter (descendEvWKCO with oracle), WCall, WSel, WAdm, WRep, WOrc and the LEVICT4d/LEVB2 files they call
  (EvictCost{Adm,Comp,Data,Ent,Grow,Prune,Sel,Tree,Wit,Call,Outer}, EvictSmall{Bucket,Cost,Final,Large,Oracle,Tot}):
  ~250 tick sites; `toC` lemmas as in PhaseBitCostVal (by_cases + `if_pos/if_neg` instead of split_ifs; give
  continuations explicitly when a lemma takes a continuation).
* Bounds: invariant induction with LBITS's `ReachEv`/`descendEvWK_reach` (outer), `evBits_state`/`evBits_esq` (call
  states, StP), `evBits_grow`, `evBits_fold/solve/fallback`, `evBits_pdBulk`, `evBits_replay`, `evBits_cnorm/budget`,
  `evBits_orc_*` (pending at LBITS). Pattern: `X ≤ Vb` per tick via `opX_le_Vb` with ℓ¹ magnitudes ≤ 64·lamE^2004.
* Headline target: `bitCost (descendEvWKB … std budgets) ≤ 2^52 n⁴ Z · uBill(size Vb) ≤ C·n⁴·Z·(size s + n²Z²)²`
  (descendEvWK checks the unit diagonal itself, so hU may be droppable; the rejecting branch only reads U).
Coordinator relay (LBITS, for the eviction part later): files EvictBits*.lean, namespace Evict, same bitV; hyps hU, hs,
hZ (+ hFc : F.corr ≤ 96n²+1); `ReachEv`, `descendEvWK_reach`, `StP c W₀ A W` replaces TP; planned evBits_outer/pdiv/
callEnd/state/esq/grow/fold/solve/fallback/pdBulk/replay/cnorm/budget/orc_* (see agents/LBITS.md).

## Design (2026-12-24)
Shape (a)+(b) hybrid, schoolbook only (fast multiplication NOT used: the gcd of rational arithmetic has no
`M(B)`-type bound in the generic `MonoBill` setting, so Paper/TimeFast's `fastBill` does not fit; Paper/Time's
`opB mulBill` per-op charge is the model's ancestor).
* Monad `BC α` = `{val, cost, mx}`: `bind` adds `cost`, takes `max` of `mx`. `btick k X` = `k` unit operations whose
  operands and results all have absolute value (rationals: numerator and denominator) `≤ X`. `BC.toC : BC α →
  Costed α` (forget `mx`) is a monad morphism by `rfl`.
* Instrumented copies `…KB` of every costed function used by `descendPhKC`/`descendPhKLC` (PhaseCostKDefs,
  PhaseCostDefs: gsolveC, growLoopC, foldTC, chooseJC, insertAllC; PhaseCostComp: frontLoopC/compKC): same code,
  every `tick k` replaced by `btick k X` with `X` an explicit expression of the values read there.
  Theorem `(…KB …).toC = …KC …` (so value AND unit cost are PCOST's).
* Integer ticks: `X = opX b = 64 (b+1)^4`, `b` = sum of ℓ¹ magnitudes (`nrmZ`, `nrmM`, `natAbs`) of the stored data
  read by the tick: every operand/result is an entry, a product of ≤ 4 entries, a sum of such products over an index
  set, or ≤ 32 times one (hcheck), hence ≤ `opX b`. Rational ticks (gsolve, rounding in foldTC): `X` adds
  `hq q = |num q| + den q` of every rational operand/result (incl. back-substitution prefix sums).
* Charge per unit operation: `uBill B = 32 (B+1)²` with `B = Nat.size X` (integer op ≤ (B+1)²; rational op: ≤ 3
  products + 1 sum of B-bit integers, gcd of (2B+1)-bit integers by Euclid ≤ 20(B+1)² with schoolbook division
  [steps ≤ 2m+2, Σ bits(quotients) ≤ m + steps], 2 exact divisions ≤ 8(B+1)²).
  `bitCost x = x.cost * uBill (Nat.size x.mx)` (each op charged at the largest operand size of the run: upper bound).
* Content: on every input with unit diagonal, `|U i j| ≤ s`, `|h₀ j| < 2^Z`: `mx ≤ V := lam s n Z ^ 10000`
  (lam = 2^(size s + n²Z²), PBITS). Proof: invariant induction through the KB functions (TP from ElemT/elemT_tp,
  GI/Range6, pv = p W, CorrReach, GLevel) using PBITS headlines (phaseBits_state/grow/fold/fallback/outer/pdiv/
  callEnd) and PBITS2 phaseBits_solve; outer states are ReachPh via stepPhG_eq/phaseK_agrees (PCOST).
* Headlines: bitCost (descendPhKLB (phaseFuel n Z) U h₀ (outerFuel n Z) (2^25 n³ Z)) ≤ C n⁶ Z (size s + n²Z²)²
  and the n⁶Z² one for descendPhKB.
Files: PhaseBitCostDefs (monad+defs), PhaseBitCostVal (toC), PhaseBitCostBase (magnitude lemmas, V),
PhaseBitCostFold (gsolve/fold/corr/affOp), PhaseBitCostPhase (fire..phase), PhaseBitCostOuter (call/outer/headline),
PhaseBitCostCheckAxioms.

## Log
- 2026-12-24: design; Defs, Val, Base, Fold, Phase, Agree, Outer, CheckAxioms built; PHASE headlines proved.
  Found the `Phase.lam` clash (PhaseBitsBudget vs PhaseLinRatio), worked around with PhaseBitCostAgree.lean.

# BCOST2 (successor; eviction part)

## Goal
HANDOFF above: instrument `descendEvWKC` (`…B`, toC = descendEvWKC, val = descendEvWK), bound every recorded operand
via LBITS, headline `bitCost ≤ C·n⁴·Z·(size s + n²Z²)²` (hU, hs, hZ, 1 ≤ n, 1 ≤ Z, std fuels/budgets).

## Design (2026-12-24)
* Operand bound `VbE s n Z := 2^(65536·bitE s n Z)` (= lamE^65536; oracle values ≤ bitVO = lamE^6000, opX of sums
  of those ≤ lamE^24100, margin).
* Oracle-generic: `structure OrcB (O : Orc)` with `sortB`/`largeB : … → BC _`, fields `sortB_toC`/`largeB_toC`
  (toC = O.sort/O.large on every input) and mx bounds ≤ VbE at the step-5 situation (CtxOK, GI, j∈A, BlkOK, StP W,
  hY = ht W, ReachEv, choosePair, std F). All instrumented non-oracle code takes `OB : OrcB O`; instantiated with
  orcW + instrumented sortBlockC2B/largeCB at the end (asked LBITS2 via main whether they write those).
* X per tick: opX(ℓ¹ magnitudes of the integer data in scope of the tick: cmag c, nrmZ W, nrmZ D.β, nrmZ D.R,
  |hY|, nrmZ b/g, counters). Honest upper bound of every operand (products of ≤ 4 entries, sums of such).
* Bound proofs: data that do not change in a function (entC scans, bfs) ⇒ mx ≤ X₀ trivially; growth (b, g)
  via local additive growth or GW; changing states (outer, selection loop, replay) via LBITS invariants
  (ReachEv/descendEvWK_reach, CI.stp/evBits_state/esq, RepR/evBits_replay).

## Current state (BCOST2, 2026-12-24)
**DONE**: unconditional headline `descendEvWKB_bitCost_le` (EvictBitCostMain.lean) builds; axioms clean.
Build: `lake build QuiverMutation.SimpleDesc.EvictBitCostCheckAxioms`. (Text below kept as history.)
Files: EvictBitCost{Base,Defs,Val,Grow,Prune,Rep,Data,Adm,Call,Outer,CheckAxioms}.lean.
Headline so far: `descendEvWKBO_bitCost_le (OB : OrcB orcW)` (any instrumented oracle; no hU).
WAITING for LBITS2 (EvictBitsOrcB*.lean): sortBlockC2B/largeCB + toC + mx lemmas (exact form sent to main).
HANDOFF (final step, ~40 lines, new file EvictBitCostMain.lean importing EvictBitCostOuter + LBITS2's file):
```
def orcWB : OrcB orcW where
  sortB := fun c F C b W Cl nb pv hY => <sortBlockC2B> c F C b W Cl nb pv hY
  largeB := fun c C b W Cl nb pv => <largeCB> c C b W Cl nb pv
  sort_toC := by intro n c F C b W Cl nb pv hY; exact <toC lemma>
  large_toC := …
  sort_mx := by intro n s Z U h₀ F τ c x A b j W pv Cl nb hY hU hs hZ hn hZ1 hR hcp hc hgi hj hB hP hhY hFc hFc' hFpd
                exact le_trans (<their bound>) (2^(c0·bitE) ≤ VbE: Nat.pow_le_pow_right, c0 ≤ 65536)
  large_mx := …
def descendEvWKB F U h₀ fuel Ne Na Ni := descendEvWKBO orcWB F U h₀ fuel Ne Na Ni
theorem descendEvWKB_toC : (descendEvWKB …).toC = descendEvWKC … := toC_descendEvWKBO orcWB …  (descendEvWKC = descendEvWKCO orcW, rfl)
theorem descendEvWKB_val := descendEvWKBO_val orcWB …
theorem descendEvWKB_bitCost_le := descendEvWKBO_bitCost_le orcWB …
```
then add these to EvictBitCostCheckAxioms.

## Plan (files lean/QuiverMutation/SimpleDesc/EvictBitCost*.lean)
1. Base: VbE, mx-bind lemmas, opX_le_VbE, nrm lemmas (copied from PhaseBitCostBase with lamE/bitV).
2. Outer: stepEvL3B/loopEvL3B/descendEvWKRunBO/descendEvWKBO generic in the call function; toC; mx bound.
3. Call level: callCWB, evLoopCWB, selCWB, admCWB, sortCWB, repCB; LEVICT4d pieces entCB, pruneCB, bfsB, growth
   (wloopB, insGB, insLB, tdInsB, witRB).
4. Bounds per level; headline assembly.

## Log
- 2026-12-24: read COMMON, BCOST, LBITS, LEVB3, code of EvictCostW*/EvictCost{Ent,Prune,Comp,Grow,Wit,Data}.
  Replied to main on the oracle lemma form (per-function RB bounds, or LBITS2 writes sortBlockC2B/largeCB).
- Main: option 3 adopted — LBITS2 writes `sortBlockC2B`/`largeCB : Phase.BC _` (EvictBitsOrcB*.lean) with toC
  lemmas and `mx ≤ 2^(c0·bitE)`, c0 ≤ 16000, under my point-2 hyps (+haff for large). I code against `OrcB`.
- EvictBitCostBase.lean (175 l) BUILDS: VbE, mx_bind_le…, add_le_L, opX_le_VbE (b ≤ lamE^16000), nrm*_le_V,
  uBill_VbE_le (≤ 2^38 bitE²), bitCost_le_of (cost ≤ 2^52n⁴Z ∧ mx ≤ VbE ⇒ bitCost ≤ 2^90 n⁴Z bitE²).
- EvictBitCostDefs.lean (419 l) BUILDS: lenMag/dMag/xD/xS/xG/xR/xO/coMag, `structure OrcB (O : Orc)` (sortB, largeB,
  sort_toC, large_toC, sort_mx, large_mx), wloopB insGB insLB growTB tdInsB witRB bfsB pruneCB posCB servCB scanDB
  fillCB snapCB entCB repCB sortCWB admTailWB admCWB selCWB evLoopCWB callCWB stepEvL3B loopEvL3B
  descendEvWKRunBO descendEvWKBO. Next: EvictBitCostVal.lean (toC lemmas).
- EvictBitCostVal.lean (314 l) BUILDS: toC_* for every instrumented function, **toC_descendEvWKBO**
  ((descendEvWKBO OB …).toC = descendEvWKCO O …, every input).
- EvictBitCostGrow.lean (331 l) BUILDS (local growth, every input, adj lengths ≤ La): wloopB/insGB/insLB/tdInsB
  budgets (dB, dG, kW), tdInsB_stop_len, **witRB_bnd**, **growTB_bnd** (mx ≤ xGr G La; g out ≤ gBg G La).
- EvictBitCostPrune.lean (159 l) BUILDS: phiD (potential ‖β‖₁+(M+1)‖R‖₁+Σlen, non-increasing under evict),
  **pruneCB_bnd** (phiD ≤ Φ₀, len ≤ L ⇒ mx ≤ max (xGr G (L+1)) (opX (cmag+Φ₀)), outputs bounded),
  **entCB_bnd** (≤ opX (cmag + dMag D + n+1)), **bfsB_bnd** (≤ opX (n + lenMag D)).
  NOTE: sortCWB's first tick X now includes nrmZ g (the type test reads g).
  Next: EvictBitCostRep (repCB via RepR/evBits_replay), then Adm (sortCWB/admTailWB/admCWB), Call, Outer.
- EvictBitCostRep.lean (130 l) BUILDS: CBE (ctx bounds), cbe_of_reach, CBE.cmag/nG/vec/nat, opX_le_VbE8,
  **repCB_bnd** (RepR totals TotB-bounded, pv = p_W on C / 0 off, hY = ht W ⇒ mx ≤ VbE).
- EvictBitCostData.lean (189 l) BUILDS: val_eq_of_toC, opX_le_VbE5 (b ≤ 8 lamE^5000), p_abs_le, lenMag_le,
  dMag_of_DI (DI, |W| ≤ bitV, |R| ≤ 3bitV ⇒ dMag ≤ lamE^5000), **bulkJ_tot**, **sortJ_tot** (F.rep = Rep.work).
  Next: EvictBitCostAdm.lean (sortCWB_bnd, admTailWB_bnd, admCWB_bnd).
- EvictBitCostAdm.lean (~230 l) BUILDS: **sortCWB_bnd** (step-5 situation ⇒ mx ≤ VbE; uses OB.sort_mx/large_mx,
  bulkJ_tot, repCB_bnd), **admCWB_bnd** (bounded selection state + pruning outputs ⇒ mx ≤ VbE; F.rep = Rep.work).
- EvictBitCostCall.lean (~255 l) BUILDS: gBb_le, gr_arg_le, xGr_le_VbE, gBg_le_L5, phiD_le, admCnt_succ,
  esq_succ_of_next, **selCWB_bnd** (CI, DI, D.R = st.R, hY = ht, |R| ≤ bitV, counters ≤ lamE^5000 ⇒ mx ≤ VbE).
  Next: evLoopCWB_bnd (esq induction), callCWB_bnd, then Outer file.
- EvictBitCostCall: + **evLoopCWB_bnd** (visits only c.esq F α, α ≤ nadm; arrays via selCW_val), **callCWB_bnd**.
- EvictBitCostOuter.lean (195 l) BUILDS: outer_nrm, stepEvL3B_bnd, loopEvL3B_bnd, **descendEvWKBO_mx** (no hU!),
  **descendEvWKBO_val**, **descendEvWKBO_bitCost_le (OB : OrcB orcW)** (std fuels/budgets ⇒ bitCost ≤
  2^90 n⁴ Z (size s + n²Z²)²).
- EvictBitCostCheckAxioms.lean (24 l) BUILDS: 20 #print axioms, all [propext, Classical.choice, Quot.sound].
  ALL NON-ORACLE PARTS DONE. Remaining: instantiate `OrcB orcW` with LBITS2's sortBlockC2B/largeCB (see HANDOFF).
- **BCOST2 DONE (2026-12-24).** EvictBitCostMain.lean (81 l) BUILDS: oracle_le_VbE, `orcWB : OrcB orcW` (LBITS2's
  toC_sortBlockC2B/toC_largeCB/mx_sortBlockC2B/mx_largeCB, c0 = 10000 ≤ 65536), `descendEvWKB := descendEvWKBO orcWB`,
  descendEvWKB_toC (= descendEvWKC), descendEvWKB_val (= descendEvWK), descendEvWKB_mx (≤ VbE),
  **descendEvWKB_bitCost_le** (unconditional; hs, hZ, 1 ≤ n, 1 ≤ Z; no hU). CheckAxioms: 25 checks, all clean.
  (sortCWB's tick reading g is non-oracle code, bounded by the pruning output; the OrcB fields are unchanged.)
