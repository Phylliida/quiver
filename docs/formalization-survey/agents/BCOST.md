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
