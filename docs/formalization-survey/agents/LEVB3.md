# LEVB3 — costed local eviction with the worklist replay: O(n⁴Z) on every input (option B, assembly)

## Goal (coordinator, 2026-12-23)
LEVICT4d (`agents/LEVICT4d.md`, `SimpleDesc/EvictCost*.lean`) proved `descendEvKC_cost_le` ≤ 2⁴⁹(log₂n+1)n⁴Z for
the least-first rule. Remove the log factor for the worklist rule of LEVB1 (`descendEvW`, replay `pdRepW` in
`EvictRepW.lean`):
- Costed worklist replay with O(1 + deg) per firing and per pop (degree ≤ 4 on PD blocks, `deg_le_four`), value
  equality with `pdRepW`; O(m²) per call (≤ 4m² firings, `play_length_sq`).
- Step 5 through LEVB2's oracle `sortBlockC2` (EvictSmall*): O(m) for PD and small affine folds, O(m log m) for
  large ones, charged to the incidence counter of LEVICT4b's three-budget rule (`descendEvL3`, limit
  `4096·b²·n³·Z`); Σ m log(2m) ≤ b·N_inc and b³ ≤ c·n. Discharge LEVB2's PD block-level hypothesis from the call
  invariants.
- Budgeted rule `descendEvWK` := unit-diagonal check + the three-budget limited worklist rule; headlines:
  `descendEvWKC_val` (costed value = `descendEvWK`, every input), **`descendEvWKC_cost_le` ≤ C·n⁴·Z** on every input
  (1 ≤ n, 1 ≤ Z, standard fuels), **`descendEvWK_valid`** (= `descendEvW` on valid inputs, via LEVB1's
  `descendEvWL3_valid`).
Reuse LEVICT4d's files (data structures, witnessSet rounds, entrant choice, frame writes) by import or adapted
copies. **Ownership:** new files `EvictCostW*.lean` only; everything else read-only.

## Interface from LEVB1 (2026-12-23, builds: `lake build QuiverMutation.SimpleDesc.EvictRepW`)
Namespace `QuiverMutation.SimpleDesc.Evict`, file `EvictRepW.lean` (imports `EvictRep.lean`, which imports only
PhaseRule; `toL` lives in EvictRep.lean):
```
def nbL (c : Ctx n) (C : Finset (Fin n)) (l : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun m => decide (m ∈ C) && decide (m ≠ l) && decide (c.G l m ≠ 0)
def repLoop (c : Ctx n) (C : Finset (Fin n)) : ℕ → Vec n → List (Fin n) → PO n
  | _, W, [] => .cont W
  | 0, _, _ :: _ => .oof
  | k + 1, W, l :: Q =>
    if l ∈ C ∧ 0 < c.p W l then (c.chk (c.fire W l)).bind fun W' => repLoop c C k W' (nbL c C l ++ Q)
    else repLoop c C k W Q
def pdRepW (c : Ctx n) (C : Finset (Fin n)) (fuel : ℕ) (W : Vec n) : PO n := repLoop c C (n * fuel) W (toL C)
```
Fuel counts pops; the queue is a stack (neighbours pushed in front, increasing label order); initial queue `toL C`.
In the rule (LEVB1, in progress): `EvFuel` gets a field `rep : Rep := Rep.least` (replay function + proof of
`ReplayOK`); sortJ's PD branch becomes `pdEvR F.rep c C F.pd W`; `Rep.work.f = fun _ => pdRepW`;
`descendEvW F := descendEv {F with rep := Rep.work}`. Statements about `descendEv F` hold for any replay.
Note for the costed replay: pushes must be in increasing label order (sort the ≤ 4 block neighbours, O(1);
`deg_le_four` under CtxOK + GI); LEVICT4d's swap-remove arrays do not keep order.

## Current state
- 2026-12-23 **LEVB3 DONE.** 10 new files (1985 lines; note EvictCostWit.lean is LEVICT4d's, not mine):
  EvictCostWRep 184, WOrc 133, WAdm 307, WAdmCost 274, WSel 306, WCall 209, WOuter 225, WBound 133, WMain 178,
  WCheckAxioms 36. Build: `lake build QuiverMutation.SimpleDesc.EvictCostWCheckAxioms`; all 28 checks
  [propext, Classical.choice, Quot.sound]; no sorry/admit/axiom/native_decide/implemented_by.
  Headlines (EvictCostWMain / EvictCostWOuter):
  * `descendEvWKC_val` (AdmGood F n, every input): (descendEvWKC F U h₀ fuel Ne Na Ni).val = descendEvWK F U h₀ fuel
    Ne Na Ni; `descendEvWKC_val_std` at evFuel n Z, outerFuel n Z, 2^25n³Z, 2^28n³Z, 4096·incB n²·n³Z.
  * `descendEvWKC_cost_le` (1 ≤ n, 1 ≤ Z, every U h₀): cost at the standard fuels ≤ 2^52 · n^4 · Z.
  * `descendEvWK_valid` (hU, Valid, |h₀ j| < 2^Z, 1 ≤ Z, AdmGood F n): descendEvWK F … (std budgets) =
    descendEvW F U h₀ fuel; `descendEvWK_valid_std` at evFuel/outerFuel.
  descendEvWK F := if unitDiag U then descendEvL3Run F.work … else rejected (= descendEvWL3 on unit diagonal).
- 2026-12-23: started. Read COMMON, brief, LEVICT4d/LEVB1/LEVB2 journals, EvictRepW/EvictRep, EvictCostReplay,
  EvictCostAdm(Cost), paper §8. Plan below.

## Plan
1. `EvictCostWRep.lean`: costed worklist `repC` (inC flags, nb lists = nbL, pv, hY): `repC_val` (= repLoop),
   `repC_cost` (≤ Σ per pop (1 + firing 2|nb|+8 + push |nb|)), pop count via firings: pops ≤ |Q| + 4·#firings;
   firings ≤ 4m² (play_length_sq on PD block). Cont-with-firing ⇒ endpoint passes check (charge to call end).
2. Counting framework for Σ over large folds (incidence counter of descendEvL3).
3. Copies of EvictCostAdm/AdmCost/Sel/Call/Outer/Bound/Main for the W rule + sortBlockC2 + L3 budgets (after LEVB1).

## Log
- EvictCostWRep.lean (186 l) BUILDS: pvW, repC, nbL_nodupW, ht_fireW, p_fireW, pvW_inv, **repC_val** (= repLoop),
  **repC_cost** (PlayLt (T+1) ⇒ ≤ |Q| + 40T; |nb| ≤ 4 on C; firing tick |nb|²+3|nb|+8 incl. insertion sort),
  repC_cost_settled (≤ |Q|), pplay_N, **playLt_pd** (PD block: PlayLt (4|C|²+1)), **rp_cont** (RP cont W'' ⇒
  Settled W'' ∧ (W'' = W ∨ chk W'' = cont W'')).
- ISSUE (sent to main): the L3 rule's incN needs IsLarge (cnorm via gsolve, O(m³)) decided exactly at every
  continuing affine fold with lev>0 (at least when |C| > remaining Ni). Requested from LEVB2 a costed `largeC` with
  val = decide IsLarge and cost K(m log m + 1) / K(m+1) when small. Coding against an interface meanwhile.
  (LEVB2 answered: largeC, cost ≤ sort5K2(m+1) always; see section below.)
- EvictCostWOrc.lean (128 l) BUILDS: `structure Orc` (sort/large/K + sort_val, sort_cost, sort_cost_pd,
  sort_cost_small, large_val, large_cost — exactly LEVB2's statements), **rp_sortW** (RP cont ⇒ EndTot ∧ supp),
  **rp_eq_corr** (PD connected: RP cont W'' ∧ corrLoop = some W2 ⇒ W'' = W2), **isort_nbL** (insertionSort of rl = nbL).
- Design of the rest (files EvictCostW{Adm,AdmCost,Sel,Call,Outer,Bound,Main}): copies of LEVICT4d's with O : Orc;
  sortCW returns (PO × inc) where inc = foldInc (affine branch: lev via Σ_{Cl} b·pv, O.large only if continuing
  ∧ lev>0); PD replay = repC (n·F.pd) W1 pv hY1 (toL C) with nb l = insertionSort (D3.rl l); a continuing replay
  is settled at W1 (rp_cont + rp_eq_corr) ⇒ cost ≤ |C|. selCW: 3 budgets (Ne/Na after prune, Ni after admission).
  Per-step cost ≈ base + K(n+1)·c + K(log n+1)·inc + tail; Σ inc ≤ Ni; b³ ≤ 16n.
- EvictCostWAdm.lean (~310 l) BUILDS: sortCW, rp_suppW, sortJR_supp (any replay), levL_eq, pvC, **sortCW_val**
  ((sortCW O …).val = (sortJ c F C b W1, foldInc c F C b W1), hR : F.rep = Rep.work), admTailW, admCW,
  **admCW_val** (= admitStep continuation ∧ inc = if isContB(check of firing) then foldInc else 0 ∧ DI/R/hY).
  Next: EvictCostWAdmCost (sortCW_cost, admCW_cost).
- Orc got field `sort_cost_lev` (affine, ¬ 0 < lev ⇒ ≤ K(m+1)); LEVB2 confirmed sortBlockC2_cost_lev (same stmt).
- EvictCostWAdmCost.lean (~280 l) BUILDS: XS O n = K(n(log n+1)+1) + 161n² + 3n + 3, chk_cont_hcheck,
  **sortCW_cost** (≤ 40n+10+3K(n+1)+K(log n+1)·inc + tail(poCont)(XS); Lemma 6.5 hyps hW0 hx0 hle0),
  admTailW_cost, **admCW_cost** (≤ 50n+30+3K(n+1)+K(log n+1)·inc + tail(srNext)(XS); hyps hxp : 0 < p s.W x,
  hAle : ∀ l ∈ A, p s.W l ≤ 0). Next: EvictCostWSel (selCW three budgets).
- EvictCostWSel.lean: selCW (3 budgets: Ne/Na after prune, Ni after admCW), foldInc_le, **selCW_val** (none ⇔
  ¬Fits3 (selCnt3 c F s) Ne Na Ni; some r ⇒ r = sel ∧ counts = selCnt3; next ⇒ DI/R/hY) BUILDS. Next selCW_cost.
- LEVB2: sortBlockC2 (+ _val/_cost_large/_small/_pd/_lev) proved, import EvictSmallFinal; largeC next (EvictSmallLarge).
- **selCW_cost** BUILDS (≤ Bk + 8300(n+1)(e+1) + 3K(n+1) + K(log n+1)·i + tail(selNext)(XendW O n F); needs hrep),
  XendW O n F = 8300(n+1)(prune+1) + n(5n+8) + 100(n+1) + XS + K(log n+1)n + 3K(n+1).
- LEVB1 DONE (bb2b95ff): descendEvWL3 F U h₀ fuel Ne Na Ni; EvictRepInc: `descendEvWL3_valid hU hV hZ hZ1 hF fuel`
  (descendEvL3Run F.work … (2^25n³Z) (2^28n³Z) (4096·incB n²·n³Z) = (descendEvW, descendEvCnt3 F.work …) ∧
  descendEvWL3 … = descendEvW), descendEvWL3_cnt_le, descendEvW_inc_le. Next: EvictCostWCall.
- LEVB2: largeC_val/largeC_cost proved (EvictSmallLarge, imported by EvictSmallFinal). All interfaces exist.
- EvictCostWCall.lean (~200 l) BUILDS: evLoopCW, callCW, **evLoopCW_val** (= evLoopL3), **callCW_val**, callBoundW
  (pot e a i), callBoundW_step/last (aux5: omega on abstract atoms — omega/generalize hit maxRecDepth with 8300
  literals + XendW), selCW_none_cnt, **evLoopCW_cost**, **callCW_cost** (≤ callBoundW O n F n e a i + 3n+2).
  Next: EvictCostWOuter (stepEvL3C, loopEvL3C, descendEvWKC + val).
- EvictCostWOuter.lean (225 l) BUILDS: descendEvWKRun/descendEvWK (unitDiag + descendEvL3Run F.work), descendEvWK_eq,
  **descendEvWK_valid** (= descendEvW at 2^25n³Z, 2^28n³Z, 4096·incB n²·n³Z), stepEvL3C, loopEvL3C,
  descendEvWKRunC (uses F.work), descendEvWKC, evLoopL3_ok, stepEvL3_next, stepEvL3C_val, loopEvL3C_val,
  **descendEvWKC_valO** (every input, AdmGood F n, any O).
- EvictCostWBound.lean (133 l) BUILDS: QitW, AaW, AeW, AiW (= K(log n+1)), stepEvL3C_cost, loopEvL3C_cost,
  **descendEvWKRunC_cost / descendEvWKC_costO** (≤ 2n+2+4n³+2n² + fuel·QitW O n F.work + AaW·Na + AeW·Ne + AiW·Ni).
  Next: EvictCostWMain: orc2 instantiation (sortBlockC2, largeC, sort5K2), std fuels, C·n⁴·Z, b³ ≤ 16n.
- Renamed generic costed run to descendEvWKRunCO / descendEvWKCO (oracle argument).
- EvictCostWMain.lean BUILDS: orcW (LEVB2's sortBlockC2/largeC/sort5K2; fields by `intro … ; exact`), descendEvWKC :=
  descendEvWKCO orcW, descendEvWKC_val(_std), descendEvWK_valid_std, cube_le_four_pow (b³ ≤ 4·2^b), incB_cube_le
  (incB n³ ≤ 16n), log_succ_le_incB, **descendEvWKC_cost_le** (≤ 2^52 n⁴ Z: AaW·Na ≤ 2^51, AeW·Ne ≤ 2^40,
  AiW·Ni ≤ 2^36 via (log n+1)b² ≤ b³ ≤ 16n, fuel·QitW ≤ 2^31, setup ≤ 16).
- EvictCostWCheckAxioms.lean: 28 #print axioms, all clean.

## Interface from LEVB2 (2026-12-23; statements fixed, proofs in progress)
Namespace `QuiverMutation.SimpleDesc.EvictSort5`, files `SimpleDesc/EvictSmall*.lean`; import
`QuiverMutation.SimpleDesc.EvictSmallFinal`.
```
def sortBlockC2 (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
  (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) : Costed (Option (Vec n))   -- same inputs as sortBlockC
def sort5K2 : ℕ := 1000000
```
Below `C := Phase.comp c.G A j`; common hyps `(hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) (hB : BlkOK c C W Cl nb pv)`,
explicit `(F : EvFuel) (hY : ℤ)` last.
1. `sortBlockC2_val` — hyps of `sortBlockC_val` (hU, hFr : FInv …, hcp : choosePair …, hgi, hj, hB, hhY : hY = c.ht W,
   hF : 4n² < F.pd ∧ 96n² < F.corr): `(sortBlockC2 …).val = bulkJ c F C b W`.
2. `sortBlockC2_cost_large` (hc hgi hj hB F hY): cost ≤ sort5K2 * (C.card * (Nat.log 2 C.card + 1) + 1) (every block).
3. Lemma 6.5 situation (run facts YOU supply): `{W₀} (hW : W = c.fire W₀ j) (hx : 0 < c.p W₀ j)
   (hle : ∀ l ∈ C, l ≠ j → c.p W₀ l ≤ 0)` (j = entrant, W right after its firing).
   `sortBlockC2_cost_pd` (hc hgi hj hB) (hpd : ¬ ∀ l ∈ C, gb c.G b l = 0) (hW hx hle) (F hY): cost ≤ sort5K2 * (C.card + 1).
4. `sortBlockC2_cost_small` (hc hgi hj hB) (hsm : ¬ Evict.IsLarge c C (Ctx.marks C b) W) (hW hx hle) (F hY):
   cost ≤ sort5K2 * (C.card + 1) (any block type; "not large" = EvictIncDefs' cnorm at this W, as in foldInc).
   Variants `_pd_pos` / `_small_pos` with `(hpos : (C.filter fun l => 0 < c.p W l).card ≤ 4)` instead of hW hx hle.

## largeC from LEVB2 (2026-12-23; statements fixed, proofs in progress)
Namespace `QuiverMutation.SimpleDesc.EvictSort5`, file `EvictSmallFinal`.
```
def largeC (c : Ctx n) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
  (pv : Vec n) : Costed Bool
```
With `C := Phase.comp c.G A j`:
1. `largeC_val (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) (hB : BlkOK c C W Cl nb pv)
   (haff : ∀ l ∈ C, gb c.G b l = 0) : (largeC c C b W Cl nb pv).val = decide (Evict.IsLarge c C (Ctx.marks C b) W)`
   (no level hypothesis; CtxOK from `ctxOK_of_frame hU hFr hcp`).
2. `largeC_cost (hc) (hgi) (hj) (hB) (haff) : (largeC …).cost ≤ sort5K2 * (C.card + 1)` — always.
