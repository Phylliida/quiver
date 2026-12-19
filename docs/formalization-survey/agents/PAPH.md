# PAPH — Remark 8.4, last claim: fast multiplication gives Õ(n²³λ³) for Algorithm 8.1 (uncapped)

## Goal
(From main, 2026-12-18.) Directory `lean/QuiverMutation/Paper/TimeFast/`, namespace `QuiverMutation.Paper`.
Cost model: `fastBill a b := (a + b) * (Nat.log 2 (a + b) + 1)` (Harvey–van der Hoeven order; a definition, docstring
cites Ann. of Math. 193 (2021)). Õ(X) := C·X·(log₂(nλ)+1)^k, explicit C, k.
- Phase 1 (independent of PAPF): `MonoBill fastBill`; per-run bound of the descent under fastBill on every input;
  step-6 total for n+1 trial rows with Z ≤ 29n⁴λ.
- Phase 2 (after PAPF finishes `Paper/Time/`): whole algorithm (`algMainC` with fastBill) is Õ(n²³λ³), leaf factor n
  in the semidefinite case. Do not touch `Paper/Time/`.

## Current state
- 2026-12-18: PHASE 1 DONE. `lake build QuiverMutation.Paper.TimeFast.CheckAxioms` OK; all headlines
  [propext, Classical.choice, Quot.sound]. Files: Bill 108, Descent 249, Step6 284, Index 35, CheckAxioms 13 lines.
  PAPF's `Paper/Time/` has no costed code yet (only values/correctness: Run, Correct*, …) ⇒ stopped, Phase 2
  waits. Resume from "Plan (Phase 2)" below.

## Plan (Phase 2, after PAPF's costed `algMainC mb` exists)
0. Read PAPF HANDOFF: the form of the general-bill cost lemma for steps 1–5 (and components/leaf driver). Needed:
   `algMainC mb` with every product/division charged by `mb`, step 6 through a general-bill row run (PAPF can use
   my `runCheckCB mb`, `runCheckCB mulBill = runCheckC` by rfl), and a cost lemma valid for every `MonoBill mb`
   (non-descent part as an explicit expression in `mb` at explicit bit sizes).
1. Non-descent steps under fastBill: instantiate PAPF's general bound with fastBill; arithmetic via
   `fastBill_le_mulBill` (fastBill a b ≤ 2ab(log₂(a+b)+1)) if PAPF's bound is pointwise monotone in the bill, else
   direct. Expected Õ(n¹⁵λ³) per run (paper: O(n¹⁵λ³) schoolbook).
2. Step 6: my `step6Fast_lam` (needs Z ≤ 29n⁴lam, s ≤ lam). Choose lam := c·(PAPF's natural λ) to absorb PAPF's
   constant (e.g. Z63 n β ≤ 89n⁴Λ with Λ = ⌊log₂(n(β+2))⌋+1 ⇒ Z63 ≤ 29n⁴(4Λ)); s = bl(β) ≤ Λ (U entries ≤ β).
3. Leaf case (S PSD): n runs of steps 1,3–6 on B̂_v (n+1 vertices, β̂ ≤ 3, λ̂ ≤ λ+2): n·Õ((n+1)²²(λ+2)³) = Õ(n²³λ³).
   Components: Σ over component sizes (k ≥ 1 exponent ⇒ superadditive).
4. Headline `rem_8_4_fast : (algMainC fastBill B).cost ≤ C·n²³λ³(⌊log₂(nλ)⌋+1)^k` (+ S-indefinite variant n²²),
   explicit C; Index/CheckAxioms.

## Findings
- Per run under fast multiplication: (Ω+1)·n moves ≤ 5n⁴Z, each move O(n·M(K)) with K = O(n⁴Z²+s) contact bits
  ⇒ O(n⁹Z³ log(nZ)) (not n⁸Z³ as in the task text — n⁹Z³ is what the paper's n²³ needs:
  n⁹(29n⁴λ)³ = O(n²¹λ³) per run, ×(n+1) rows, ×n leaf runs = n²³). Additions / comparisons are of the same order
  without log (step 2 comparisons n²K per round × 5n³Z rounds = n⁹Z³).
- fastBill is NOT ≤ c·mulBill (a=1: (b+1)(log b+1) vs b), but fastBill a b ≤ 2ab(log₂(a+b)+1) for a,b ≥ 1. So any
  schoolbook bound for the non-descent steps transfers with one extra log factor (relevant for Phase 2).
- checkC (step-6 check) is charged with library schoolbook bills (mb-independent); fine as an upper bound.

## Plan (Phase 1)
Files in `Paper/TimeFast/`:
1. `Bill.lean`: `fastBill`, `monoBill_fastBill`, log lemmas (log(a+b)+1 ≤ (log a+1)+(log b+1); g(a+b) ≤ 3(g a+g b)
   for g x = x(log x+1); log(50n⁴Z²)+1 ≤ 10(log(nZ)+1); log(s+4)+1 ≤ log(s+1)+3).
2. `Descent.lean`: `descentFast_cost`: (descentCB fastBill U w).cost ≤ fastDescentBound n Z s :=
   600000·n⁹Z³(log₂(nZ)+1) + 1200·n⁵Z(s+1)(log₂(s+1)+1) (Z = size h̄, s = size ū). Route: descentG_cost_le
   (monoBill_fastBill, K from thm_5_8 as in descentC_cost, K ≤ s+1+40n⁴Z² by contactBits_le, Ω+1 ≤ 5n³Z);
   round ≤ 108 n² Y L with Y = s+1+50n⁴Z², L = log₂Y+1; total ≤ init + 540 n⁵ Z Y L.
3. `Step6.lean`: `descentVCB mb`, `runCheckCB mb` (value for any mb; cost under fastBill ≤ fastDescentBound +
   checkBound n (s+1+40n⁴Z²)); sum over n+1 rows; λ-form: 1 ≤ lam, Z ≤ 29n⁴lam, s ≤ lam ⇒ ≤ C n²² lam³ (log₂(n lam)+1).
4. `Index.lean`, `CheckAxioms.lean`.

## Log
- 2026-12-18: start; plan above.
- DONE (build OK): `TimeFast/Bill.lean` (fastBill, monoBill_fastBill, log lemmas, fastBill_le_mulBill),
  `TimeFast/Descent.lean` (fast_round_le: round ≤ 108n²Y(logY+1); fast_initBill_le; fast_runBill_le_Y;
  fast_runBill_le; descentFast_cost_Y; descentFast_cost with fastDescentBound n Z s =
  900000 n⁹Z³(log₂(nZ)+1) + 1700 n⁵Z(s+1)(log₂(s+1)+1)), `TimeFast/Step6.lean` (descentVCB, runCheckCB (+ `_mulBill`
  rfl lemmas), descentVCB_val, runCheckCB_val, runCheckFast_cost, step6Fast_cost (Σ over Fin (n+1) rows, rows with
  a zero entry skipped), fastDescentBound_lam ≤ 2.415e11 n²¹λ³L, checkBound_lam ≤ 5.7e9 n²¹λ³L,
  step6Fast_lam ≤ 5e11 n²²λ³(log₂(nλ)+1)). Next: Index, CheckAxioms, Phase-2 plan.
