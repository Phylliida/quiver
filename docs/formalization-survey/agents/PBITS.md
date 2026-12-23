# PBITS — bit sizes in the PHASE descent

## Goal (coordinator, 2026-12-23)
Formalize the bit-size bounds of `docs/adjacent-descent/simple-poly/PHASE-PROOF.md` §11 ("Bits") for the PHASE
descent `QuiverMutation.SimpleDesc.Phase.descendPh` (`lean/QuiverMutation/SimpleDesc/PhaseRule.lean`, fuels
`phaseFuel n Z`, `outerFuel n Z` in `PhaseOuter.lean`).

Deliverable (new files `lean/QuiverMutation/SimpleDesc/PhaseBits*.lean` only): explicit bounds, on **every**
input with `|h₀ j| < 2^Z` and `|U i j| ≤ s`, for every integer and every numerator/denominator of a rational that
occurs in a run of `descendPh F U h₀ fuel`: the states `(E, h)` of the outer loop, the call vectors `W`, the
pairings `Ctx.p` and heights `Ctx.ht`, the growth vectors, the fold intermediates (`G_FF⁻¹ p_F`, its rounding `f`,
`t`, `q⁰`), the corrections, and the values tested in a final failing trial. Target: O(log s + n²Z²) bits at the
standard fuels, i.e. a theorem of the shape "every such value has absolute value at most `2^(C*(Nat.size s + n^2*Z^2))`"
(or an explicit closed form of that order), with **no hypotheses** beyond `|h₀ j| < 2^Z`, `|U i j| ≤ s`
(and the problem's own format conditions such as a unit diagonal if `descendPh` needs it).

Choose a statement shape that a later bit-cost assembly can use: for example, invariants on all reachable states
of `loopPh` / `callLoop` / `phase` (as functions of the iteration index) plus size lemmas for the inputs and outputs
of each arithmetic step. §11's argument: heights stay in `[1, H₀]`; a committed call has `‖U_call‖₁ ≤ 3H₀/2` and
multiplies `max|E|` by at most `1 + 3H₀/2`; a pair division by at most `(2H₀ + 3)²`; inside a call
`‖U_call + T‖₁ < 5H₀/2` up to the last operation; the fold's `w = G_FF⁻¹p_F` has denominators dividing
`det G_FF ≤ (m+1)^m` (ADE forest). Check each step; if §11 is wrong somewhere, report with evidence.

A sibling agent PCOST builds a costed version in `PhaseCost*.lean`; do not edit its files.

## Current state
2026-12-23: read COMMON, brief, PHASE-PROOF §0.2/§11, SDESC-PROOF §10, PhaseRule, PhaseOuter, TP framework
(PhaseTGen `ElemT`/`TOk`, PhaseTP `TP`/`QC`/`elemT_tp`, PhaseCount `callLoop_qc`), PhaseCorr `fold_corr_bound`
(contains the inline `Inj` proof for `G_FF`), Affine/Solve `cramer_bound`. Starting to write files.
- PhaseBitsOuter.lean BUILDS (310 lines): `colN`, `abs_congr_le`, `stepPh_colN` (≤ 2^(Z+1)), `stepPh_bounds`,
  `ReachPh` (inductive), `loopPh_reach`, `descendPh_reach`, `ReachPh.bounds`, `ReachPh.tau_le`, `ReachPh.E_le`.
- Next: PhaseBitsCall.lean with a single context parameter `CtxK c K` (CtxOK, 2 ≤ K, |G| ≤ K, h ≤ K);
  bounds as K-powers (TP: 1+‖W‖₁ ≤ K, |p| ≤ K²; fire: K³/K⁴; fallback 362n²K⁵); then Λ-bookkeeping at the end.
- PhaseBitsCall.lean BUILDS (277 lines): `nrm`, `CtxK`, `CtxK.p_le/ht_le/tp/fire_tp/gb_le/fallback`, `Range6`,
  `grow_step_range`, `update_range`, `GI.range`, `marks_range`, `ReachPh.ctxK`.
- Next: PhaseBitsFold.lean: `rat_den_num_le`, `solve_bound` (det·w = adj·r), `GJ_le12`, `fold_inj` (copy of the
  inline Inj proof in fold_corr_bound), defs `Ctx.foldN/foldW`, `AffSit`, `CorrReach` + `corrLoop_reach` +
  `CorrReach.bound` (13^i growth), fold theorems with Dn = n·n!·12^n, F₀ = Dn·K²+1, M₀ = 445n⁴K³F₀².
- PhaseBitsFold.lean BUILDS (376 lines): `rat_den_num_le`, `solve_bound`, `Ctx.foldN/foldW`, `fvec_get/out`,
  `AffSit` (+ `.of`, `.tp`, `.d_range`, `.G_le` (≤12), `.inj`, `.foldN_le`, `.lev_le`), `dn`, `detB`,
  `AffSit.fold_w` (w, w/L, w/L+1/2: |·|, num, den).
- PhaseBitsCorr.lean BUILDS (235 lines): `fB`, `mB`, `AffSit.fold_t`, `CorrReach`, `corrLoop_reach`,
  `CorrReach.bound`, `AffSit.fold_corr`, `AffSit.fold_end`.
- Next: PhaseBits.lean headline. Budget Λ = 2^(size s + n²Z²): s ≤ Λ, n ≤ Λ, 2^Z ≤ Λ, K ≤ Λ^183, detB ≤ Λ^5,
  dn ≤ Λ^6, 13^(96n²+1) ≤ Λ^388, fB ≤ Λ^373, mB ≤ Λ^1309, everything ≤ Λ^2000 = bitV s n Z.
- PhaseBitsBudget.lean BUILDS (~180 lines): `bitE`, `lam`, `bitV`, `ctxKval`, `ctxKval_le` (Λ^183), `detB_le`,
  `dn_le`, `c13_le`, `fB_le` (Λ^373), `mB_le` (Λ^1308), `le_bitV`. gcongr closes product bounds from hypotheses.
- Next: PhaseBits.lean headlines `phaseBits_outer/state/grow/fold/fallback/callEnd` (all ≤ bitV s n Z).

## Plan
Files (all new):
1. `PhaseBitsOuter.lean`: `ReachPh F U h₀ τ E h` (inductive: start state, `stepPh = .next M`). Lemmas:
   column-norm bound `|(MᵀEM)_ab| ≤ K²B` (K = max column ℓ₁ norm); call column `1+‖W‖₁ ≤ 1+3H/2 < 2^(Z+1)` (from
   `callLoop_qc`/`QC`: W ≥ 0, h·W ≤ 3H/2, h ≥ 1); pair division columns `≤ 2j+3 < 2^(Z+1)`. Hence
   `|E_τ| ≤ s·4^((Z+1)τ)`, heights in `[1, 2^Z)`, `τ ≤ 22n(n+1)Z + n` (Phi decreases, `Phi_step`).
2. `PhaseBitsCall.lean`: at TP states (`TP c W₀ A W`): `0 ≤ W`, `‖W‖₁ < H < 2^Z`; pairings `|p W j| ≤ 2B·2^Z`;
   `ht`; firing outputs; growth vectors `0 ≤ b ≤ 6`, `|gb| ≤ 12nB`; fallback values.
3. `PhaseBitsFold.lean`: at an affine op (TP, GI, gb = 0 on J): `|G_lm| ≤ 12` on J (from gb = 0, b ∈ [1,6]);
   `Inj G_FF` (copy of fold_corr_bound's inline proof); refined Cramer `det·w = adj·p_F` so
   `w_i = z_i/det`, `1 ≤ |det| ≤ k!·12^k`, `|z_i| ≤ k·k!·12^k·P`; num/den bounds; f, cc, foldT; corrections via
   `CorrReach k` (13^k growth of the J-pairings; k ≤ F.corr).
4. `PhaseBits.lean`: headline: a single `V = 2^(C(size s + n²Z²))` bounding everything at standard fuels.
5. `PhaseBitsCheckAxioms.lean`.

## Log
- 2026-12-23 start. Note: §11 uses ‖U_call+T‖₁ < 5H₀/2; the TP invariant gives the sharper h·W < H/32 at every
  continuing state (31H < 32 ht W).
