# LEVB2 — O(m) step-5 sorts for small folds and PD blocks (option B, oracle side)

## Goal (coordinator, 2026-12-23)
For an exact O(n⁴Z), every step-5 sort must cost O(m) except large affine folds (charged to Theorem 7.7's
incidences). LEVICT4c's oracle `sortBlockC` (`SimpleDesc/EvictSort5*.lean`) merge-sorts every affine fold. Build a
refined oracle `sortBlockC2` (new files `SimpleDesc/EvictSmall*.lean` only) with the same inputs and the same value
theorem (`sortBlockC2_val`: value = `bulkJ …`, same hypotheses as `sortBlockC_val`), and cost theorems:
1. **Small affine folds** (`¬ large`, with "large" exactly as defined in `EvictIncDefs.lean` via `cnorm`; prove the
   link `cnorm = ‖λ‖²` for the identified model if needed, LEVICT-PROOF Lemma 7.1: small ⇒ Σ|X_i| ≤ 16m):
   cost ≤ K·(m+1), via the Lemma 8.1 bucket merge: Ã is done (`bucketC_val`, `bucketC_cost_small`,
   `atSort_bucket` in EvictCoordBucket.lean); do the **D̃ case** (nearest integers, residuals in [−½, ½], split each
   run at 0 into monotone lists of |ρ|, parity correction re-inserted; LEVICT-PROOF §8.1 Lemma 8.1 proof).
2. **Large affine folds:** cost ≤ K·(m·(log₂ m + 1) + 1) (as now).
3. **PD blocks:** cost ≤ K·(m+1) under a block-level hypothesis that the run provides at step 5. `sortBlockC_cost_pd`
   uses "≤ 4 positive pairings on C"; check LEVICT-PROOF Lemma 6.5 / §8.1 ("at most five runs") and LEVICT4a's
   `pos_count_le` (needs the entrant fired positively). Provide the O(m) bound under the hypothesis matching
   Lemma 6.5's situation (entrant `x`, `C` its component, the state right after the entrant's firing), state it
   precisely, and say which run facts it needs (a later agent LEVB3 discharges it from the call invariants).
4. Identification cost included (`idOK_of_block` makes it unconditional, as in `sortBlockC_cost'`).
Headlines (unconditional except the block-level hypotheses): `sortBlockC2_val`, `sortBlockC2_cost_small`,
`sortBlockC2_cost_large`, `sortBlockC2_cost_pd`, in a new `EvictSmallCheckAxioms.lean`.
**Ownership:** new files `EvictSmall*.lean` only. Read-only: EvictSort5*, EvictCoord*, EvictInc*, all others. A
parallel agent LEVB1 is refactoring the rule layer (EvictRule, EvictCall, EvictOps, EvictTrace, EvictInc*, …) in place;
do not depend on `sortJ_eq_bulk` or on the replay (`pdSort`), only on `bulkJ`, `BlkOK`, `sortBlockC` internals,
EvictCoord*, and the `cnorm`/large definitions (LEVB1 will not change those).

## Current state
**DONE (2026-12-23).** All headlines proved, no sorry; `lake build QuiverMutation.SimpleDesc.EvictSmallCheckAxioms`
builds; all 20 checked theorems [propext, Classical.choice, Quot.sound]. Files (lines): EvictSmallBucket 218,
EvictSmallTot 294, EvictSmallNorm 303, EvictSmallOracle 165, EvictSmallCost 272, EvictSmallRun 204,
EvictSmallLarge 228, EvictSmallFinal 144 (imports everything), EvictSmallCheckAxioms 26. Total 1854.
Headlines: sortBlockC2_val, sortBlockC2_cost_large, sortBlockC2_cost_small, sortBlockC2_cost_pd,
sortBlockC2_cost_lev, sortBlockC2_cost_small_pos, sortBlockC2_cost_pd_pos, largeC_val, largeC_cost.
Run facts for LEVB3: Lemma 6.5 situation (hW : W = c.fire W₀ j, hx : 0 < c.p W₀ j, hle : ∀ l ∈ C, l ≠ j →
c.p W₀ l ≤ 0), plus ¬IsLarge for _small.

## Interface (sent to main 2026-12-23), namespace QuiverMutation.SimpleDesc.EvictSort5
- `sortBlockC2 c F C b W Cl nb pv hY : Costed (Option (Vec n))` (same inputs as sortBlockC); `sort5K2 := 1000000`.
- `sortBlockC2_val`: hypotheses of sortBlockC_val ⇒ val = bulkJ.
- `sortBlockC2_cost_large` (hc hgi hj hB F hY): ≤ sort5K2·(m(log₂m+1)+1).
- Lemma 6.5 situation: `{W₀} (hW : W = c.fire W₀ j) (hx : 0 < c.p W₀ j) (hle : ∀ l ∈ C, l ≠ j → c.p W₀ l ≤ 0)`.
- `sortBlockC2_cost_pd` (+hpd : ¬ ∀ l ∈ C, gb c.G b l = 0, hW hx hle): ≤ sort5K2·(m+1).
- `sortBlockC2_cost_small` (+hsm : ¬ Evict.IsLarge c C (Ctx.marks C b) W, hW hx hle): ≤ sort5K2·(m+1) (any type).
- variants `_pd_pos`, `_small_pos` with hpos : (C.filter (0 < c.p W ·)).card ≤ 4.

- EXTRA (LEVB3 request, statements sent): `largeC c C b W Cl nb pv : Costed Bool`;
  `largeC_val` (hc hgi hj hB haff) : val = decide (IsLarge c C (marks C b) W);
  `largeC_cost` (hc hgi hj hB haff) : cost ≤ sort5K2·(m+1). Design: reorder, Ã/D̃ tries (same π/pos as tryModelC)
  with extra check π none = o, then Σ λ² vs 256 m L²; fallback gsolve cnorm (only m ≤ 9 in runs).

## Plan / design
- Reorder: `Cl' = o :: Cl.erase o`, o = leastPos (marks = 1) Cl (= node1 by node1_eq); then sortBlockCX (copy of
  sortBlockC with affModelsC2) on Cl'. Value: affModelsC2.val = affModelsC.val ⇒ sortBlockCX.val = sortBlockC.val ⇒
  sortBlockC_val with BlkOK for Cl'. IdOK for Cl' by idOK_of_block.
- totAtC2/totDtC2: test `0 < L ∧ desc X ≤ 4 ∧ Σ|X| ≤ 16m` ⇒ bucket (Ã: bucketC; D̃: own dtBucket) else msortC.
- D̃ bucket: ψ x = x+½ if x−round x<0 else ½−x; per run pieces [neg.map(+½), (nonneg.map(½−·)).reverse] are sorted,
  frac ψ x = ½ − |x − round x|, lv ψ x = |round x|; bucketAux on these pieces; then map y ↦ L(y−½) and parity head
  fix: odd ⇒ head h ↦ −L − h (corrected entry has |ρ| = L − Lμ ≥ all others).
- cnorm link (own ℚ copy of cnorm_coords, avoid EvictIncFold): v = Σ_i Y(π i)α_i, v·α_i = p(π i) (i ≠ none),
  v·v = cnorm; z = λ − v has z·α_i = 0 on finite part ⇒ z = 0 (Ã with Σz = 0; D: z_k+z_{k+1}=0) ⇒ Σλ² = cnorm.
  π none = o: Ã head of walkAt; D̃ walkDt's first leaf = o since o is a leaf (aff_iso IsoDt, dltD = 1 ⇒ Nset card 1).
- Lemma 7.1: (Σ|X|)² ≤ r ΣX² ≤ 256 m², r ≤ m.
- Files: EvictSmallBucket (D̃ bucket), EvictSmallTot (totAtC2/totDtC2 val+cost), EvictSmallNorm (cnorm link, L7.1),
  EvictSmallOracle (affModelsC2, reorder, sortBlockCX, sortBlockC2, _val), EvictSmallCost (branch bound),
  EvictSmallFinal (headlines), EvictSmallCheckAxioms.

## Log
- 2026-12-23: EvictSmallBucket.lean builds (216 l): rres, rres_bounds, dkey, frac_dkey, lv_dkey_le, dtPieces(+sorted,
  perm), dtBucketC, **dtBucketC_val** (sorted perm of ½−|rres|), **dtBucketC_cost**, **dtBucketC_cost_small**
  (≤ 230M+11). Next: EvictSmallTot.lean (dtSortSmallC + head fix, totAtC2/totDtC2, val, costs).
- EvictSmallTot.lean builds: smallT (test), atSel/dtSel (bucket if smallT else msortC), dtSortSmallC +
  **dtSortSmallC_val** (head fix), totAtC2/totDtC2 + **_val** (= totAtC/totDtC val), TB2 m = 400(m+2)+2nlg(m+2),
  totAtC2_le/totDtC2_le (≤ TB2 m), totAtC2_small/totDtC2_small (≤ 400(m+2) under smallT).
  NOTE: do-notation `let x ← if ..` duplicates the continuation; use separate defs (atSel/dtSel).
- EvictSmallNorm.lean builds: cnorm_coordsQ (ℚ copy), sum_pi, cnorm_vec, **cnorm_At**, **cnorm_Dt** (Σλ² = cnorm
  if π none = node1), **sum_abs_le** (Lemma 7.1), desc_div, desc_At, desc_Dt.
  Next: EvictSmallOracle.lean (reorderL + BlkOK, affModelsC2 (+val = affModelsC val), sortBlockCX, sortBlockC2,
  sortBlockC2_val), then cost files, then largeC.
- EvictSmallOracle.lean builds (≈165 l): reorderL(+perm,length,blk,eq), affModelsC2 (+_val), tryModelC_val_congr,
  sortBlockCX (+_val = sortBlockC val), sortBlockC2 (tick 2m+2; sortBlockCX on reorderL), **sortBlockC2_val** DONE.
  Next: EvictSmallCost.lean: tryModelC cost for the specific candidate, affModelsC2 costs, sortBlockCX branch bound,
  general (large) bound, linear bound under hyps.
- EvictSmallCost.lean builds (≈275 l): tryModelC_cost_cand, affModelsC2_cost, candAt/candDt, affModelsC2_cost_small
  (≤ 836m+1732 if passing candidates satisfy smallT), AffBr (+Decidable), sortBlockCX_cost_branch, sort5K2,
  TB2_le_nine, sortBlockCX_cost_of (≤ 900000(m(log m+1)+1) under IdOK), sortBlockCX_cost_lin (≤ 200000(m+1) under
  IdOK, hpos, hsm := affine branch & m ≥ 10 ⇒ affModelsC2 ≤ 836m+1732).
  Next: EvictSmallRun.lean: pos_le_four (entrant), aff_small (discharge hsm on reorderL in runs via cnorm_At/Dt,
  aff_iso for the D̃ leaf), then EvictSmallLarge.lean (largeC), EvictSmallFinal.lean (headlines).
- EvictSmallRun.lean builds (~215 l): affData_run, reorderL_node1, walkAt_head, walkDt_head, leaf_of_isoDt,
  smallT_At, smallT_Dt, **aff_small**, **pos_le_four**. Tip: give `desc_Dt k (fun i => ..)` explicitly (HO unif.
  timeout otherwise).
- EXTRA 2 (LEVB3 request, confirmed): `sortBlockC2_cost_lev` (hc hgi hj hB haff, hlev : ¬ 0 < c.lev C (marks C b) W,
  F hY) : cost ≤ sort5K2·(m+1) — from branch bound (X = Y = 0).
  Next: EvictSmallFinal.lean (headlines for sortBlockC2), then EvictSmallLarge.lean (largeC) + its headlines.
- 2026-12-23 MILESTONE: EvictSmallFinal.lean builds: sortBlockC2_cost_eq, pos_pv, **sortBlockC2_cost_large**,
  **_small_pos**, **_pd_pos**, **_lev**, **_small**, **_pd** (entrant). EvictSmallCheckAxioms.lean builds; all 17
  checked: [propext, Classical.choice, Quot.sound]. sortBlockC2 part COMPLETE.
  Next: largeC (EvictSmallLarge.lean, imported by EvictSmallFinal? -> make Final import Large, or new file
  EvictSmallLargeFinal imported by CheckAxioms; coordinator was told "final file EvictSmallFinal").
