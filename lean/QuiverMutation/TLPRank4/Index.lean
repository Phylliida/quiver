import QuiverMutation.TLPRank4.Decide
import QuiverMutation.TLPRank4.DecideFastCost
import QuiverMutation.TLPRank4.TwoIndex

/-!
# Index: TLP recognition on at most four vertices (TLP3)

[P10-PROOF] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "Acceleration for words on two indices in
arbitrary rank", "Full recognition on at most four vertices"; [P10-RESULTS] items 6, 7.

* `Frozen`: formal transport `ftrans`, path tests `PTest`, frozen-pair intervals `Allowed`, `FPOK`;
  necessity `fpok_of_twoIndex`; references of the totally proper class along words `isRef_ftrans`.
* `Line`, `Seq`, `ZLine`, `Tests`: one step of a line of two alternating centres; the recurrence
  `x_{t+1} = r [x_t]₊ - x_{t-1}`; slot costs and the counting formula `IsLine.lam_count`;
  `IsLine.lam_diff` (`D` varies by at most one).
* `WidthLine`, `WidthZero`, `Width` (M2): **`width`** (`C_ij + C_ji ≥ 1`), `allowed_edge_iff`,
  `allowed_dir_iff`.
* `Triangle`, `Acyc4`, `TriAll`: **`tri_all`** (triangle inequalities for the frozen-pair table).
* `Extend`: **`extend`** (extension across one mutation; Helly on `ℤ`).
* `Main` (M3): **`tlp_rank4_iff`**, `tlp_rank4_iff_fpok`, **`tlpOnline_iff_tlp_rank4`**.
* `DecideLine`, `Decide` (M3): finite windows of the line; **`tlpRank4Test_iff`**,
  **`decidable_tlp_rank4`**.
-/

/-!
## TLP4: a rank-four test scanning polynomially many positions (M4)

* `Jump`: the affine jump of `2k` steps for central weight two, **`IsLine.jump`**, `IsLine.jump_back`.
* `Walk`: walks along a line with jumps, `IsLine.lwalk_fwd`, `IsLine.lwalk_bwd`, `IsLine.window_good`.
* `DecideFast`: **`tlpRank4Fast_iff`**, `tlpRank4Fast_eq` (agrees with `tlpRank4Test`),
  `allowed_iff_lineOKFast`.
* `WalkBound`: potential `phiR`, `phiS_next`, **`walks_some`** (the walks stop within their fuel).
* `DecideFastCost`: `tlpRank4FastC` (step counter), `val_tlpRank4FastC`,
  **`cost_tlpRank4FastC_le`** (at most `n² (n² (4 log₂(∑|B_ij|+1) + 40) + 2n + 1)` positions).
-/

/-!
## TLP5: two-index words in arbitrary rank (M1)

* `TwoIndexLine`: the line semantics `WSol` of the difference systems of words on two letters
  (`IsLine.sol_iff_wsol`), realization by a slot function (`wsol_of_fun`).
* `TwoIndexSlot`: slot bounds, chains, **`pairwise_feasible`** (max-construction), `chain_sound`.
* `TwoIndexPairs`: pair conditions `Cond`; `IsLine.wsol_of_cond` (sufficiency, `r > 0`),
  `IsLine.condW_of_tests` (necessity from the test words `0 → A → B`).
* `TwoIndexReduce`: **`cond_of_window`** (translation-invariant sources far out).
* `TwoIndexStable`, `TwoIndexGe2`: `r ≥ 2`, `IsLine.shape_step`, **`IsLine.cond_of_condW_ge_two`**.
* `TwoIndexOne`, `TwoIndexOneG`: `r = 1`, **`IsLine.period_ten`**, **`IsLine.gauge_ten`**,
  **`IsLine.cond_of_condW_one`**.
* `TwoIndexZero`, `TwoIndexZeroW`: `r = 0`, **`IsLine.period_four`**, **`IsLine.gauge_four`**,
  **`IsLine.wsol_of_short`**.
* `TwoIndex`: **`twoIndexOK`**, **`twoIndexOK_iff`**.
-/
