import QuiverMutation.TLPRank4.Decide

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
