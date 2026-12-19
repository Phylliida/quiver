# PAPU — switch Paper/Descent from Algorithm D (interrupted) to D′ (uninterrupted)

## Goal
See task: remove `MRes.stop`/`Step.moveStop`; new lemma_5_6 (c),(d), lemma_5_7 (marked sweeps), thm_5_8 (new Ω),
lemma_5_10_b, lemma_5_10_c, thm_5_11 via invariant (6), ex_5_3 under D′; then Phase 2 downstream
(TimeD, Remark84, Time, TimeFast, Main, Heights).

## Current state
- 2026-12-19: Phase 1 and Phase 2 complete, all builds green.

## Plan
0. Backup Paper/Descent/*.lean + downstream edited files into lean/old/PaperD/.
1. Phase 1 Descent.
2. Phase 2 downstream.

## Design (Phase 1)
- Defs: moveRes crossing → `.next st'` always; drop MRes.stop, Step.moveStop. Keep BitLoss.
- Anatomy: keep `SweepPath` (now may contain bit losses). New `NLPath` (no-loss path: each move `¬BitLoss`).
  `sinv_step` gets `¬BitLoss` hyp; `sinv_path`/`sweep_complete`/lemma_5_6 (c),(d) on NLPath.
  New positional invariant `PInv` (len, post) along any SweepPath (for j ≤ n-1).
- Run: CompSweep uses NLPath (= unmarked completed sweep). lemma_5_7 statement (CompRun → Nodup) unchanged.
- Fuel: GoodC sweep case: SweepPath arbitrary; at completion split bsum equal (NLPath via
  `nlpath_of_bsum`) → blk++[(x,y)], or bsum smaller (marked) → phi_interrupt, blk=[].
  Old bound s ≤ Phi0+1 = (bsum0-n+1)(K+1) is exactly the NEW Ω. Redefine `Omega` := (1+Σ(bl-1))(K+1),
  keep `OmegaOld` + `omega_le_old`.
- Complete: invariant (6) `Inv6 st t g` on reached sweep configs, with `Ahead st t g ℓ` in CURRENT slots
  (pos t < pos ℓ ≤ g or g ≤ pos ℓ < pos t). Proved by induction on Reach (start: route_start + anat_b +
  bitLen_met + gap; moveNext: (7),(8), lemma_5_10_b, lemma_5_10_c).
- lemma_5_10_c: induction over finite set {r ≥ 0 : ψ r ≤ ψ P0} (Icc 0 K in Fin n → ℤ) — measure =
  card of filter; moving Q next to P by Exch.right/left + sign orientation.

## Log
- Step 0 done: Paper/Descent/*.lean copied to lean/old/PaperD/Paper/Descent/.
- Defs/Sound/Anatomy/Run/NoRepeat/Fuel/Thm58/NegW/Example all BUILD under D′ (2026-12-19).
  Omega redefined (new), OmegaOld + omega_le_old added. ex_5_3 restated (move1/2/3 `.next`, reach_S1 split
  by bit-length case, reach_S1_sweep). sec_1_2_table: S1 now `∃ c, Reach c ∧ c.state = some S1`.
- NEW FILE Paper/Descent/Roots.lean (builds, no sorry): moved Roots section of Complete (ev lemmas,
  lemma_5_9, linIndep_of_gram, lemma_5_10) + NEW lemma_5_10_b, PosBasis, pb_orient, pb_exch_right/left,
  pb_move_fwd/bwd, CE, ce_after, ce_step, mem_box, muBox, muBox_lt, no_ce, lemma_5_10_c. Complete imports Roots.
- Complete.lean DONE: Move section (Ahead, Inv6, nbSlot_cases, ahead_next, ahead_move, crossing_other,
  pair_comb, trav_decomp = (7)); H section: posBasis_of_reach, con_nonpos_of_reach (5.10b), con_le_two_of_reach
  (5.10c), inv6_start, inv6_step, inv6_of_reach, no_fail rewritten. thm_5_11 statement unchanged.
- PHASE 1 COMPLETE (2026-12-19): `lake build QuiverMutation.Paper.Descent.CheckAxioms QuiverMutation.Paper.Descent.Index`
  green, all axioms [propext, Classical.choice, Quot.sound]. Prover proof needed NO repair.
- Phase 2 started: backed up TimeD/, Remark84/ to lean/old/PaperD/Paper/. Edited: TimeD/Defs (lossC, MResC.stop
  removed; moveC: `if ok then .next T' else .abandon`), TimeD/Move (MRel.stop/abandonStop, val_lossC removed),
  TimeD/Val, TimeD/Cost, TimeD/CostMove (cost_lossC_le removed; moveBill UNCHANGED, last summand = slack,
  documented), Remark84/Core (cand_reached). Main/Index + Main/CheckAxioms updated (backed up first).
- Full downstream build running (log /tmp/papu_build2.full, my own file). Descent total 4874 lines (Roots.lean new 483).
- PHASE 2 COMPLETE (2026-12-19): build of Main/Time/TimeFast/Heights/Cert/TimeD/Remark84 CheckAxioms+Index and
  Descent CheckAxioms+Index: EXIT 0, no errors; every #print axioms ⊆ [propext, Classical.choice, Quot.sound].
  Messaged main about sec_1_2_table change (S1 now `∃ c, Reach c ∧ c.state = some S1`).

## HANDOFF
DONE. Both phases complete; only the final report remains. Cosmetic: a few unused-simp-arg warnings in Anatomy pinv_step.
