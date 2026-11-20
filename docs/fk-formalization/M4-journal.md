# M4 journal (FK/Transition.lean)

## Plan
1. Read BLUEPRINT M4, PROGRESS (M1-M3 interfaces, M4 advice), FK/*.lean, GMat/LeftEnd/NegPattern lemmas.
2. Write FK/Transition.lean: gmat_cons_mutate (from M3 probe), gvec_transition, backFrom_gMut_simple,
   backFrom_neg_round_of_SC.
3. Build, axiom check (copy M3Check.lean), closure check, grep.
4. Update PROGRESS.md with M4 interfaces + advice for M5/M6 + swap (C) bridge sentence.

## Progress log
- (start) Read BLUEPRINT + PROGRESS. Next: read Lean sources.
- Read sources. Key facts: `transpose_rowE_mul_apply` (NZ.lean) gives ((rowE s k B)ᵀ * M) i j = rowE s k B k i * M k j;
  `simple i = Pi.single i 1`; `gmat_neg_round hskew hup ks : gmat (-B0) (srcRound n ++ ks) = -gmat B0 ks`;
  `IsAcyclic B = ∃ σ, UpperLabelled (relabel σ B)`, `relabel_one` is rfl.
- Plan for extras (for swap C): `isAcyclic_of_upperLabelled`, `backFrom_neg_round_of_scMutAcyclic (hSC : SCMutAcyclic) hskew hup`
  (same hypotheses as FKChain.backFrom_neg_round plus hSC), and `gmat_transition_apply` entrywise form.
- Next: write first draft of FK/Transition.lean and build.
- Wrote first draft of FK/Transition.lean (gmat_cons_mutate, transpose_leftE_mul_apply, pos_eq_pos_neg_add, gvec_transition, backFrom_gMut_simple, backFrom_neg_round_of_SC, isAcyclic_of_upperLabelled, backFrom_neg_round_of_scMutAcyclic, gvec_transition_seq). Building.
- Fixed show ascription (Mat n). lake build succeeded; checking messages with lake env lean.
- lake env lean prints nothing. Next: axiom + closure check via scratchpad M4Check.lean (copy of M3Check).
- Axioms OK (all 10 constants incl. private, std subset), closure OK (41 QM modules, forbidden absent). Removed word 'axiom' from docstrings. Next: scratch swap-(C) test M4SwapC.lean importing FKChain + FK.Transition.
- Swap (C) scratch test M4SwapC.lean compiles: FKChain statement from FK.backFrom_neg_round_of_scMutAcyclic + pointwise backFrom_bridge (rw [← backFrom_bridge] suffices, gMut defeq); std axioms only. Next: final rebuild, then PROGRESS.md.
- Final build OK (0 FK/ lines in log; 23 replayed warnings from existing files). hasGVecAt_backFrom used only in FKChain.backFrom_neg_round (ClusterIndex mentions the axiom only in a docstring). Next: append M4 section to PROGRESS.md.
- DONE: PROGRESS.md M4 section appended (interfaces, acceptance, swap (C) recipe, notes for M5/M6). No temp files in lean/.
