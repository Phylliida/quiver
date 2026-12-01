# journal-ESC
- start: reading ESC-LEAN-BRIEF and ESC-COUNTEREXAMPLE-PROOF
- surveying core defs (mutate, mutateSeq, Mat) and KDesc
- PLAN (my route): checkpoints on structured index (P,i,s,e)⊕frozen; block-mutation lemma for pairwise-zero lists + profile lemmas (hh identities).
  Monotonicity WITHOUT steps (d)-(f): from S.run w (matrix B_N checkpoint, v block-constant by (a)), build a terminating
  descent path of whole block letters (blocks of descents, budgets block-constant); Theorem A (kd_descent) => it ends at S
  and has length L <= |w|. Then X-transform: g X_N h^T = 4I => G∩G^T={I} (F-invariance, x^Tx=I, mod-4 diag, -I∉G via mod 8 Klein group)
  => g=h=C^{-N} => alternating-word reduction => #left,#right >= 2N => |w| >= 16N. Prefix argument for general t.
- Block.lean written (corr profile lemmas, mutateSeq_indep); building
- Block.lean builds. Writing Checkpoint.lean (index enc, ckE/ckM, mut_blk_entry, corr_dispatch, letter_step)
- Checkpoint.lean builds (dispatch etc). Writing Letter.lean (letter_step), testing tactic
- letter_step PROVED (Letter.lean, 24s). Writing Walk.lean (escB literal, escB_t, par, Theorem 2)
- Walk.lean written; building
## S1 DONE: Block, Checkpoint, Letter (letter_step), Walk (escB_eq, escB_t_four, frozen_neg, not_signCoherent', reduced/balanced); std axioms scratch-ESC/AxiomsS1.lean. Next S2: Kernel.lean (mutPart, ck16, kernel=block-const, budgets), Descent.lean.
- Kernel.lean part 1 (mutPart, ck16, letter16, sums); building
- ker_blockConst PROVED (KerLemma.lean, 46s). Adding budget_blockConst, strict source
- KerLemma: budget_blockConst + isStrictSource_B0 PROVED. Writing Descent.lean (normalize_len, desc_len, descPath_indep, block_path, shortest_block)
## S2 DONE: Kernel.lean, KerLemma.lean (ker_blockConst, budget_blockConst, isStrictSource_B0), Descent.lean (normalize_len, desc_len, descPath_indep, block_path, shortest_block). std axioms scratch-ESC/AxiomsS2.lean. Next S3: Group.lean (F-invariance, G∩G^T, mod 8, alt reduction, C powers), Main.lean.
- S3: writing Group.lean (prodR, F-invariance, mod4/mod8, GGt, red2, altW, C/D growth, length bound)
- Group.lean builds (GGt, length_of_prodR_eq_Dpow). Writing Main.lean (applyB_X, par_X, lower_16N, theorem1, headline)
## S3 DONE: Group.lean (GGt, length_of_prodR_eq_Dpow), Main.lean (applyB_X, par_X, lower_16N, monotone, walk_reaches, esc_counterexample). std axioms scratch-ESC/AxiomsS3.lean. All SignCoherence files: Block, Checkpoint, Letter, Walk, Kernel, KerLemma, Descent, Group, Main.
