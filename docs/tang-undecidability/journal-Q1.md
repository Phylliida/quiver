# Journal: milestone Q1 (Tang/Normalize.lean, Lemma 4.1)

## 2026-11-29 start
- Plan: St (@[ext]), mut/run, Good, Inc/SInc, NonDecPath/StrictPath (recursive defs), step lemmas (mut_mut, mut_comm, unchanged data at j if B j k = 0,
  reversal identity 2v'-S' = S-2v), crit_pair (simplified: |B k j|>=2 gives S_k>=2v_j, S_j>=2v_k -> linear contradiction, no case split),
  bubble (reverse induction), normalize (strong induction via first-decrease decomposition), NoFlat invariant -> normalize_strict, v_le, pull_last.
- Next: write scratch-Q1/NormDraft.lean and iterate with lake env lean (autoImplicit false).
- Draft written (scratch-Q1/NormDraft.lean); first compile test.
- Fixing: even_zero, bubble rw endings (run [k] = mut k), NoFlat rw, omit DecidableEq x2.
- Compiles; crit_pair: hkj unnecessary (B k k = 0 by skew) -> drop it (strengthening, deviation), add omit DecidableEq; update 3 call sites.
- Draft compiles cleanly. Creating Tang/Normalize.lean + lake build.
- lake build QuiverMutation.Tang.Normalize OK (warning-free, 476 lines, no sorry/axiom). Next: #print axioms.
- DONE 2026-11-29: Tang/Normalize.lean 476 lines, targeted build OK, warning-free; axioms = {propext, Classical.choice, Quot.sound}.
  Deviations (strengthenings): crit_pair without hkj (b_kk = 0 makes it trivial); NonDecPath.v_le without hs : Good (unused).
  crit_pair proof simpler than blueprint (no case v_j = 0): S_k >= 2 v_j, S_j >= 2 v_k gives linear contradiction.
  Extra exports: NoFlat, NoFlat.step, NonDecPath.strictPath, nonDec_or_split, St.* step lemmas, append_iff lemmas.
