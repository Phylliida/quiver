# COQ3 — COQFIX (renumber COQ/) + remaining FN results

## Goal
Step 0 (COQFIX): fix FN/Neville theorem numbers in COQ/ names+docstrings per COQ2 numbering table, keep old
names as @[deprecated] aliases (where no clash), adjust COQ2/Numbering.lean, CheckAxioms, coq/PLAN.md; rebuild;
message main.
Then: FN Thm 2.16 (LP construction), Thm 19.8 (n=3), Prop 16.12 E_k^(1,1) total properness (kernel decide),
Ex 9.5, 9.6 lattice claims, Ex 10.5-10.7, cosquare matrices Ex 10.1-10.3. Complete, unconditional.
Lean dir lean/QuiverMutation/COQ3/ (+ may edit COQ/, COQ2/).

## Current state
- 2026-12-08 start.

## Plan
0. COQFIX.

## Log
- COQFIX edits done (2026-12-08): AlexLattice (fn_prop_8_6, fn_cor_8_7, fn_cor_8_8 [=old 8_9]; deprecated
  fn_prop_8_7, fn_cor_8_9), Congruence (fn_cor_8_5, fn_prop_8_10, fn_prop_8_11 [=old 8_12]; deprecated
  fn_cor_8_6, fn_prop_8_12; (8.2)->(8.1) verified: eq:delta-Q-char-poly is 1st numbered eq of §8),
  TotallyProper (fn_prop_14_9, fn_cor_14_10 + deprecated), CycleReduce (Lemma 14.8, alias fn_lemma_14_8),
  Defs (Def 6.7->6.6 for PMClass [6.7 is eg:A3], Def 14.20->14.18), BraidGcd (Def 19.16, fn_prop_19_17,
  Lemma 19.20->19.18, Obs 19.17->19.15), Neville (neville_thm_4_4(_of_lambda) + deprecated). Old names
  fn_cor_8_8 / fn_prop_8_11 clash with corrected names -> now mean the corrected results (no alias possible).
  COQ2/Numbering.lean made doc-only (aliases would be ambiguous). COQ2 uses updated. Neville Cor 7.x not in COQ/.
  Build started /tmp/coq3_build0.log.
