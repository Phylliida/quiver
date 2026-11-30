# Journal Q7 (Tang/Frame.lean)

- 2026-11-29: start (after Track N). Reading BLUEPRINT-Q.md §0, §2.6-2.7, §3 Q7, §6-§7, and Tang/RowOrbit.lean.
- Read blueprint Q (§0, 2.6, 2.7, Q0, Q7, 6, 7) and RowOrbit.lean. Plan: stack-based syl (sylStack via push, syl = reverse), stackAct, inv_core with parameter N, inv_stack, full_of_sym, adjoint via colRefl/colAct, frame_iff. Next: API name checks.
- API checked (pos in Basic; IsChain not Chain'; root dotProduct_*). Writing Frame.lean part 1 (data, Dmat facts, EHyp).
- Part 1 written; compiling.
- Part 1 compiles. Checking name clashes in Tang/ before writing part 2.
- No clashes. Writing part 2 (pairs, syllables, stack, invariant, adjoint, frame_iff); internals in Tang.Frame namespace.
- Part 2 partial compiled with a few errors; fixing sylAct_apply simp, push nil, dot_anti (unfold def hyp), rowRefl_vecMul; then add rest.
- Fixed show annotation, removed dead ring, _h2. Recompiling.
- Frame.lean compiles clean. Running targeted lake build + axioms (scratch-Q7/Axioms.lean).
- Build+axioms OK. Making v explicit in exported theorems (blueprint uses variable (v)); adding axioms comment.
- DONE (2026-11-29). `lake build QuiverMutation.Tang.Frame` clean (no warnings). Axioms of frame_iff,
  Dmat_eq_Dof, ehyp_Emat, rowAct_eq_syl, syl_reduced, adjoint: [propext, Classical.choice, Quot.sound].
  Statements as in BLUEPRINT-Q §3 Q7 (v explicit). Spelling deviations: `IsChain` instead of deprecated
  `Chain'` in syl_reduced; unused hypotheses named `_hv` (rowAct_eq_syl, adjoint) and `_h2` (frame_iff:
  L' * L = 1 is not needed). Internals in namespace Tang.Frame (sylPush, sylStack, stackAct, SylReduced,
  SylInv, negMass, inv_core, inv_stack, full_of_sym, colRefl/colAct, adjoint_gen, x0, fRow_injective, ...).
  `#eval syl …` works (computable).
