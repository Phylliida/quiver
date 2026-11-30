# Journal: milestone Q0 (Tang/RowOrbit.lean, Tang/GMat.lean)

## 2026-11-29 start
- Task: implement Q0 per BLUEPRINT-Q.md §3 (RowOrbit.lean first, then GMat.lean). Next: check lakefile globs, existing Tang dir.
- lakefile glob .andSubmodules QuiverMutation picks up Tang/*. Tang dir absent. Writing Tang/RowOrbit.lean (imports QuiverMutation.Basic) now.
- Wrote Tang/RowOrbit.lean (defs + lemmas). Building it with lake build QuiverMutation.Tang.RowOrbit.
- RowOrbit.lean builds cleanly (no warnings shown). Next: check ReflClass olean exists, then write GMat.lean.
- Checking whether ReflClass is up to date (lake build QuiverMutation.ReflClass).
- ReflClass up to date (replayed). Writing GMat draft in scratch-Q0/GMatDraft.lean (autoImplicit false), iterate with lake env lean, then copy to Tang/GMat.lean.
- Draft part 1 (corr, basic gmutate, reindex) written; testing with lake env lean.
- Fixes: corr_add_corr_neg -> ring; reindex_gmutateSeq rw chain; omit DecidableEq for reindex_grelabel.
- Draft part 1 compiles. Appending part 2 (budget/transport, F-identity T2-T4, T5-T8).
- Part 2 nearly compiles; fixing sh lemma simp args, omit DecidableEq in budget_eq_neg, seq-focus lint in gmutate_comm.
- Draft compiles; only unused hfg in gmutate_add_sh -> drop it (strictly stronger; deviation). Creating Tang/GMat.lean from draft with docstring, then lake build.
- lake build QuiverMutation.Tang.RowOrbit QuiverMutation.Tang.GMat: success, Tang files warning-free. Next: #print axioms + #eval smoke test in scratch-Q0/Axioms.lean.
- Axioms OK (only standard 3). Missing exports found: transport_comm, budget_gmutate_transport_of_zero -> adding section TransportCommute to GMat.lean, rebuild.
- Rebuilt OK with transport_comm. Final: grep Tang warnings, axioms for new lemmas, line counts.
- DONE 2026-11-29: RowOrbit.lean 237 lines, GMat.lean 542 lines; targeted lake build succeeds, Tang files warning-free;
  axioms ⊆ {propext, Classical.choice, Quot.sound}; no sorry/axiom/native_decide/noncomputable; #eval smoke tests compute.
  Deviations (all strengthenings): gmutate_submatrix without hsupp; gmutate_add_sh without hfg; mutEquiv_reindex_iff without [Fintype ι].
  Scratch: lean/scratch-Q0/GMatDraft.lean, Axioms.lean. Not committed.
