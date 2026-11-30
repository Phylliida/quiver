# E5 journal

- 2026-11-29: start E5 (Table). Reading WordProblem/Defs.lean (UnivTable, input, Halts).
- Read UnivTable (input := d₀ :: (m.bits.map (cond · dBit1 dBit0)).reverse; Halts := (eval (TM0.step δ) (TM0.init l)).Dom). Now checking TM0.Machine.map, map_respects, PartrecToTM2.tr_eval, TM2to1.tr_eval_dom, PointedMap.
- Writing Table.lean; checking List.idxOf lemma names.
- Table.lean draft written. Compiling.
- Build OK; axioms standard; univTableE_spec matches univTable_spec statement (checked with Universal imported, no instance clash). Timing #eval univTableE.nQ.
- nQ eval 416006 in ~50 s. Preparing E6 diff: grepping dependents of Universal internals.
- Dry-running E6 in scratch-E5/E6Dry.lean (Main + Tang/Main bodies with univTable := Exec.univTableE, no noncomputable).
- E6Dry run moved to background (>600s); checking whether build or elaboration is slow.
- E6Dry: lean ran 10 min at 48 GB -> killed. Something unfolds univTableE during elaboration. Bisecting.
- Culprit: def nbRels : List (Word nbGens) := presRels univMM -> Nat offset defeq evaluates nbGens through the now-computable univTable (hangs, 48GB). Fix: make Exec.univTableE @[irreducible]. Testing.
- @[irreducible] did not help (kernel ignores it; likely kernel Nat-literal whnf). Trying Mathlib irreducible_def (opaque wrapper; still computable).
- irreducible_def fixes it (A2: 6 s). Running full E6Dry + nQ eval check.
- Full E6Dry (all Main + Tang/Main theorems, defs computable) elaborates in ~10 s, standard axioms. Checking other importers of Main files.
- Writing proposed E6 replacement for Universal.lean as scratch-E5/Universal.E6.lean and compiling it standalone.

## E5 result (2026-11-29)

File `lean/QuiverMutation/Exec/Table.lean` (279 lines). Build OK, no warnings. Axioms of tableOf_spec, univTableE_spec:
[propext, Classical.choice, Quot.sound]. univTableE_spec has exactly the statement of WordProblem.univTable_spec
(checked with Universal.lean imported side by side: no clash). `#eval (univTableE.nQ, univTableE.nS)` =
(416006, 1250) in ~50 s (any #eval of a univTableE field builds the structure, hence computes nQ).

Key finding: with a computable table, `def nbRels : List (Word nbGens) := presRels univMM` makes the kernel/elaborator
evaluate the table (48 GB, >10 min). `@[irreducible]` does not help; `irreducible_def univTableE` (opaque wrapper,
still computable) does. Dry run of all of WordProblem/Main.lean + Tang/Main.lean with plain `def`s:
scratch-E5/E6Dry.lean, ~10 s, standard axioms. Proposed replacement Universal.lean: scratch-E5/Universal.E6.lean
(compiles standalone, standard axioms).
