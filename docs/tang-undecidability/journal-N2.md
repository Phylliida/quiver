# Journal N2 (Defs.lean, ModMachine.lean)

- 2026-11-29: start (after N5). Reading INTERFACE.md and BLUEPRINT-N.md §2.1-2.5, §2.10-2.11. Next: write Defs.lean.
- N2: checking Int/List lemma names (scratch-N5/IntCheck.lean)
- Lemma names verified. Writing Defs.lean (Word, IsTrivial verbatim; relSet; evalW+lemmas; gens gT..gK + genFun/gen_cases extras; tWord, conjW, kComm, commWord; UnivTable).
- Wrote Defs.lean draft; compiling.
- Defs.lean compiles clean. Writing ModMachine.lean.
- Wrote ModMachine.lean draft; compiling.
- Fixing mem_quads (explicit filterMap/map_eq_some) and step_src final ring.
- Both N2 files compile. Running targeted lake build + axioms/eval sanity (scratch-N5/AxiomsN2.lean).
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.Defs QuiverMutation.WordProblem.ModMachine`
  clean, no warnings. Axioms ⊆ {propext, Classical.choice, Quot.sound} (scratch-N5/AxiomsN2.lean).
  #eval sanity: commWord/conjW/kComm layouts correct; toy ModMachine quads/step correct.
  No statement deviations. Spelling choices: `mem_quads` stated for a general q (components q.1, q.2.1, ...);
  `tgt` by match on q.2.2.2 with rfl simp lemmas `tgt_right`/`tgt_left`; extras: `mk_mem_relSet`,
  `mk_relator_eq_one`, `lift_mk_eq_evalW`, `evalW_nil/cons/append/replicate(_true/_false)`, `invWord_cons`,
  `evalW_conjW`, `evalW_kComm`, `g*_val`, `gen_cases`, `genFun` (+ simp lemmas), `step_zero`,
  `src_preimage_halting`.
