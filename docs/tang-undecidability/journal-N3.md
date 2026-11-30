# Journal N3 (Simulate.lean)

- 2026-11-29: start (after N5, N2, N4, N6, N7). §2.3-2.5 already read; hand-verified all step cases + cleanup.
  Plan: defs M stD bkD glD erD tapeVal hdD stateRule δ simMachine; applyRule x y : Option(ℕ×Dir) → Option(ℤ×ℤ);
  step_nat (digit_split) : step (↑(x*M+a), ↑(y*M+b)) = applyRule x y (δ a b); δ-eval lemmas by if_pos/if_neg+omega;
  Rep; rep_core; rep_step (3 cases); cleanup_er/gl by induction; rep_halt; trRel; respects; sim_halts_iff.
  Next: check Tape/ListBlank/StateTransition API.
- API read (Tape.move/write/mk₁, ListBlank head_mk/tail_mk/cons_mk/cons_head_tail, Respects/tr_eval/tr_eval_dom/mem_eval). Writing Simulate.lean.
- Wrote Simulate.lean draft; compiling.
- Errors: δ-eval lemmas via rw [if_neg (by dig)] fragile -> switch to unfold δ; split_ifs; natPair_eq with by-blocks has mvar RHS -> explicit haves; ℕ×ℕ vs ℤ×ℤ casts in h1/h2; ih arg order in cleanup_gl. Fixing.
- split_ifs approach: exfalso;dig fails on some branches (hyps with glD=glD / ¬0=0). Debugging in scratch.
- dig: try plain omega first, then simp-unfold (+and_true,true_and) then omega. Recompiling.
- Simulate.lean compiles clean. Running targeted lake build + axioms + #eval simulation test (scratch-N5/AxiomsN3.lean).
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.Simulate` clean, no warnings. Axioms of
  sim_halts_iff, respects, rep_step, cleanup_gl: [propext, Classical.choice, Quot.sound]; input_lt: [propext, Quot.sound].
  #eval sanity: toy 3-state TM (write, move right, halt) simulated by simMachine (computable): trajectory
  (3,0)->(29,0)->(2,15)->(27,1)->(2,20)->(0,152)->(10,13)->(10,1)->(10,0)->(0,0), hand-checked step by step.
  Statements of sim_halts_iff and input_lt exactly as §3. rep_core is stated for (q, d, L, R) and the
  normal/mirrored disjunction (both forms at once). Extras: dig macro (local), applyRule, step_nat, natPair_eq,
  cons_bound, tail_bound, *_lt digit bounds, tapeVal_nil/cons/eq, headI_eq, hdD_eq_zero, hdD_le, headI_lt,
  mk_headI_tail, stateRule_none/move/write, Rep, trRel, rep_init.
