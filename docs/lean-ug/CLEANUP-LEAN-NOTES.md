# Cleanup notes (2026-11-29)

Tasks: (1) lint warnings in Unit*/UnitGlue/UnitAlgo*/Decide{Conn,Comp,Top,P,Final}; (2) split Tests/Axioms.lean into
parts < 90 s + scripts/check_axioms.sh; (3) dedupe rank/posDefZ lemmas (UnitAlgoRun vs UnitGlue).

## Log
* (1) Lints: `lake env lean` on all 26 target files prints **no warnings** (outputs empty); no `push_neg` left.
  Nothing to fix.
* (2) Timing of Tests/Axioms.lean pieces: imports 6 s; all `#print axioms` lines together 6 s; source scan 7 s;
  `#check_no_axioms` alone > 100 s. Cause: `env.header.moduleNames[idx]!` evaluated inside the loop over the 768k
  constants (interpreted). Hoisting a per-module `Bool` array makes the scan 1.8 s; `collectAxioms` on 5000 of the
  13262 QuiverMutation constants takes 19 ms (imported constants have precomputed axiom data). Plan: parts use the
  hoisted (semantically identical) check.
* (3) Dedupe plan: real proofs stay in UnitAlgoRun (`rankOn_mutate_src`, `rankOn_insert_sink`, `posDefZ_start`,
  which name the ranking / allow any positivity hypothesis); UnitGlue's `rank_mutate_source`, `rank_insert_sink`,
  `posDefZ_game` become corollaries (UnitGlue then imports UnitAlgoRun; no cycle). `posDefZ_final` already a
  corollary of `posDefZ_game`.
* (2) Done: `lean/Tests/Axioms1.lean` (129 `#print axioms`), `Axioms2.lean` (90), `Axioms3.lean` (hoisted
  `#check_no_axioms` + source scan); `lean/scripts/check_axioms.sh [k ...| F.lean]`. Runs: part 1 6 s OK, part 2 6 s
  OK, part 3 9 s OK (13262 constants, axioms [propext, Classical.choice, Quot.sound]; 290 files, no `axiom` line).
  Script tested on a scratch file with `sorry`, a custom axiom and an unknown constant: 6 problems, exit 1.
* (3) Now editing UnitGlue (import UnitAlgoRun; corollary proofs).
* (3) Done: UnitGlue imports UnitAlgoRun; `rank_mutate_source` (5 lines, Finset `univ.filter H`),
  `rank_insert_sink` (8 lines, applied to `H ∖ {d}`, since the glue form has no `d ∉ H` hypothesis) and
  `posDefZ_game` (1 line, with `pd_of_radAt`) are corollaries; `posDefZ_final` unchanged (already a corollary of
  `posDefZ_game`). Statements unchanged; pointer comments both ways. Reverse direction impossible: the UnitAlgoRun
  lemmas name the ranking (`Function.update r k (sup r + 1)`) or take an arbitrary positivity hypothesis.
* Rebuilt UnitGlue, UnitAlgo*, Decide{Conn,Comp,Top,P,Final}, root: OK, no warnings in edited files.
  Axiom check after the edits: part 1 129/129 OK, part 2 90/90 OK, part 3 OK (13259 constants, standard axioms;
  290 files, no `axiom` line).
