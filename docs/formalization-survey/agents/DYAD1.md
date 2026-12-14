# DYAD1 journal

## Goal
Descent `_Frame(U, weights, error).reduce()` of the dyadic-descent writeup
(`docs/dyadic-descent/src-zip/writeup/dyadic-descent.tex`, `src-zip/mutation_acyclic_dyadic.py`):
Phase 1 paper `docs/dyadic-descent/DESCENT-PROOF.md` + `descent_check.py`; Phase 2 Lean in
`lean/QuiverMutation/DyadicDescent/` (Spec.lean first, headlines in CheckAxioms.lean).
DYAD2 (decision wrapper, `DyadicDecide/`) imports my files.

## Current state (2026-12-14, DONE)
ALL THREE HEADLINES PROVED, standard axioms only (`CheckAxioms.lean`):
- `reduceD_sound : SoundStmt` (Sound.lean), `reduceD_terminates : TerminatesStmt` (Fuel.lean),
  `reduceD_complete : CompleteStmt` (Complete.lean); ingredients route_lemma, strict_gap, sweepD_valid,
  guard_valid, twoinv_step, endpoint_perm.
- Interface (Spec.lean) = DYAD2's §7 with two agreed changes: Chamber has no `rad` (it is the hypothesis
  `err ≠ 0 → φ kills ker(U+Uᵀ)` of CompleteStmt), and CompleteStmt assumes `IsUnitri U`.
- Build: `lake build QuiverMutation.DyadicDescent.CheckAxioms` (and `.EvalTest`). Scratch probe retired to
  `lean/old/DyadicDescent/Scratch.lean`.
- descent_check.py: all checks pass (3 seeds × 1500).

## File map (import chain)
Spec → Int (crossing table) → Ghost (pair update, transport, rank-2 strings) → GhostInv (GInv, init,
destructuring) → GhostStep (swap/cross steps) → Sound (loop invariants, reduceD_sound) → Fuel (HInv, potential,
reduceD_terminates). Gap (strict gap), Route (route lemma via AdjDescent/ClassLevel + ST/Ext1 + ST/LES).
Valid (Chamber facts, kron_string, VInv, init) → ValidStep (VInv steps, shorterD_valid, crossCore_valid0) →
SweepPrep (nextPairD_low/nearest, route_contact) → SweepValid (LoopInv, advance) → SweepLoop (sweep_ctx,
interv, loop_valid) → SweepDone (Completed, sweepD_valid) → TwoSweep (TwoInv, guard_valid, twoinv_step) →
Complete (reduceLoop_valid, endpoint_perm, reduceD_complete). CheckAxioms, EvalTest.

## Lessons
- In files importing Route/TheoremA, write `ST.colMat` explicitly (root `colMat` shadows it).
- Never `cases right` on a `set` variable: use `rcases Bool.eq_false_or_eq_true right`.
- `crossCore {st with order := σ}` differs from `crossCore st` in the output's order: `crossCore_reorder`.

## Log
- 2026-12-14 start; library survey; Spec.lean (DYAD2 interface) built and sent; descent_check.py; DESCENT-PROOF.md.
- Phase-1 message sent; main approved library rep theory for the route lemma.
- Interface change (a) (rad → CompleteStmt hypothesis); IsUnitri U added to CompleteStmt; main notified.
- Int, Ghost, GhostInv, GhostStep, Sound (reduceD_sound ✓), Fuel (reduceD_terminates ✓), Route, Gap, Valid,
  ValidStep, SweepPrep, SweepValid, SweepLoop, SweepDone, TwoSweep, Complete (reduceD_complete ✓). Axioms checked.
