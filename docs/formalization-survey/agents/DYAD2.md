# DYAD2 journal

## Goal
Computable Lean `decideDyadic : Mat n → Bool` transcribing `decide(B)` of
`docs/dyadic-descent/src-zip/mutation_acyclic_dyadic.py` (writeup pages 3-4), and headline
`decideDyadic_iff : IsSkew B → (decideDyadic B = true ↔ MutationAcyclic B)`, standard axioms only.
Lean dir: `lean/QuiverMutation/DyadicDecide/` (headlines in `CheckAxioms.lean`).
Paper: `docs/dyadic-descent/DECIDE-SPEC.md`. DYAD1 owns `DyadicDescent/` (import Spec.lean only).

## Current state
2026-12-14: Phase 1 audit written: docs/dyadic-descent/DECIDE-SPEC.md (174 lines: map §1, unit ext = decideUnitC §2,
exact layer §3, heights §4, guarantee bridge to CapSetup §5, YES §6, DYAD1 interface §7, gaps/plan §8).
Phase-1 message sent to main. Next: Phase 2 Lean skeleton (components, is_acyclic, YES chain).

## Plan
1. Phase 1: DECIDE-SPEC.md map python fn -> Lean object/theorem; gaps.
2. Phase-1 status message to main.
3. Phase 2 Lean.

## Log
- 2026-12-14 start. Audit done. Key reuse: decideUnitC (=), two_test_iff_U, sgnAt_spec (a posteriori exact at YES),
  coxeter_conj_of_gram, charpoly_eq_of_conj, CapSetup/gvec_le/ratio_le/capEL_le, CapGeneric.sageS_sq_not_mem,
  PerronLimit.ellP_yp_ne_zero, E2E/A_TwoDecide decideConnN2_iff pattern (exists_acyclic_seed, compSys_of,
  isWild_of_not_psd, mutationAcyclic_of_le_two), DecideTop Comp.closure/subM.
