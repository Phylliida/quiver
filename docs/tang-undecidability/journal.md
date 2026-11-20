# Journal: formalizing Tang, "Undecidability of Quiver Mutation Equivalence" (arXiv 2611.00158v2)

## Current state (2026-11-20)
- User question: "what would it take to formalize this in Lean? We already have some stuff in quiver-mutation."
- Source extracted to session scratchpad (hexsrc/Quiver_Mutation.tex, 1271 lines). Read in full.
- Paper: Thm 1.1 mutation equivalence (up to relabeling) is r.e.-complete, even with a fixed all-even source.
  Thm 1.2 strongly NP-hard (reduction from X3C).
- Structure: §2 group theory (halting set K -> H -> Higman embedding G -> involution-generated G0 ->
  E, fibre product M ⊂ F×F (Mikhailova-type) -> ping-pong embedding F ⊂ Γ(4) ⊂ SL2(Z) -> reflections r_g in O(J), eq (membership));
  §3 W = *_m (C2×C2) acting by reflections on Gram D; faithfulness; stabilizer of S; eq (frame);
  §4 kernel-vector transport, charge conservation, commuting, Lemma 4.1 normalization;
  §5 Prop 5.1 core (pair moves); §6 4-vertex gadget fixing frozen–frozen block; §7 unfreezing via triangles + row gcd + primes;
  §8 assembly; §9 X3C reduction (growth/fork argument after Warkentin, defect vectors ℓ_R).

## Plan
1. Inventory existing Lean (quiver-mutation/lean): mutation defs, relabel, glue/components, E_k formula.
2. Inventory Mathlib (local copy): ping-pong, CoprodI normal form, PushoutI, HNNExtension, computability (RePred, ManyOneReducible, halting).
3. Quick literature check: any Lean/Coq formalization of Novikov–Boone / Higman embedding.
4. Write assessment (ASSESSMENT.md here) + answer user.

## Log
- 2026-11-20: started; paper read.
- 2026-11-20: inventory done.
  * Ours: Basic.lean (Mat, mutate, mutateSeq, relabel, relabel_mutate), ReflClass.MutEquiv (∃ ks π), Glue.lean
    (block-diag glue, mutateSeq_glue, disconnected_split), ConnMut (connectivity invariant), NZ.lean
    (mutate_eq_transpose_mul_mul = the E_k identity of Tang §4). decideME_iff needs MutationAcyclic B1 -> no clash
    with Tang (his classes are not mutation-acyclic).
  * Mathlib (local copy): CoprodI + ping-pong (lift_injective_of_ping_pong, FreeGroup.injective_lift_of_ping_pong),
    PushoutI normal form (of_injective), HNNExtension (of_injective, Britton's lemma), PresentedGroup,
    Group.IsFinitelyPresented, Computability: halting_problem, REPred, ManyOneReducible/Equiv.
    MISSING: Higman embedding, Novikov–Boone, any word-problem undecidability, P/NP / poly-time reductions.
  * Next: web search for existing formalizations of Novikov–Boone / Higman embedding / Cook–Levin in Lean.
- 2026-11-20: web: lean-lang.org/eval lists Novikov unsolvability + Boone–Higman (easy dir) as OPEN formalization
  problems (Mathlib has HNN/Britton, PresentedGroup, IsFinitelyPresented, computability, but no TM->group simulation).
  Complexitylib (SamuelSchlesinger, reservoir) has SAT/3SAT NP-complete on multi-tape TMs; no X3C.
  Read-through found no errors; terse spots: Prop 5.1 reverse induction bookkeeping, §9 excursion/block argument.
  Next: quick numeric sanity check (scratchpad) of §6 gadget table and §9 YES word on a tiny X3C instance; then ASSESSMENT.md.
- 2026-11-20: sanity checks passed (gadget ±8; §9 YES word exact on N=61 instance). ASSESSMENT.md written. User offered their Britton's lemma formalization (Mathlib already has Britton; useful only for Phase 2 — asked what else it contains). STOP POINT: awaiting user decisions (axiom choice, scope, workflow).
