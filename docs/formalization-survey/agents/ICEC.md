# ICEC journal

## Goal
Formalize ICE.md (orbit/): effective P ↦ B(P) (one forbidden index f, all others mutable,
arbitrary target) with labelled ice orbit Turing-equivalent to WP(P); then Σ⁰₃ corollary.
Phase 1: self-contained proof `docs/mutation-equivalence/orbit/ICEC-PROOF.md`, status msg to main.
Phase 2: Lean in `lean/QuiverMutation/IceComp/`, `CheckAxioms.lean`.

## Current state
2026-12-12: started. Read COMMON.md, ICE.md, RETURN.md, GATES §6.

## Plan
1. Read Lean context (IceSlice, Normalize, GMat, CEFam Turing/Sigma3, WordProblem defs, Tang compilers).
2. Check ICE.md §§1-5 in detail with exact arithmetic (python), find gaps.
3. Write ICEC-PROOF.md, message main.

## Log
- Read Lean context: `Tang/IceSlice.lean` defines `IceReach f B C` (reuse). CEFam: `chiP`, `Sigma3`,
  `Sigma3Complete`, `reducible_one_query`. Tang lower-bound machinery: `Tang/Membership.lean`
  (`isTrivial_iff_mem_N`, `mem_N_iff_mem_M`, `mem_M_iff_refl`), arbitrary alphabet `Tang/MembershipJ.lean`.
  Mathlib: `Monoid.PushoutI` normal forms (`Reduced.eq_empty_of_mem_range`), TuringDegree.
- KEY FINDING (group side): Tang's Lean T (`TW`: gens, subst relators, gen·relator, a_i=t_i s_i) gives
  E/Z = <Gen | r~, θ(r~)>, NOT G*free; its WP need not be ≤_T WP(G). Upper bound needs ICE's involution
  presentation J (θ trivial on involution letters). My variant: B = G × Z^{k+2}, J = B amalgamated with
  D∞ over <d> for d ∈ {(1,e0),(1,e0'),(1,e_i),(a_i,e_i)}; x := s_{d0} s_{d0'} (no free x letter);
  E/Z = J; WP(E) ≤ WP(J) by central-extension + fixed lattice; WP(J) ≤ WP(G) by amalgam normal forms.
- §3 escape argument re-derived and checked by hand (invariants: goodness, homogeneity of non-apex packets,
  Cond(q): b_{z y}>0 for movers y/stayers z in different arms, apex cross-sign constant, both-signs).
  Case analysis complete; see ICEC-PROOF.md once written.
- Phase 2 estimate: very large (~15k lines; escape theorem + amalgam WP + central ext + oracle plumbing).
