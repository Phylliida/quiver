# ICEC journal

## Goal
Formalize ICE.md (orbit/): effective P ↦ B(P) (one forbidden index f, all others mutable,
arbitrary target) with labelled ice orbit Turing-equivalent to WP(P); then Σ⁰₃ corollary.
Phase 1: self-contained proof `docs/mutation-equivalence/orbit/ICEC-PROOF.md`, status msg to main.
Phase 2: Lean in `lean/QuiverMutation/IceComp/`, `CheckAxioms.lean`.

## Current state
2026-12-12: PHASE 1 DONE. `docs/mutation-equivalence/orbit/ICEC-PROOF.md` (515 lines, §§0-10) complete;
`check_icec.py` Parts A-E pass (Part B now checks (c1)-(c7) exactly as in the doc, L = 2e18(V+1)).
Status message sent to main. Next: Phase 2 Lean, start with IceComp/Defs.lean + Block.lean (Lemma 3.1).

## Plan
Phase 2 module plan in ICEC-PROOF.md §10 (Defs, Block, Gram, Eval, Tree, Escape, Compress, Refl, Amalgam,
Ext, Oracle, Main; ~12k lines). Lower bound first (needs all but growth/(I4)/search bound/WP(J) algorithm).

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
- check_icec.py written; Parts A-E pass (150 random runs, 705 later packet moves, all invariants).
- 2026-12-12 (after harness restart): writing ICEC-PROOF.md in chunks. Decisions: J = B0 + involutions s_d,
  B0 = G x Z^{k+2}, x = s_{d0}s_{d0'} in J (no free letter); E/Z = J (theta trivial on J since letters are
  involutions: theta(t)t == t^2 == 1 in J). Lattice Lambda hard-coded; parity subgroup Pi_X hard-coded.
  Ping-pong decoding: |phi(w)d|_1 >= prod(4|n_l|-1) >= |w| (exact proof, sets X_j = {|pc_j v|<|v_1|}).
  Evaluation lemma: E_i(z) = lam*Phi_i(z) w - Psi_i(z) u~ EXACTLY (rank-2 blocks); invariant (A) |z|_1<=C kappa,
  (B) |phi_t|>=kappa/2, |psi_t|<=delta*lam*|phi_t|. delta=1/(100H), C=32(H+1), L=2e18(V+1).
  Cond after first move is vacuous (all outsiders of a half-block lie in the arm towards H_i).
  Sigma3 corollary needs Boone's uniform degree construction: NOT in repo -> out of reach.
- Phase 2 estimate: very large (~15k lines; escape theorem + amalgam WP + central ext + oracle plumbing).
