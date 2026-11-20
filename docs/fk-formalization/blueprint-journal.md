# FK blueprint journal

## 2026-11-20 start
- Task: plan removal of axiom `fuKeller_gvec_mutation`. Deliverable docs/fk-formalization/BLUEPRINT.md.
- Step 1: read lean/README.md, AXIOMS.md, Axioms/FuKeller.lean, ClusterAlg.lean, ClusterDegree.lean, GMat.lean, ClusterCat.lean; grep uses.
- Read README, AXIOMS, Axioms/FuKeller, ClusterAlg, ClusterDegree, GMat, FuKeller, ClusterIndex, FKChain.
- KEY FINDING 1: axiom used exactly once: `hasGVecAt_backFrom` (FKChain.lean), only consumer `backFrom_neg_round`:
  `backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l` -- a PURELY COMBINATORIAL
  statement on integer matrices. Used in `lemmaD_of_index` (ClusterIndex.lean).
  Equivalent to G-matrix change-of-initial-seed (NZ (1.13)-type) iterated along a path from acyclic -B0.
- Next: read NZ paper (docs/papers/nakanishi-zelevinsky-1101.3736), LeftEnd.lean, NegPattern.lean, ClusterCat.lean.
- SCOPE CHANGE (coordinator, from user): Route A only (formalize a literature proof of the axiom's exact
  statement). Skip Route B. Keep Q1 brief.
- Next: read FZ IV §6-7 (ca4.tex) around Conj 7.12, NZ main.tex §1-§4 to find a combinatorial proof.
- FZ IV: Prop 6.6 (eq:g-transition, unconditional, with h'_k), Prop 6.8 (g_k = h_k - h'_k), Conj 6.14 (h'_k=-[g_k]_+),
  Remark 7.14: 7.12 for cluster vars <= Conj 6.14. Def 7.10/Prop 7.8: g_t(z) in one algebra.
- NZ: Thm 1.2 (G^T C = I; C^{B;t0}_t = (C^{-B_t;t}_{t0})^{-1}) under sign-coherence FOR ALL ROOTS; Prop 4.2(v)=Conj 7.12
  proof: transpose + (G-C-opposite) + right-end C recursion. Needs coherence of patterns rooted at NON-acyclic seeds.
- ISSUE: Lean has sign-coherence only for upper-labelled acyclic roots. Need re-rooted coherence. Checking RS frameworks.
- Reasoning: in every formulation (FZ Rem 7.14 via Conj 6.14 h_k=min(0,g_k); NZ 4.2(v) via G-C-opposite),
  Conj 7.12 for pair (t, mu_l t) needs data of the pattern ROOTED AT t (non-acyclic). Consumer identity
  backFrom gMut B p e_l = gmat B p e_l is NZ (G-C-opposite) (G^{B;t0}_t)^T = C^{-B_t;t}_{t0} + coherence of the
  pattern rooted at t along reversed path. LeftEnd.lean has NZ Prop 1.4 at a source (hyp: row k of G coherent).
- Next: survey ST/ machinery (docs/st-formalization/BLUEPRINT.md, PROGRESS.md) for what could give re-rooted coherence.
- Conclusion so far: Route A must go through patterns rooted at non-acyclic seeds. Plan = Phase I (NZ + bridge,
  conditional on AllRootsSC for classes of B0 and -B0) + Phase II (AllRootsSC itself: DWZ II/GHKK/Plamondon/
  categorical; no cheap proof known). Bridge design: field endomorphism Phi'_t (x_i->x_{i;t}, y_j->y^{c^t_j}),
  separation (Phi' maps x's to x's times y-monomials and yhat to yhat), uniqueness via hasGVecAt_init_unique.
- Next: fetch DWZ II source (0904.0676) to cite theorem numbers; check fetch.sh format.
- Downloaded DWZ II (docs/papers/dwz-0904.0676/main.tex): Thm 1.7 (th:fg-conjectures) = FZ Conj 5.4,5.5,6.13,7.10,7.12
  for skew-symmetric B; proof of 7.12 via QP reps + E-invariant (no Euler chars for g-part), needs DWZ I. Heavy.
- Gap statement chosen: SCAll = SC of c-vectors for every skew-symmetric mutation-acyclic initial matrix
  (covers B0 and -B0 classes). FZ IV Prop 5.6 (ii') <=> constant term 1.
- Next: Lean probe of Mathlib API for transport endomorphism (AddMonoidAlgebra.lift, IsFractionRing.lift).
- Lean API probe OK (AddMonoidAlgebra.lift, IsFractionRing.lift exist). Plan for transport: one-step substitution
  sigma_k defined on Localization.Away E (involution => injective), then IsFractionRing.lift.
- Next: Python numerics (scratchpad/nzcheck.py) to validate list-orientation of (C-C-opposite), left-end, P3, (spade)
  exactly in Lean conventions (seedOf, gmat with sgnCol, gMut, backFrom).
- Numerics (scratchpad/nzcheck.py, 1600 cases, ranks 3-4, roots in classes of R and -R incl. non-acyclic):
  all pass in Lean conventions: (I) C(R,q)*C(-B_t,q.reverse)=1; (II) C(mutate k R,k::q)=leftE eps k R*C(R,q),
  eps=sgnCol(oppC) k = sign of row k of gmat R q; row-SC of G; P3 gmat(mutate k R)(k::q) col = gMut R k (gmat R q col);
  (spade) backFrom gMut R q e_l = gmat R q col l.
- Numbering check (arXiv ca4.tex): Def 7.9 = g-vectors (project cites "Def 7.10": off by one), Conj 7.10 = basis,
  Prop 7.8 uniqueness, Conj 7.12, Rem 7.13 (7.12 <= 6.10 + 6.13), Prop 6.8 transition with h'_k, Prop 6.9 g_k=h_k-h'_k,
  Conj 6.10 (h'_k=-[g_k]_+), Conj 6.13 row-SC, Thm 3.7 separation, Prop 3.9 yhat mutation, Prop 5.6 SC<=>CT1.
  NZ: Thm 1.2 = (1.11) G-C-inverse, (1.12) C-C-opposite, (1.13) G-C-opposite; Prop 1.3 right end (1.15); Prop 1.4 left end (1.16); Prop 4.2.
- Bridge simplification: clusSubst (x_i -> x_{i;ks}) exists unconditionally => all cluster variables/exch nonzero for free.
- Plamondon 1004.0830 also proves 5.4/6.13/7.10/7.12 (generalized cluster categories): heavy.
- Next: append NZ + DWZ to docs/papers/README.md and fetch.sh; write BLUEPRINT.md.
- Papers README/fetch.sh appended (NZ, DWZ II) under a separate table header.
- Decided milestone layout: M1 RootSC basics, M2 general-k left-end algebra, M3 NZ section-3 induction
  (C-C-opposite + left end + row-SC), M4 7.12 G-form + (spade) + backFrom_neg_round_of_SC, M5 transport
  endomorphisms (unconditional nonvanishing of cluster variables as by-product), M6 separation/transport/uniqueness
  + fuKeller_gvec_mutation_of_SC (hyp SCBoth B0 only; hacyc not needed), M7 swap (options A/B/C). Phase II separate.
- Writing BLUEPRINT.md now.
- BLUEPRINT.md written (sections 0-9). Verified M3 induction orientation by hand against Lean defs
  (oppC, rowE_neg, mutate_neg, mutateSeq_append_reverse). DWZ II numbering: Conj 1.1-1.6, Thm 1.7 confirmed.
- Done. Files touched: docs/fk-formalization/{BLUEPRINT.md,blueprint-journal.md}, appended docs/papers/{README.md,fetch.sh},
  new docs/papers/dwz-0904.0676/{source.gz,main.tex}. No Lean files edited; no commit.
