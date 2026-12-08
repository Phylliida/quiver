# FPA journal

## Goal
1. Note `docs/formalization-survey/fpst/EULER-NOTE.md`: combinatorial proof that coker E(t) is invariant under
   Casals' graded mutation (generality of his invariance theorem), explicit M(t) in GL_n(Z[t^{±1}]).
2. Lean in `lean/QuiverMutation/FPST/`: graded quiver data, E(t) over `LaurentPolynomial ℤ`, graded mutation,
   coker invariance (module iso), det invariance up to ±t^k, sequences; Casals lem:FN-comparison (trees, d=0:
   E = Uᵀ − tU); FPST rank invariants (r, δ) via `Inv.mutEquiv_rank`.
Rules: COMMON.md (no git writes, zero axioms, no transcripts, only my dirs).

## Current state
- Note DONE (fpst/EULER-NOTE.md), main messaged (main independently verified Thm A, 300/300).
- Lean core DONE, `lake build QuiverMutation.FPST.CheckAxioms` OK, all headline thms [propext, Classical.choice,
  Quot.sound]: Euler.lean (Thm A L/R, coker, det), Graded.lean (GradedQuiver, IsGradedMutL/R, B_eq, euler_eq,
  cokerEquiv, det, IsGradedMutSeq.invariance, GradedEquiv.invariance incl. gauge+relabel), Companion.lean
  (euler_descent, casals_FN_comparison(+_det), euler_eval_one, mutMat_eval_one), Topology.lean (fpst invariants).
- Bonus DONE: FPST/Proper.lean (isGradedMutL_descent, mutMat_descent, proper_companion_congr = FN Thm 7.1 one
  proper mutation from Thm A via eval at t=±1). CancelsTo refactored to function form P : GArrows (pairsDeg P i j =
  P i j + (P j i).map (1 - ·)). All 26 headline thms: standard axioms. Build OK.
- Warnings cleaned; note §8 maps note ↔ Lean. DONE; final report sent.

## Key math (memory)
- A_ij(t) = sum_{a:i->j} t^{d(a)} (arrow-degree generating fn). E = (1-t)I - A^T + t*bar(A). E = -t E^dagger.
- Left pre-mutation (Casals 2.x, AO 6.3): A'_ij = A_ij + A_ik A_kj (i,j != k), A'_kj = t bar A_jk, A'_ik = bar A_ki.
- Reduction = delete pairs x:i->j, y:j->i with d(x)+d(y)=1 = subtract T with T_ji = t bar T_ij; E(A-T)=E(A).
  (AO Thm 6.6 graded splitting + graded right-equiv preserves graded arrow multisets.)
- THEOREM: E(preMutL_k A - T) = M^dagger E(A) M, M = I + e_k w^T, w_j = bar A_kj (j != k), M_kk = -1.
  (also M_in: w_j = A_jk, M_kk = -t.) Right mutation: M_kk = -1/t (out) / -1 (in). Only needs A_kk = 0.
  det M = -1 => det E' = det E exactly. At t=1, M = Tang's Fmat k B, E(1) = B.
- Gauge h: A_ij -> t^{h j - h i} A_ij, E -> D E D^{-1}, D = diag t^{h i}.
- Descent grading d_sigma (deg 1 iff arrow goes down in order sigma): E = U_sigma^T - t U_sigma for ANY quiver
  (Casals lem:FN-comparison = acyclic/tree case where d=0). At a FN-proper vertex k (In<k<Out), left graded
  mutation of d_sigma = d_sigma' (k moved to end), M constant = Fmat => U' = F^T U F (FN thm:I-N-action).

## Plan (Lean)
- FPST/Euler.lean: Λ := LaurentPolynomial ℤ, tt := T 1, bar := invert, dagger, eulerMat A, preMutL k A, mutMat k A,
  IsBalanced, thm eulerMat_preMutL (A k k = 0), mutMat_mul_self, det_mutMat, coker equiv for P E Q, det.
- FPST/Graded.lean: GArrows n := Fin n → Fin n → Multiset ℤ, arrowPoly, preMutDeg, Cancel (via triples multiset),
  structure GradedQuiver (B skew, deg, card_deg = pos B), IsGradedMutL, B' = mutate, coker iso, det eq, sequences,
  gauge, relabel.
- FPST/Companion.lean: descent grading, E = Uᵀ − tU (companion from Roots.lean), Casals Lem 3.19; proper mutation
  => U' = Fᵀ U F (bonus).
- FPST/Topology.lean: fpstBranches, fpstDelta, mutation invariance via Inv.mutEquiv_rank.
- FPST/CheckAxioms.lean.

## Log
- 2026-12-07: journal created. Downloaded docs/papers/fomin-neville-2406.03604 (COQ-9.tex) and
  docs/papers/neville-2409.17832 (ATP.tex). Read Casals §1-4. Numbering: Casals Def 2.5 (degree one), 2.6 gauge,
  2.7 graded r.e., 2.8 hom. stabilization, 2.9 dilations, 2.13 left graded mutation, Rem 2.14 right, Thm 2.16;
  Prop 3.6 (E formula), Lem 3.7-3.9, Cor 3.10, Prop 3.12 (mutation-euler), Def 3.14, Cor 3.15, Lem 3.16, Lem 3.19
  (FN comparison); Thm 4.1, Cor 4.2, 4.3, Lem 4.7, Prop 4.12, Lem 4.15 (d_G descent grading). FPST Prop 4.8
  (top-inv-from-B), Def 4.2. FN Def 4.2 (U), Thm 7.1 (proper mutation congruence), Def 8.1 (Delta).
- EULER-NOTE.md written; SendMessage to main done.
- Lean files: FPST/Euler.lean (322), Graded.lean (462), Companion.lean (190), Proper.lean (259), Topology.lean (63),
  CheckAxioms.lean (36). Build: `lake build QuiverMutation.FPST.CheckAxioms` (succeeds, 26 thms standard axioms).
- Not formalized (no potentials in library): Lemma 2.3 (graded QP-mutation = pre-mutation minus balanced pairs, via
  AO Thm 6.6) and Casals' uniqueness results (Thm 4.1 etc.). No upstream edits needed.
