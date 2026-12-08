# COQ — Fomin–Neville COQ theory + Neville 2409.17832

## Goal
Formalize main theorems of Fomin–Neville "Cyclically ordered quivers" (arXiv 2406.03604) and
Neville arXiv 2409.17832 for skew-symmetric quivers, in full generality, std axioms, unconditional,
docstrings citing theorem numbers. Lean dir lean/QuiverMutation/COQ/, docs docs/formalization-survey/coq/.
Reuse: Wiggle.lean (fn_wiggle), ProperOrders.lean (thmP, InLambda, isTransport_of_inLambda', corR2),
SevenCycles.lean, BraidCompanion.lean (tau_companion), AnyClass.lean, CKWild/BraidOrbit.lean,
CK/Cor1.lean, FPST/Proper.lean (proper_companion_congr), FPST/Companion.lean.

## Current state
- 2026-12-07 (end of session): COMPLETE for the session. 14 files, 4548 lines in lean/QuiverMutation/COQ/,
  34 headline theorems, all std axioms (CheckAxioms.lean). Status table in docs/formalization-survey/coq/PLAN.md.
  Erratum FN Prop 5.6 (see Log). Not done: see PLAN.md "Not done".

## Plan
1. Read FN (COQ-9.tex, 8829 lines) and Neville (ATP.tex, 2538 lines); list main theorems in PLAN.md.
2. Survey existing Lean coverage.
3. Formalize.

## Log
- Read FN fully (sections 1-19) and Neville fully. PLAN.md written (docs/formalization-survey/coq/PLAN.md)
  with every main theorem + existing coverage + architecture.
- Numbering: FN Thm 2.16 = LP construction; uniqueness of totally proper = FN Thm 14.3 (prompt mislabels).
- Suspected erratum FN Prop 5.6: "resp." cases swapped (forward-path vertices v_{i-1}->v_i->v_{i+1}
  are proper iff wind < r-1; backward-path ones iff wind > 1-l). To verify numerically.
- KEY IDEAS:
  * wiggle equivalence of orders <=> eta_{o'} - eta_o is a coboundary on edges (fn_wiggle machinery:
    moves_of_pot; converse: eta_rotO, swaps keep eta).
  * Prop 6.4 in coboundary form: j lin-proper in o1,o2 (In<j<Out), g potential => same g works for
    moveLast o1 j, moveLast o2 j w.r.t. mu_j B (g constant on N(j) since eta_o(j,.)=0).
  * Prop 14.11 in linear form: reduce interior vertex of chordless cycle by proper mutation (moveLast);
    alternating cycle: sink mutation keeps wind; triangle via properness. Needs only my class def.
  * Lambda => proper (Lem 11.16 algorithm with j last; Case 1 gives chordless cycle with wind <= -1 not
    backward => contradicts Lambda; Case 2 moves S past k, SameOr => swaps).
  * Neville Thm 1.1: P(seed t, o) := eta_o - eta^{A_t} coboundary, eta^A(v,w)=sgn(b)[a>0]. One proper
    mutation at k (red case computed: g' = g + [.=k]); needs Seven sign rule at k-edges (from seedOrder:
    greens first, same-colour arrows forward) and aT_mutate. Lambda <=> P via cntA_chordless.
  * Neville Thm 4.5: Lambda nonempty => Out(v), In(v) acyclic (cone over oriented chordless cycle).
- DONE: COQ/Defs.lean (defs: keyRank/ofKey orders, CycOrd, IsProperAt, IsLinProperAt, rot, WMove,
  WEquiv, ProperInClass, IsProperCOQ, moveLast, PMStep, PMClass, TotallyProper, IsTotallyProperQuiver).
- DONE: COQ/WiggleClass.lean: IsPot, wEquiv_iff_pot, WEquiv.symm, IsCycle, wind_eq_of_wEquiv (Lem 3.7),
  fn_thm_2_14 (FN Thm 2.14 iff, order level), wEquiv_of_wind_chordless, InLambda.of_wEquiv,
  wEquiv_of_inLambda.
- NEXT: COQ/ProperMut.lean: rot positions, Rem 5.8 (cyclic proper -> rotation lin proper), Prop 6.4.
- DONE: COQ/ProperMut.lean: opos_rot(_iter), isProperAt_rot_iff, exists_rot_linProper (Rem 5.8),
  exists_linProper_of_properInClass, isPot_moveLast, fn_prop_6_4 (Prop 6.4), isProperAt_mutate,
  PMStep.reverse, PMClass.symm (Rem 6.2), PMClass.of_wEquiv. NOTE: PMStep constructors: `mutation`, `wig`
  (`mut` is a Lean keyword!).
- NEXT: COQ/CycleReduce.lean (generic reduce_last/source_last with wind+moveLast, triangle lemma),
  then COQ/TotallyProper.lean (Prop 14.11 -> Cor 14.12 -> Thm 14.3).
- DONE (std axioms verified): COQ/CycleReduce.lean (reduce_wind = Lem 14.10, source_wind, shiftW_wind),
  COQ/TotallyProper.lean (wind_triangle, fn_prop_14_11, fn_cor_14_12, fn_thm_14_3 = Thm 14.3,
  TotallyProper.exists_mutateSeq, of_pmClass). CheckAxioms.lean started.
- NEXT: COQ/LambdaProper.lean: InLambda B o -> IsProperCOQ B o (Lem 11.16 algorithm). Then Neville.
- DONE: COQ/LambdaProper.lean: isProperCOQ_of_inLambda (orders of Lambda are proper; Lem 11.16 algorithm:
  not_incReach (Case 1 via chordless_of_list + cyc_sum), lt_decrease (Case 2), properInClass_of_last).
- NEXT: COQ/Neville.lean: seed invariant P (eta_o - edgeT B A = coboundary), step lemma (abstract), Thm 1.1.
- DONE (std axioms): COQ/NevilleStep.lean (isPotA_step: abstract one-mutation step, core_arith),
  COQ/Neville.lean: neville_thm_1_1 [Ne Thm 1.1], neville_totallyProper_iff (MA: TP <-> Lambda),
  neville_rem_1_2 [Ne Rem 1.2 = FN Conj 15.9], neville_thm_4_5 (+ _of_lambda), SeedPot machinery.
- NEXT: COQ/Congruence.lean (Thm 7.1 general, Prop 4.4/4.5, Cor 7.5, Cor 8.6, Prop 8.11/8.12, Cor 14.2),
  then COQ/Braid.lean (Thm 19.1).
- DONE (std axioms): COQ/Congruence.lean: IntCongr (GL_n(Z) congruence, units), fn_prop_4_4, fn_prop_4_5,
  fn_thm_7_1 (Thm 7.1, whole PMClass), cosquare/IntConj, fn_lemma_4_8, fn_cor_7_5, alexPoly,
  fn_cor_8_6, alexPoly_eq_charpoly (eq 8.2), fn_prop_8_11 (eval form, t in Q nonzero), fn_prop_8_12,
  fn_cor_14_2.
- NEXT: COQ/Braid.lean: FN matrix braid action (Def 17.1, Rem 17.3, Def 17.4), LOQ action (Def 18.2,18.5),
  Prop 18.8 (rotation = sigma_{n-1}..sigma_1), Thm 19.1, link to CKWild.InBraidOrbit. Then Prop 19.19 gcd.
- IN PROGRESS: COQ/Braid.lean: DONE braidG/sigmaM/signJ/rhoM defs (FN Def 17.1, 17.4), LOQStep/LOQOrbit
  (Def 18.2/18.5; orbit = EqvGen of generators), sigmaM_apply, gramSeq_braidSig, gramSeq_braidRho,
  fn_prop_18_8 (cyclic shift in orbit). NEXT: mutation run: runVec (formula, a+j<p), labels by
  existential with formula, step via reflection involution + reverse sigma step; final Gram = companionAt
  (mutate k B) L_p (9-case check, signs from lin-properness); rot L_p = moveLast o k; then fn_thm_19_1.
- DONE (std axioms): COQ/Braid.lean complete: fn_prop_18_8, loqOrbit_mutation, loqOrbit_wMove,
  fn_thm_19_1 (Thm 19.1, LOQ form with FN's matrix action G U G^T). Lesson: omega ignores `False`
  hypotheses from split_ifs -> use `first | omega | contradiction`.
- NEXT (tier 2): trees (Prop 2.6 + A_n Alexander poly?), Cor 13.3 vortex, Prop 16.5 admissible,
  Prop 19.19 gcd, Cor 8.9 Alexander lattices, FN placement lemma (Def 6.1 all placements), erratum check.
- ERRATUM CONFIRMED (numerically, all n-cycle quivers n=3..6, script /tmp/coq/prop56.py): FN Prop 5.6
  as stated is false (both halves have the "resp." cases swapped; e.g. oriented 3-cycle in its own order:
  wind = 1-l = 1 yet every vertex is proper). Correct: v_{i-1}->v_i->v_{i+1} proper in class iff wind < r-1;
  v_{i-1}<-v_i<-v_{i+1} proper in class iff wind > 1-l. Prop 11.14 (symmetric) unaffected.
- DONE (std axioms): COQ/Extras.lean: IsForest, fn_prop_2_6 (Prop 2.6 for forests), forest_companion_congr,
  forest_isProperCOQ, ContainsVortex, cycOrd_wEquiv, fn_cor_13_3 (Cor 13.3), fn_prop_16_5 (Prop 16.5).
- NEXT: Prop 19.19 (gcd multiset on orbits), FN Def 6.1 placement lemma, Cor 8.9 Alexander lattices.
- PLAN (faithfulness of PMStep): COQ/Placement.lean: rotTo o j (key: pos-relative-to-j), fnPlace o j q
  (j inserted after first q clockwise successors), FNValid (Out within first q, In after), FNStep/FNClass;
  theorem pmClass_iff_fnClass. Lemmas: rotTo_rot (rotation invariant), valid placements SameOr,
  q* = n-1-opos o j gives IsPot with g = 1_{C u {j}} to moveLast.
- DONE (std axioms): COQ/Placement.lean: rotKey/rotTo, fnPlace, FNValid, FNStep/FNClass,
  pmClass_iff_fnClass (FN Def 6.1 all placements give the same class -> PMStep definition faithful).
- NEXT: Prop 19.19 gcd; maybe Cor 8.9 lattices; then final docs + report.
- FAITHFULNESS FIX (in progress): FN's B_n^± acts on U(n,Z); restrict LOQStep to unitriangular sources
  (constructor hyp `IsUnitri W`) so EqvGen classes = group orbits. Need lemmas: isUnitri_sigmaM (forward),
  isUnitri_of_sigmaM (reflect, given W k1 k = 0), isUnitri_rhoM; update fn_prop_18_8 / run / wMove proofs.
- DONE: LOQStep restricted to unitriangular sources (+ isUnitri_sigmaM, isUnitri_of_sigmaM, isUnitri_rhoM);
  all proofs updated; all 29 headline theorems std axioms (CheckAxioms.lean).
- DONE (std axioms): COQ/BraidGcd.lean: dGcd, dMulti (Def 19.18), dGcd_sigmaM, fn_prop_19_19 (Prop 19.19),
  dMulti_pmClass.
- DONE (std axioms): COQ/AlexLattice.lean: paramComp, minorSpan, alexLattice (Def 8.1), det_mul_expand,
  minorSpan_mul_le (Binet-Cauchy), fn_cor_8_8, fn_cor_8_9.
