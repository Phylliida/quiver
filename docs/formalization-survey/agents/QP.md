# QP journal

## Goal
Formalize the combinatorial-algebraic core of DWZ I (arXiv 0704.0649) over a field `k`, in Lean, standard axioms,
unconditional (rules: COMMON.md; no git writes; no transcripts; only `lean/QuiverMutation/QP/`,
`docs/formalization-survey/qp/`, this journal):
1. complete path algebras (loops/2-cycles allowed), potentials up to cyclic equivalence, cyclic derivatives,
   Jacobian ideal, right-equivalence;
2. splitting theorem DWZ Thm 4.6 (existence + uniqueness), Prop 4.5, Prop 4.9;
3. pre-mutation / mutation (DWZ §5), Thm 5.2 (well-defined), Thm 5.7 (involutive);
4. graded version (AO = Amiot–Oppermann arXiv 1003.4916, §6.3: Def 6.?, graded splitting Thm 6.6) and the payoff:
   graded left QP-mutation ⇒ `QuiverMutation.FPST.IsGradedMutL` (FPST/Graded.lean), so Casals' invariance holds
   for graded QP-mutation itself.
Phase 1: blueprint `docs/formalization-survey/qp/BLUEPRINT.md`, message main. Phase 2: formalize.

## Current state
- 2026-12-07: papers downloaded: `docs/papers/dwz-I-0704.0649/main.tex`, `docs/papers/amiot-oppermann-1003.4916/main.tex`.
  Read DWZ §2–§5 + appendix, AO §6.3. Blueprint DONE + sent to main (committed by coordinator). Phase 2 M1 started.
- BUILT (lake build OK): QP/Path.lean (Quiv, IsPath, Path, take/drop/comp, pathsLT), QP/CPA.lean (CPA ring+algebra,
  single/ev/arr, single_mul_single, coeff_single_mul, M n filtration, trunc, Cont, eq_of_cont (continuity principle),
  lenComp, sumSeq, limSeq), QP/Subst.lean (SubstData, hom, automatic continuity map_M_one/map_M/eq_hom, alg_ext,
  comp/comp_hom, linPart, linPart_comp, IsUnitri, unitri_approx, bijective_of_approx, ofMatrix, bijective_iff =
  DWZ Prop 2.4).
- BUILT: Closure.lean (cl, clSub, clIdeal, Cont.map_cl, sumSeq_mem, limSeq_mem), Grading.lean (Path.deg, IsHomog,
  homComp, IsGradedMap, SubstData.IsGraded, hom_homComp, gradedPart, isGradedMap_symm), Cyclic.lean (IsCyc, rot,
  orbit, rep, IsPot, cycGen, CycEquiv = Def 3.2, osum, cycEquiv_iff_osum, cder, cder_eq_of_cycEquiv = Prop 3.3,
  jac, JacAlg, osum_mul_comm, IsCorner, cycEquiv_mul_comm (Prop 3.5 content), IsPot.map, CycEquiv.map),
  QP.lean (NoLoops, GQP, GRightEquiv refl/symm/trans, Quiv.sum, inlData/inrData, GQP.sum, IsTrivial, IsReduced,
  gArrows, card_le_of_block, gArrows_eq_of_iso/RightEquiv, gArrows_sum, card_trivial_block).
- BUILT: Cyclic.lean += pushF, cycEquiv_pushF (rotation-choice push-forward ~ S). PreMut.lean (NoTwoCycleAt,
  PreMutArr = old ⊕ comp(b,a) ⊕ a* ⊕ b*, pmHd/pmTl/pmDeg ra rb, preMutQuiv_noLoops, expandArr/expandPath, rotOff,
  bracket, deltaPath/delta, GQP.preMut/preMutL/preMutR, GQP.IsGradedMutL/R relations, gArrows_preMut),
  Casals.lean (gArrows_preMutL/R, gArrows_trivial (balanced pairs), GQP.IsGradedMutL.fpst / IsGradedMutR.fpst =
  PAYOFF, .euler_eq/.cokerEquiv/.det_euler, Quiv.TwoAcyclic, GQP.toGradedQuiver), CheckAxioms.lean (15 thms, all
  [propext, Classical.choice, Quot.sound]). `lake build QuiverMutation.QP.CheckAxioms` OK.
- NEXT (M5 splitting existence): tools T1 relabel iso, T2 ⊕ of graded r.e., T3 assoc, T5 trivial⊕trivial, T6 empty
  trivial QP, pair QP (a:j→i,b:i→j, S=ab), T7 explicit change of arrows (A = Σ c(x,b)/c x, B = Σ c(a,y) y, explicit
  inverse), T8 one-pair Lemma 4.7 (decomp via pushF ρ "a to front else b to back", stripL/stripR/avoid; Lemma 4.8
  with depth n (not doubling); limit Φ_∞ via limSeq of arrow images; hom_sub_mem_of_close), then strong induction on
  card arrows. Dims statement (A_triv = ∂S^(2)) after chain rule.

## Plan
See BLUEPRINT.md (milestones M1–M7).
- COORDINATOR REQUIREMENT (2026-12-07): every claimed DWZ/AO theorem (Thm 4.6 + uniqueness, Thm 5.2, Thm 5.7,
  AO Thm 6.6) must ALSO be stated in Lean in DWZ's/AO's own setting with condition (4.2) imposed (via the
  canonical-representative lemma), docstrings citing theorem numbers, alongside the generalized versions.

## Key facts (memory)
- DWZ numbering (shared counter): Prop 2.4 (homs ↔ (φ1, φ2), iso iff φ1 iso), Def 2.5 (change of arrows,
  unitriangular, depth), Def 3.1 (cyclic part, potentials, ∂_ξ, J(S), P(A,S)), Def 3.2 cyclic equivalence, Prop 3.3,
  Def 3.4 trace space, Prop 3.5, Prop 3.7 (φ(J(S)) = J(φ S)), Lemma 3.8 Leibniz, Lemma 3.9 chain rule; Def 4.1 QP
  (no loops (4.1), no cyclically equivalent repeats (4.2)), Def 4.2 right-equivalence, Def 4.3 trivial, Prop 4.4
  (trivial normal form), Prop 4.5 (Jacobian algebra invariant under ⊕ trivial), Thm 4.6 splitting, Lemma 4.7, 4.8
  (d-split → 2d-split), Prop 4.9 (cancel trivial), Prop 4.10 (S'−S ∈ J(S)² ⇒ r.e.), Lemma 4.11 (NC Taylor),
  Lemma 4.12 (tr-IJ; appendix), Def 4.13 reduced part; §5: (5.1) k on no 2-cycle, (5.2) no cyclic path of S starts
  at k, Prop 5.1, Thm 5.2, Lemma 5.3 (extension to Â), Cor 5.4, Def 5.5 mutation, Thm 5.7 involutive.
- DWZ path convention: a₁⋯a_d with t(a_p) = h(a_{p+1}); path from t(a_d) to h(a₁); ∂_a(a₁⋯a_d) =
  Σ_{a_p = a} a_{p+1}⋯a_d a₁⋯a_{p−1} (an element of e_{t a} R⟨⟨A⟩⟩ e_{h a}).
- AO Def (left graded pre-mutation, vertex i, degree r): d([ba]) = d b + d a, d(a*) = r − d a (a into i),
  d(b*) = −d b (b out of i); graded r.e. = iso of G-graded algebras fixing kQ₀ with φ(W) cyc.equiv W'.
  AO Thm 6.6 (graded splitting) — "the right equivalence constructed in [DWZ, Lemma 4.8] is graded".
- FPST: `GradedQuiver n` = skew B + deg multisets with #deg i j = [B i j]₊ (so 2-acyclic); `IsGradedMutL k G G'`
  := `CancelsTo (preMutDegL k G.deg) G'.deg`, CancelsTo D D' := ∃ P, ∀ i j, D i j = D' i j + pairsDeg P i j,
  pairsDeg P i j = P i j + (P j i).map (1 − ·). Arrows i → j means source i, target j.

## Log
- 2026-12-07: journal created; papers downloaded and read (DWZ §2–5, appendix; AO §6.3; FPST/Graded.lean;
  EULER-NOTE §2).
