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
- BUILT: Embed.lean (Path.mapArr, embData + coeff_emb/coeff_emb_map/exists_mapArr, cder_emb,
  cder_emb_of_not_range, lenComp_emb, GRightEquiv.of_data/of_bijective/of_relabel, sumData, GRightEquiv.data/sum,
  assocData/commData, GRightEquiv.sum_assoc/sum_comm, Quiv.empty, GQP.empty (+trivial, reduced),
  GRightEquiv.empty_sum, cder_arr_mul_arr, GQP.sum_S). hom_apply no longer @[simp].
- SPLIT PLAN (refined, avoids bilinear-form bookkeeping): one pair (a,b) with c := osum S [a,b] ≠ 0:
  (1) T₀ = pushF ρ S = a U + V b + S' (ρ: rotate first a to front, else b to back; U = stripL a, V = strip b from
  right on paths without a, S' = avoid-part); T₀(ab) = osum S [ab] = c (since T₀[ba] = 0).
  (2) A' := lenComp 1 V (avoids a,b), B'' := lenComp 1 U - c b (avoids a,b); ψ: a ↦ a - A'/c, b ↦ (b - B'')/c,
  explicit inverse φ: a ↦ a + A'/c, b ↦ c b + B''. ψ(T₀) = ab + a ψU₂ + (ψV₂/c) b + R, R = [S' - (A'/c)B''] + M3.
  (3) decompose R (its quadratic part avoids a,b ⇒ U_R,V_R ∈ M2) ⇒ 1-split form.
  (4) Lemma 4.8 with depth d → d+1, limit Φ_∞ (limSeq of arrow images, unitriangular ⇒ bijective).
  (5) relabel Q ≅ pairQuiv ⊕ Q'' (Q'' = arrows ≠ a,b), strong induction on card arrows; base: all quadratic
  orbit sums 0 ⇒ S ~ S - S⁽²⁾ reduced, Pt = empty.
- BUILT: Decomp.lean (take_one/drop_last path lemmas, rho, rho_head/last, stripA/stripB/avoidPart, Avoids,
  pushF_rho_support, decomp_eq = normal form (4.5), part properties, pushF_coeff_eq_zero, IsPot.mem_M_two),
  Limits.lean (hom_sub_mem_of_close, IsDepth, depth_approx = (2.5), hom_eq_self_of_avoids, limData),
  Split.lean (IsCorner/Avoids algebra, abSubst, SplitData, SplitData.step = Lemma 4.8, SplitData.limit = Lemma 4.7).
- BUILT: Split.lean += pathAB, pushF_coeff_pathAB, pairStep, onePair. SplitThm.lean (isTrivial_sum_aux,
  GQP.IsTrivial.sum, isPot/lenComp_arr_mul_arr, pairQuiv (abbrev), pairQP (+trivial), Quiv.erase2, eraseEmb,
  pullback2, splitEquiv, relabel_pair, cycEquiv_sub_lenComp_two, GQP.exists_split = SPLITTING EXISTENCE (graded,
  generalized QPs) — axioms OK.
- BUILT: Canonical.lean (NoCycRepeats = DWZ (4.2), canon = pushF rep, canon_cycEquiv/isPot/homog/noCycRepeats/
  lenComp, GQP.exists_isGradedMutL/R = existence of graded QP-mutation, payoff non-vacuous).
- BUILT: Calc.lean (count_iterate_symm, cder_single_cyc = path formula (3.1), cder_single_not_cyc, extLin, boxT,
  boxD, boxDLin', boxD_mem_cl, cder_single_mul_single, cder_mul = LEMMA 3.8, boxT_single_comp, boxD_mul (Δ of
  product), boxD_mul_ev_of_corner, Cont.sum, SubstData.boxD_pathImg, cder_pathImg_not_cyc, cder_hom = LEMMA 3.9,
  jac_le_comap, mem_jac_iff_map = PROP 3.7). All axioms OK. Total QP ≈ 7k lines.
- BUILT: ML.lean (MX, trunc, IsClosedX, ContX, antitone_stabilizes, stab, image_closed = Mittag-Leffler image lemma,
  index type ι general), Trace.lean (commSpan, Ccomm = {𝒜,𝒜}, Ccyc, diag, diag_comm_mem (via osum_mul_comm),
  diag_Ccomm, Ccyc_le_Ccomm, cycEquiv_iff_mem_Ccomm = PROP 3.5, diag_mul_corner, tr_IJ = LEMMA 4.12).
- BUILT: Trace.lean refactored (Zsp, Lsp, Wsp, Wsp_closed, Ccomm_le_Wsp, mul_mem_Wsp, cycEquiv_of_mem_Wsp, tr_IJ);
  Unique.lean (isCorner_cder, jac_le_M, sqSet, Ksp, boxD_mem_Ksp, idealSub, Ksp_le, cder_sq_mem, addMIdeal,
  jac_le_of, jac_eq_of_sq = PROP 4.10(1); pathImg_sub_single (telescoping), theta_single_mem, theta_mem = LEMMA 4.11;
  hom_sub_mem_ideal, plusData; graded: homCompLin, homComp_of_homog, homComp_mul_homog, homComp_Ccyc, isHomog_cder,
  homComp_jac, graded_refine; interM, Good, Ccomm_map, step410, rightEquiv_of_sq = PROP 4.10(2) graded).
- PLAN Prop 4.9 (simplified vs DWZ): p = projection killing C-arrows (SubstData), ι, κ inclusions.
  (a) J(ιS+κT) = p⁻¹ J(S); (b) φ J(S+T) = J(S'+T) (Prop 3.7); (c) pφ(κc) ∈ J(S'); (d) ψ = p∘φ∘ι bijective:
  linPart block triangular (L(inr c, inl a) = 0 since pφκc ∈ M2), det_fromBlocks; (e) S' ~ ψS + y, y = pφ(κT) =
  Σ T(p) pφκc₁ pφκc₂ ∈ span J(S')²; (g) Prop 4.10(2) based at S' gives Φ with ΦS' ~ ψS; done.
  Then U1 (Pm_{φS} = Lᵀ Pm_S L via degree-1 chain rule), U2 (rank per block ⇒ gArrows of trivial parts equal),
  U3 (two trivial potentials on same graded quiver r.e., block inverse), assembly, Prop 4.5, faithful (4.2) versions.
- (old) PLAN Lemma 4.11 / Prop 4.10 (detailed):
  * refactor tr_IJ: W I f := image of I^N × Ccomm under (b,c) ↦ Σ b_a f_a + c (closed by ML); mul_mem_W (x∈I,y∈J);
    Ccomm ≤ W; cycEquiv_of_mem_W (potential in W ⇒ ~ Σ b f, b ∈ I corner).
  * Lemma 4.11 core: φ(c) = c + b_c, b_c ∈ M(n+1) ∩ J; Θ(S) = φS - S - Σ_a b_a ∂_a S. Telescoping in path form:
    pathImg_φ p - single p = Σ_{i<len} Σ_c [(p.drop i).take 1 = ofArr c] pathImg_φ(p.take i) * b c * single(p.drop(i+1));
    Σ_a b_a ∂_a p = Σ_i Σ_c [..] b_c single(p.drop(i+1)) single(p.take i) (rot^i p = (p.drop i).comp (p.take i));
    term = [single(take i), b_c single(drop(i+1))] + [D_i b_c, A_i] + A_i D_i b_c, D_i = pathImg_φ(take i) - single(take i)
    ∈ J ∩ M(i+n), A_i = single(drop(i+1)) ∈ M(len-i-1) ⇒ A_i D_i ∈ M(n+2) for len ≥ 3. Extend by continuity (S ∈ M3).
  * Prop 4.10(1): K := cl(span{u v, v u : u ∈ M1, v ∈ J}); cder a (cl span JJ) ⊆ K (Leibniz + boxD on paths of len ≥ 2);
    J' ⊆ J; J ⊆ J' + M n by induction (G = J' + M(n+1) closed ideal ⊇ generators).
  * Prop 4.10(2): b_{n} sequence via tr_IJ with I = M(n+2) ∩ J; graded version via homComp (J graded).
- (old) NEXT: Prop 3.5 with ALL commutators (Ccomm = cl span {XY-YX}; diag projection Σ e_i z e_i maps commutators into
  C = cl span cycGen); ML image lemma for X = Fin m → CPA (truncations to Fin m × pathsLT N → k, finrank
  stabilization, compatible choice by Nat.rec); Lemma 4.12; Lemma 4.11; Prop 4.10; Prop 4.9; Prop 4.5; dims;
  uniqueness; faithful (4.2) versions; then §5.
- (old) NEXT M6 (calculus + uniqueness), plan:
  (1) Calc.lean: cutPath c k := (rot^[k] c).drop 1; cder_single (c cyclic): cder a (single c) =
      Σ_{k<len c} [ (rot^k c).take 1 = ofArr a ] single (cutPath c k)  (bijection r ↦ (L-r)%L between
      {r : rot^r (cons a q) = c} and {k : rot^k c = cons a q}); extLin (extension with offset); boxD a u g
      (= Δ_a(u)□g: Σ_p u_p Σ_{k: p_k=a} single(p.drop(k+1)) * g * single(p.take k)); Leibniz (holds for ALL f g, no
      corner hyp.): cder a (f*g) = boxD a f g + boxD a g f; boxD a (y*z) g = boxD a y (z*g) + boxD a z (g*y);
      chain rule ∂_{a'}(φS) = Σ_a boxD a' (φ a) (φ ∂_a S); boxD a u g ∈ cl(ideal g); Prop 3.7 φ(J S)=J(φ S).
  (2) dims: Mx_S(a,b) = coeff of b in ∂_a S; transforms by linear part; rank per block = #trivial arrows.
  (3) Closure.lean ML image lemma; Lemma 4.12; Lemma 4.11 (telescoping); Prop 4.10; Prop 4.9; Prop 4.5;
      uniqueness in Thm 4.6; faithful (4.2) restatements (use canon).
  (4) §5: Thm 5.2 (Q̂, ι, Lemma 5.3), Thm 5.7.
- (old) NEXT (M5 splitting existence): tools T1 relabel iso, T2 ⊕ of graded r.e., T3 assoc, T5 trivial⊕trivial, T6 empty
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

# QP2 (continuation agent, 2026-12-07)
## QP2 Current state (2026-12-07, FINAL)
- GOAL COMPLETE, all built, `lake build QuiverMutation.QP.CheckAxioms` OK, 64 theorems checked, all
  [propext, Classical.choice, Quot.sound]; no sorry/axiom.
- §4: Prop 4.9 (GRightEquiv.cancel_trivial, Cancel.lean), Prop 4.4 (GQP.IsTrivial.exists_std), Thm 4.6 uniqueness
  (GQP.split_unique, SplitUnique.lean; tdim invariant TrivDim.lean), faithful (4.2) + A_triv = ∂S⁽²⁾
  (GQP.splitting_theorem, GQP.cancel_trivial_DWZ, DWZ.lean).
- §5: Thm 5.2 (GRightEquiv.preMut; Brk.lean, Strip.lean, MutWellDef.lean), Cor 5.4 (IsGradedMutL/R.rightEquiv),
  Prop 5.1 (preMut_sum_away), Thm 5.7 (mutation_involutive_raw, GQP.IsGradedMutL/R.involutive; Invol*.lean),
  faithful forms GQP.preMut_rightEquiv_DWZ, GQP.mutation_DWZ, GQP.mutation_involutive_DWZ (DWZ5.lean).
## QP2 Log
- QP2 PLAN (file QP/Cancel.lean = Prop 4.9): order T.sum P (κ = inlData, ι = inrData), projection p : SubstData
  (Qc.sum Q) Q (inl ↦ 0, inr ↦ arr). From GRightEquiv.data get x,y. (c) κ(arr c) ∈ jac(κT+ιS) (T trivial,
  cder_emb/_of_not_range); x maps jac(κT+ιS) into jac(κT+ιS') (mem_jac_iff_map + cder_eq_of_cycEquiv); p maps
  jac(κT+ιS') into jac S' (jac_le_of with I = comap, closed). ψ := comp p (comp x ι). linPart: (comp p x).x (inl c)
  ∈ M2 ⇒ L(inl c)(inr a) = 0 ⇒ L = fromBlocks _ 0 _ L22, det ⇒ L22 invertible, ψ.linPart = L22 ⇒ bijective.
  y := pxκT ∈ span sqSet (eq_sum_single_mul_stripL with n=2). rightEquiv_of_sq based at S'. GQP.repot helper.
  THEN uniqueness: tdim (finrank of block proj. of lenComp 1 '' jac) invariant; IsStd (sums of pairQPs) + uniqueness
  of standard trivial QPs by extraction induction; relabel from gArrows equality; assembly.
- 2026-12-07 QP2: BUILT QP/Cancel.lean: GQP.repot, jac_congr, hom_eq_zero_of_x, isClosedSet_comap, hom_mem_of_jac,
  projData (+_inr/_inl/isGraded/linPart), linPart_inrData, sum_arr_sum, cder_sum_inl/inr,
  GRightEquiv.cancel_trivial = DWZ PROP 4.9 (graded; S need not be reduced). Lessons: Quiv.sum instance paths break
  `rw` — use `let L' : Matrix (A ⊕ B) .. := ..` ascriptions, `show`, `split_ifs` instead of if_pos/if_neg.
- QP2 PLAN uniqueness (detailed):
  (S) SplitThm.lean: inductive IsStd (empty | (pairQP ..).sum P); exists_split_std (old proof, Pt standard);
      exists_split derived (IsStd.isTrivial).
  (D) TrivDim.lean: Dsp S := (jac S).map lenComp1; blk d i j g z := ev j * homComp d g z * ev i (arrows i→j);
      tdim P i j g := finrank (map blk (Dsp P.S)). Invariance via Prop 3.7 (mem_jac_iff_map), Λ := lenComp1 ∘ φ,
      lenComp1 (φ z) = Λ(lenComp1 z) for z ∈ M1, blk'∘Λ = Λ∘blk, Λ'Λ = id on degree-1 ⇒ finrank equal (map_le both
      ways; finite-dim since ⊆ span arr). Sum: Dsp(κSt+ιSr) = span arr∘inl (⊆ via closed ideal
      I = {z ∈ M1 | coeff (inr a) = 0}); finrank of block = card (lin. indep. of arrows) = count gArrows Pt.
  (U) StdUnique: swap pair, extract lemma, std_unique by induction; triv ≅ std (exists_split_std + tdim ⇒
      reduced part has no arrows ⇒ ≅ empty). Assembly: tdim ⇒ gArrows Pt = Pt'; cancel ⇒ gArrows Pr = Pr';
      relabel Pr' to Pr.Q (equiv from gArrows equality, sigma fibers); cancel_trivial.
- QP2: SplitThm += GQP.IsStd, IsStd.isTrivial, exists_split_std (exists_split derived). BUILT TrivDim.lean part 1:
  lenCompLin, lenComp_one_hom, lenComp_one_eq_sum, linearIndependent_arr, blkLin (+coeff, lenComp/hom commute),
  Dsp, tdim, tdim_eq_of_rightEquiv (invariance). Next: tdim_sum via projData (p z ∈ jac Sr ⊆ M2 ⇒ inr-coeffs 0).
- QP2: BUILT TrivDim.lean complete: inl_arr_mem_jac, proj_mem_jac, coeff_proj_ofArr, Dsp_sum, tdim_sum (= count of
  arrows of trivial part), tdim_trivial. Next: SplitUnique.lean (pair swap, extract, std_unique, triv_std,
  exists_relabel_of_gArrows_eq, GQP.split_unique).
- 2026-12-07 QP2: BUILT SplitUnique.lean: mem_gArrows, gArrows_empty, mem_gArrows_pair, pairQP_swap, IsStd.extract,
  IsStd.rightEquiv_of_gArrows, GQP.rightEquiv_empty_of_isEmpty, IsTrivial.exists_std (= DWZ PROP 4.4 graded),
  exists_relabel_of_gArrows_eq, GQP.split_unique / split_unique' (= DWZ THM 4.6 UNIQUENESS, AO 6.6 graded).
  CheckAxioms extended (all [propext, Classical.choice, Quot.sound]). Goal (1) DONE.
  NEXT: §5. Thm 5.2 (mutation respects r.e.) and Thm 5.7 (involutive). Then (4.2)-faithful restatements.
- QP2: BUILT DWZ.lean: trivSpan (= ∂S⁽²⁾), lenComp_one_cder, Dsp_eq_trivSpan, tdim_eq_finrank_trivSpan, GQP.canonize
  (+ trivial/reduced/r.e./(4.2)), GQP.splitting_theorem (= DWZ THM 4.6 / AO 6.6 faithful, (4.2), dims = ∂S⁽²⁾ blocks,
  uniqueness), GQP.cancel_trivial_DWZ (= Prop 4.9 faithful). Goal (3) for §4 DONE.
- QP2 §5 DESIGN (Thm 5.2, direct, no Q̂): v fixed, Q no loops, NoTwoCycleAt v.
  brk : CPA Q → CPA Q̃ coefficientwise (brk f p̃ = [p̃ star-free] f(expand p̃)); bracket v S = brk(pushF rotOff S).
  expD : SubstData Q̃ Q (c ↦ c, [ba] ↦ ba, stars ↦ 0). Facts: (B2) brk(f g) = brk f brk g if ev v * g = 0;
  (B3) brk(arr c), brk(ba) = [ba], brk(ev w) (w≠v); (B4) brk respects CycEquiv of nice potentials (orbit sums:
  orbit(expand p̃) ∩ nice = expand(orbit p̃)); (B6) homogeneity.
  ψ : SubstData Q̃ Q̃': c ↦ brk(φc), [ba] ↦ brk(φb φa), a* ↦ Σ_{a'} brk(N_{a a'}) a'*, b* ↦ Σ_{b'} b'* brk(M_{b' b}),
  where φ(a) = Σ_{a'} a' C_{a'a} (stripL), N := φ(C') (C' from φ⁻¹) so CN = NC = I by uniqueness of the
  decomposition; φ(b) = Σ D_{bb'} b', M := φ(D'). (L) ψ∘brk = brk∘φ on nice elements. ψ'∘ψ = id (ψ' from φ⁻¹) ⇒
  bijective. ψ([S]) = brk(φ S₀) ~ brk(S'₀) = [S']; ψ(Δ) ~ Δ' by rotating brk(M) to the front.
  Thm 5.7 needs: Prop 5.1 (preMut of sum with summand away from v), μ̃² ≅ Q ⊕ C computation, Steps 1-3.
- QP2: BUILT Brk.lean part A (SF, flatMap_expand_inj, expandPath_injective, sf_hd_tl, exists_expand, sf_rot/iterate, expandPath_isCyc, expandPath_rot, expandPath_iterate_mem_orbit, exists_of_mem_orbit_expand).
- QP2: BUILT Brk.lean parts B,C: expX/expD, expD_pathImg, coeff_expD_expand, IsSF/IsNice, brk (bracket_eq_brk rfl), brkLin + linearity, brk_expD, expD_brk, IsSF.mul, IsNice.mul, brk_mul, brk_isPot, brk_homog, osum_brk, brk_cycEquiv, isSF_arr/ev, IsSF.hom, isNice_iff, IsNice.map, brk_ev, brk_arr_old, brk_arr_mul_arr. NEXT: MutWellDef.lean (matrices C,N,D,M; ψ; Thm 5.2).
- QP2: BUILT Strip.lean (cons_take/drop_one, stripLLin, coeff_stripL_ofArr, eq_sum_arr_mul_stripL, stripL_arr_mul, ev_mul_stripL, stripL_mul_ev, stripL_eq_zero_of_hd, stripR (+Lin, eq_sum_stripR_mul_arr, stripR_mul_arr, corners, stripR_eq_zero_of_tl), SubstData.stripL_identity (CN=1), stripR_identity (MD=1)). NEXT: MutWellDef.lean piece 1 (psiX, psi, expD∘ψ = x∘expD, ψ∘brk = brk∘x).
- QP2: MutWellDef piece 1 BUILT (helpers brk_ev_mul/brk_mul_ev/brk_mem_M_one/isNice_*/CycEquiv.sum'/isHomog_stripL/R/sum_subtype_of_zero, Nmat, Mmat, psiX, psi, expD_comp_psi, isSF_psiX, psi_brk). NEXT piece 2: psi_comp (ψ_y ψ_x = id), psi_isGraded; piece 3: psi(S̃) ~ S̃', Thm 5.2.
- QP2: MutWellDef piece 2 BUILT (hom_hom_of_comp, psi_comp = ψ_y∘ψ_x = id, psi_isGraded). NEXT piece 3 (isNice_pushF_rotOff, single_deltaPath, psi_delta, psi_bracket, GRightEquiv.preMut = Thm 5.2).
- 2026-12-07 QP2: BUILT MutWellDef.lean complete: rot_hd_of_cons, isNice_pushF_rotOff, single_deltaPath, pairEquiv, delta_eq, psi_delta (ψΔ ~ Δ'), psi_bracket, GRightEquiv.preMut = DWZ THM 5.2 (graded, any ra+rb=r). Axioms OK. NEXT: Cor 5.4 (mutation well-defined: IsGradedMutL unique up to r.e.), then Thm 5.7.
- QP2: MutWellDef += GQP.IsGradedMutL.rightEquiv / IsGradedMutR.rightEquiv (= DWZ COR 5.4/Def 5.5, AO Def 6.8 well
  defined). Imports SplitUnique now.
- QP2 PLAN Thm 5.7 (graded form: μ^R_v ∘ μ^L_v ≅ id and μ^L∘μ^R ≅ id; constants (ra,rb) then (rb,ra)):
  (A) Inv1: preMutQuiv_noTwoCycleAt (stars at v; a 2-cycle a*,b* ⇒ 2-cycle a,b in Q); NoTwoCycleAt ↔ gArrows criterion
      (invariant under equal gArrows).
  (B) tdim(μ̃P) blocks at v vanish ([S]⁽²⁾ avoids stars; Δ cubic) ⇒ trivial part T of μ̃P has no arrows at v ⇒ P₁ and
      P₁ ⊕ T satisfy NoTwoCycleAt v.
  (C) Prop 5.1: μ̃(P₁ ⊕ T) ≅ μ̃P₁ ⊕ T when T has no arrows at v (relabel PreMutArr(Q₁⊕T) ≃ PreMutArr(Q₁) ⊕ T.Arr;
      bracket of the sum = relabelled bracket + T).
  (D) main: μ̃_{(rb,ra)} μ̃_{(ra,rb)} P ≅ P ⊕ C, C = pairs ([ba],[a*b*]) trivial. Relabel Q̃̃.Arr ≃ Q.Arr ⊕ C.Arr:
      old c ↦ c, (b*)* ↦ b, (a*)* ↦ a, [ba] ↦ C, [a*b*] ↦ C. S̃̃ = [[S]+Δ] + Δ₂ ~ [S] + Σ([ba][a*b*] + [a*b*] b a)
      (DWZ (5.11)); Step1 b ↦ -b; Step2 [ba] ↦ [ba] + ba (φ₂[S] ~ S + Σ [ba] f(a,b), via brk/expD:
      φ₂ ∘ (old-embedding) = expansion on [S]); Step3 [a*b*] ↦ [a*b*] - f(a,b).
  (E) assembly with Thm 5.2 + split_unique.
- QP2: BUILT Invol.lean part 1: killData (+pathImg, coeff, sub_killData_support), rhoA (+orbit, head), deg_of_mem_orbit,
  mem_w_of_mem_orbit, pushF_rhoA_support, fDec (+corner, mem, homog, avoids), decomp_first, addData (+comp_neg, graded),
  negData (+comp, graded).
  Part 2 design (on Q̃̃ directly): OB b=(b*)* (3rd slot), OA a=(a*)* (4th slot), OBA b a = old[ba], ST b a=[a*b*];
  ιArr : Q.Arr → Q̃̃ (old-old / OA / OB), ι = embData. Step0: S2 = oldEmb₂[S] + ΣΣ OBA·ST + ΣΣ ST·(OB·OA)
  (pushF_rotOff_eq, brk_of_avoids via expD∘oldEmb = kill(v-arrows), delta_eq at both levels, starA/starB equivs).
  φ₁ = negData isOB; φ₂ = addData (OBA ↦ +OB·OA); K∘R = ι∘expD ⇒ R[S] = ιS₀ + G, G ~ Σ OBA·f (decomp_first);
  φ₃ = addData (ST ↦ -f). Chain via CycEquiv.map, of_data with composite. Then relabel (Q̃̃, ιS + ΣOBA·ST) ≅ P ⊕ C.
- QP2: InvolMain.lean part 2a BUILT (preMutQuiv_noTwoCycleAt, QQ, aStar/bStar/OB/OA/ST/OBA, iotaArr(+hd/tl/old/a/b), iotaD, oldEmb, pushF_rotOff_eq, isSF_hom_all, comp_expD_oldEmb, brk_of_avoids, avoids_bracket, delta_coeff_ne_zero, preMut_S_hd, brk_delta).
- QP2: InvolMain.lean COMPLETE (Step 0): starA, starB, delta2_eq, preMut_preMut_S (raw data: bracket v (bracket v S + Δ) + Δ₂ = oldEmb[S] + ΣΣ OBA·ST + ΣΣ ST·(OB·OA)), isOB/isOBA/isST (Bool), avoids_arr_mul_arr, Avoids.add/neg/sub/mul, avoids_ev, avoids_hom. NEXT InvolSteps.lean: phi1=negData isOB; g₂/phi2; comp_K_R; G; decomp; g₃ := Σ_p ite (x = ST p) (-f p) 0; phi3; chain.
- QP2: InvolSteps.lean Step 1 BUILT (phi1, phi1_arr, phi1_oldEmb, cycEquiv_step1).
- QP2: InvolSteps Step 2 infra BUILT (g2, g2_spec, phi2, phi2inv, phi2_comp, phi2inv_comp, phi2_arr, Kba, Kba_arr, comp_K_R). NEXT: Gpot + cycEquiv_step2, g3/phi3, chain.
- QP2: InvolSteps Step 2 BUILT (Gpot, Gpot_eq/support/isPot/avoids, phi2_X1, oBA (+inj, range), cycEquiv_step2). NEXT Step 3 (g3 = Σ_p ite (x = ST p) (-fDec ..) 0, phi3) + chain + grading + relabel.
- QP2: InvolSteps Step 3 BUILT (ST_inj, avoids_arr, avoids_iotaD, g3, g3_ST/not_ST/mem/corner/avoids, phi3, phi3inv,
  phi3_comp, phi3inv_comp, phi3_fix, phi3_ST, phi3_X2). All Steps' CPA-level equalities done.
- QP2 REMAINING for Thm 5.7 (exact plan):
  (G) grading: d₁ = pmDeg Q v d ra rb, d₂ = pmDeg Q̃ v d₁ rb ra; oldEmb graded d₁→d₂; iotaD graded d→d₂ (OA: ra-(ra-d a));
      phi2 graded (g2 OBA homog d b + d a); Gpot homog r; phi3 graded (r - (d b + d a) = (ra - d a)+(rb - d b)).
  (H) P♯ := ⟨QQ, d₂, iotaD S + ΣΣ OBA·ST⟩; GRightEquiv P2 P♯ by of_data (Φ = φ₃φ₂φ₁, Ψ = φ₁φ₂⁻¹φ₃⁻¹), CycEquiv chain:
      preMut_preMut_S, cycEquiv_step1, map φ₂, cycEquiv_step2, map φ₃, phi3_X2 (Y = iotaD S₀), iotaD S₀ ~ iotaD S.
  (I) C := GQP on {x : QQ.Arr // isOBA x ∨ isST x}, T_C = ΣΣ arr⟨OBA⟩·arr⟨ST⟩, trivial; e := ofBijective
      (Sum.elim iotaArr val) : Q.Arr ⊕ C.Arr ≃ QQ.Arr; of_relabel ⇒ P.sum C ≅ P♯.
  (J) Thm 5.7 assembly: needs (B) trivial part of μ̃P has no arrows at v (tdim blocks at v = 0: trivSpan of
      [S]+Δ: lenComp 2 Δ = 0, [S] avoids stars) ⇒ NoTwoCycleAt for P₁ and P₁ ⊕ T; (C) Prop 5.1
      μ̃(P₁ ⊕ T) ≅ μ̃P₁ ⊕ T (T away from v); then Thm 5.2 + split_unique.
- QP2: InvolFinal.lean BUILT: hom_hom_of_comp_id, comp3_eq_id, d2, oldEmb_isGraded, iotaD_isGraded, g2_homog, phi2_isGraded, Gpot_homog, g3_homog, QQ_noLoops, Psharp, preMut_preMut_equiv (μ̃_{rb,ra} μ̃_{ra,rb} P ≅ P♯). NEXT (I) C + relabel, (B), (C) Prop 5.1, (J).
- QP2: InvolFinal += QC, classify_QC, iota_cases, iotaInv, iotaArr_injective, iotaArr_not, d2_iotaArr, CGQP, CGQP_isTrivial (BUILT). NEXT: eC relabel + sum_C_equiv_Psharp; then (B) tdim_preMut_v, (C) Prop 5.1, (J).
- QP2: InvolFinal += eC, eC_hd/tl, eCD, eCD_inl, sum_C_equiv_Psharp, preMut_preMut_split (μ̃_{rb,ra}μ̃_{ra,rb}P ≅ P ⊕ C, C trivial) BUILT. Lesson: map_add on GQP-typed sums: use erw / named SubstData + show. NEXT (B) tdim at v, (C) Prop 5.1, (J) Thm 5.7.
- QP2: InvolThm.lean part B BUILT (Avoids.cder, lenComp_two_delta, path_tl/hd_of_letters, blk_eq_zero_of_avoids, tdim_preMut_at, trivial_part_away). NEXT (C) Prop 5.1: p51Arr/p51Inv/p51D, delta reindex, brk_expD argument; then (J).
- QP2: InvolThm += IsSF.add, IsNice.add, p51Arr/p51Inv/bijective/hd/tl, p51D, p51_delta, isNice_of_away, p51_potential BUILT. NEXT: preMut_sum_away (Prop 5.1), noTwoCycleAt lemmas, mutation_involutive_raw, IsGradedMutL/R.involutive, DWZ form.
- 2026-12-07 QP2: InvolThm COMPLETE: preMut_sum_away (= DWZ PROP 5.1), noTwoCycleAt_of_gArrows/left/of_mut, mutation_involutive_raw, GQP.IsGradedMutL.involutive / IsGradedMutR.involutive (= DWZ THM 5.7 graded). NEXT: DWZ5.lean faithful (4.2) forms, CheckAxioms, final report.
