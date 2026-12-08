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
