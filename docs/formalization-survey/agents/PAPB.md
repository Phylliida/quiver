# PAPB journal — Paper §3 + §4 (draft 4) in Lean

## Goal
Formalize every statement of §3 (coxeter.tex) and §4 (order.tex) of "Recognizing mutation-acyclic quivers in
polynomial time" (draft 4), names `Paper.<kind>_<num>`, in `lean/QuiverMutation/Paper/Spectral/` and
`lean/QuiverMutation/Paper/Order/`; Index.lean + CheckAxioms.lean in each. Standard axioms only, no hypotheses.

## Current state
- 2026-12-18: DONE. All §3 and §4 statements formalized; 18 files, 3112 lines, in
  lean/QuiverMutation/Paper/{Spectral,Order}/. `lake build QuiverMutation.Paper.Spectral.CheckAxioms
  QuiverMutation.Paper.Order.CheckAxioms` succeeds; every headline: [propext, Classical.choice, Quot.sound].
  No sorry/axiom/native_decide. No paper statement found false.

## Plan
1. Survey library: Roots.lean, AnyClass.lean, Spectral.lean, SpectralExists, ArrowIneq, RingelCone, GenSection,
   StdChamber, Plane/Laurent, TwoPages/Order+Pencil, SevenCycles, ProperOrders, Wiggle.
2. Map each paper statement to existing Lean; list gaps.
3. Write Paper/Spectral/*.lean, Paper/Order/*.lean.

## Library map (found 2026-12-18)
- E = `companion Q` (Q skew, `UpperLabelled`); Φ = `coxeter Q` (`companion_mul_coxeter`: EΦ = −Eᵀ);
  f_E ↔ `coxPoly ℝ Q` (= charpoly Φ), `eval_coxPoly_eq_det` (WildPSD): coxPoly(t) = det(tE + Eᵀ).
- indefinite ⇒ wild: `isWild_of_bil_neg` (needs integer v with vᵀ cartan v < 0).
- `spectralData_nonempty`, `spectral_dominant` (SpectralExists). sd.yp = ξ (Φξ=ρξ), sd.ym = η (Φη=ρ⁻¹η).
  a = `ellP sd` (=ηᵀE), b = `ellM sd` (=ξᵀE), pF = −a, qF = −b, h_u = `phiU sd u` (Slices), `ev`.
- Lemma 3.2 = `arrow_ineq` (θ = ym/yp). aξ>0 = `ellP_yp_pos_comb`.
- walls: `tu sd (k,i)` = ρ^{2k}·ρ^{-2}θ_i (`tu_zero`, `tu_one`, `tu_eq`); `exists_section_of_u`, `SecFrame`,
  `secFrame_exists`, `SecFrame.phi_pos`, `SecFrame.ends`, `axis_chamber`, `posSys_eq_wPos_of_pos` (GenSection).
  `tclass_isRealRoot` (ProjRoots). `perron_limit_plus` (PerronLimit): ρ^{-k}Φ^k x → (ax/aξ)ξ.
- frame = `Frames.IsFrame U Q L` (exact paper Def 2.5); sign cond (2.4) = `StOk U ε`.
- Prop 4.6 ≈ `Frames.two_test_mutationAcyclic` + `Frames.signTest_iff` (Frames/TwoTest.lean).
- Thm 4.8 core: `Frames.two_test_complete` (σ ∈ Λ, frame, StOk of sgn ℓ⁺∘L); `select_exists_lambda_cls`.
- compatible = `InLambda B o` (Wiggle.lean; `wind` = period). Prop 4.2 = `thmP` (ProperOrders) + `seedOrder`.
- Lemma 4.3: `Plane.Laurent.coeff` (k_ij), `power`, `mat B t` (= M(t)), `gauge_eq` (needs Mat (m+1),
  IsConnected, InLambda), `coeff_bound` (|k| ≤ m−1 = n−2, unconditional), cost: `Plane.Bit.treeC`,
  `tree_val`, `tree_cost` (≤ treeBill n size). `sym B` = S, `at_one`. `det_gauge`.
- Prop 4.7 library analog `Plane.Laurent.switchS_eq` (needs frame); paper proof needs no frame (plan own proof).
- `Plane.Laurent.precedes`, `extension`, `same_passing`, `order_complete` (paragraph after 4.7 / Thm 4.8).
- Inertia: Mathlib `QuadraticForm.sigPos/sigNeg` (LinearAlgebra/QuadraticForm/Signature.lean),
  `QuadraticMap.Equivalent.sigPos_eq`.

## Log
- 2026-12-18: Paper/Spectral/Basic.lean (fU, cU, pen, realP, IsLargestRealRoot, Indefinite; eq_3_1_charpoly,
  eq_3_1_frame) compiles. Perron.lean (Standing, PerronData, toSD bridge to SpectralData, prop_3_1, lemma_3_2)
  compiles. SimpleBasis.lean (IsSinkB/IsSourceB/reflB/IsSimpleBasis/IsDual; simpleBasis_section,
  section_simpleBasis, isDual_unique, simpleBasis_dual) compiles.
  Walls.lean (rowA/rowB/hgt/IsWall/rr/Ineq36/coxInv; eq_3_5, text_3_eigenrows, text_3_rstd, lemma_3_3,
  text_3_extreme) and Thm34.lean (thm_3_4_a/b/c) compile; axioms clean (propext, choice, Quot.sound).
  Example35.lean (ex_3_5, chainQ, explicit √2 data) compiles. §3 COMPLETE.
  Paper/Order/Compatible.lean (kOrd, pPeriod, Compatible, def_4_1 ↔ InLambda (needs IsSkew), IsSeedOrder,
  prop_4_2 via thmP + seedOrder) compiles.
  NEXT: Order/Pencil.lean: pencilM (general k), text: M = U+tUᵀ for orders, D-conj shift, lemma_4_3
  (coeff, coeff_bound, gauge_eq, treeC cost), S facts, congruence/inertia (Mathlib sigPos), f = f_U = f_E.
  Example 4.4: `decide` works on coeff for Q_1 (fast); plan sign-pattern congruence coeff (Qm m) = coeff (Qm 1).
- Pencil.lean (pencilM, ulab, text_4_order, text_4_gauge, lemma_4_3, Smat, fPen, text_4_S, text_4_f, qform,
  inertia (Mathlib sigPos/sigNeg), inertia_congr, text_4_congr) compiles.
- Example44.lean (Qm, SamePattern, coeff_congr chain, ex_4_4 ∀ m ≥ 1) compiles.
  NEXT: SignTest.lean: def_4_5 (PassesSignTest U), prop_4_6 (via Frames.two_test_mutationAcyclic,
  signTest_iff), prop_4_7 (own proof, no frame: z0 = U^{-T}λ > 0 by triangular induction, kernel of M(ρ)
  1-dim), text after 4.7; then Select.lean: thm_4_8, ex_4_9.

- SignTest.lean (PerronRoot, PassesSignTest = def 4.5, def_4_5_any, pen_ker_line, left_eig_line, prop_4_6,
  fU_congr, permP, cU_conj, passes_sameOr, frame_sameOr) compiles.
- Select.lean (pos_of_stOk, Ustar, prop_4_7 [own proof, no frame], UstarRel, Ustar_cases, text_4_7) compiles.
  NEXT: Thm48.lean (thm_4_8 a/b/c) — plan: exists_acyclic_seed → Q0, seed order σ0.trans π compatible
  (thmP + InLambda.of_relabel) with frame (as in Frames.seed_frame) → S indefinite ⇒ G_E0 indefinite (congruence)
  ⇒ Standing Q0 ⇒ two_test_complete gives σ ∈ Λ, frame, StOk(sgn ℓ⁺∘L) ⇒ PassesSignTest (λ from det=0 via
  Matrix.exists_vecMul_eq_zero_iff + Frames.two_test_complete_U) ⇒ prop_4_7 ⇒ (b),(c) via SameOr.
  Then Example 4.9, Index, CheckAxioms.
- Thm48.lean (quad_congr, seed_order_frame, thm_4_8) compiles; axioms of all §4 headlines so far clean.
  NEXT: Example 4.9 (∀ m ≥ 1): z = first column of adj M(ρ), signs (+,+,−), U_* = U_m, relation 1≺2≺3,
  sign test passes with (+,+,−). Then Index.lean x2, CheckAxioms.lean x2, lake build, final report.

## Design notes §4 (2026-12-18)
- Def 4.5: PerronRoot U ρ := IsLargestRealRoot (fU U) ρ ∧ 1<ρ ∧ simple; PassesSignTest U := ∃ρ PerronRoot,
  ∃ lam ≠ 0, lam ᵥ* toReal (cU U) = ρ • lam, no zero entry, ∃ η=±1, StOk U (η * sgnZ ∘ lam).
- Prop 4.6: Frames.signTest_iff + Frames.two_test_mutationAcyclic; ρ = sd.ρ via eq_3_1_frame + eq_sd_of_largest.
- Prop 4.7 plan: z0 = lam ᵥ* U⁻¹ (Uᵀz0 = lam, Uz0 = -ρ lam); z0 > 0 by triangular induction (pos_of_stOk);
  kernel of pen U ρ is a line: pen x = 0 ⟺ cUinv x = ρ x, cUinv := -(Uᵀ)⁻¹U, charpoly cUinv = charpoly cU
  (charpoly_mul_comm + transpose), DominantLimit.eq_smul_of_eigvec. Gauge: Laurent.gauge_eq, d_sign, sym_gauge.
  Ustar B z i j := (sgnZ z_i * S_ij * sgnZ z_j - B_ij)/2 (Int.ediv, exact).
- Text after 4.7: exactly-one property; extending orders give ulab = Ustar; SameOr (swaps_of_sameOr);
  SameOr transfers frames (companionAt_sameOr), compatibility (inLambda_sameOr), sign test (stOk_sameOr,
  cU conj by permutation P = colMat (simple ∘ relOrd o σ)).

## HANDOFF
Headlines (Paper/Spectral): eq_3_1_charpoly, eq_3_1_frame, prop_3_1, pen_null_iff, pen_left_null_iff,
text_3_eigenlines, text_3_eigenrows, lemma_3_2, eq_3_5, text_3_reflect, text_3_rstd, lemma_3_3, text_3_extreme,
thm_3_4_a/b/c, ex_3_5. (Paper/Order): def_4_1, pPeriod_kOrd, prop_4_2, text_4_order, text_4_gauge, lemma_4_3,
text_4_S, text_4_f, text_4_congr, ex_4_4, def_4_5_any, prop_4_6, prop_4_7, text_4_7, thm_4_8, ex_4_9.
Remark 4.10: no statement.
Local definitions (possible overlap with PAPA's §2): Paper.fU, Paper.cU, Paper.Indefinite, Paper.Qm (Q_m),
Paper.Um (U_m), Paper.chainQ (chain E). Frames = library `Frames.IsFrame`; sign condition = library `StOk`.
Notes for the coordinator:
- Lemma 4.3's "polynomial time" is expressed with the library's Costed model (`Plane.Bit.treeC`,
  cost ≤ `treeBill n (size β)`), k = `Plane.Laurent.coeff` (BFS spanning tree from vertex 1).
- Theorem 4.8's proof uses `Frames.two_test_complete` (library) instead of the appendix's sink-round argument;
  the statement is the paper's. Prop 4.7 follows the paper's proof (no frame).
- §3, §4 statements are for n = m+1 vertices where the pencil/tree machinery needs it (B : Mat (m+1)).
