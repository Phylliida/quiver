# Lean journal: formalizing is_mutation_acyclic.sage (milestone 1: Model + YES)

## 2026-11-20 start
- Read Sage file, LEAN-PLAN.md. Next: read Basic/Descent/TheoremA/Moves/Coxeter/CoxeterPow to find
  bil, normPos, DStep, Reachable, theoremA, StOk, coxPow, MutationAcyclic, colMat, IsUnitri.
- Read Basic/Descent/TheoremA/Moves/CoxeterPow/Coxeter/Roots. Key facts:
  bil S x y = x ⬝ᵥ S *ᵥ y; normPos φ v (Descent.lean); DStep S φ needs 0<bil and hdec;
  Reachable S starts at `simple` -> normalized simples (±e_i) are Reachable only for n ≥ 2 (two moves
  negate γ_i); n ≤ 1: B is vacuously UpperLabelled. theoremA (σ := 1, B := Uᵀ-U, companion(Uᵀ-U)=U).
  MutationAcyclic in Basic.lean; mutationAcyclic_of_mutateSeq.
- Design: Model.lean = reflect, normalize(=normPos rfl), pairs/descend (List.find? on itertools order),
  cand/triLoop (wf on rem.card)/tri_order, coxQ/mList/rowSign/certEps/st_ok/certTest/certify,
  initFamily/iterDescend/LoopEnds/finalTest/Returns/Halts, BeaconOK, is_mutation_acyclic relation.
- Sage notes so far: n=1 crashes in beacon_vector (Vs[-2] IndexError, one distinct eigenvalue);
  w,x not recomputed after the sign flip (assert tests old w·x; flip makes new q>0 since q(v±)=0);
  certify raises on singular Γ (unreachable; model gives none); is_mutation_acyclic uses mmax=40.
- Build is up to date (lake env lean on a scratch import of Descent takes ~4s). Mathlib: Matrix.coe_units_zpow,
  inv_eq_right_inv/left_inv, det_permute', List.find?_eq_none/_isSome, getEquivOfForallMemList.
- NOW: writing lean/QuiverMutation/UserImpl/Model.lean (defs first, then lemmas section by section).
- Model.lean definitions compile (reflect..is_mutation_acyclic, BeaconOK, RunsWith). NOW: descend lemmas.
- descend lemmas done & compile (descend_eq_some, descend_eq_none_iff, descend_some_dstep, dstep_descTest,
  descend_none_iff, descend_heights, iterDescend_spec, LoopEnds.spec, Halts.returns). NOW: tri_order lemmas.
- tri_order lemmas done & compile (TriInv, triLoop_sound, triLoop_isSome, tri_order_sound/_complete, _gram forms).
- Fixed mList: `fun k => [(k:ℤ)*1,..]` had elaborated k : ℤ with a List coercion; now `fun k : ℕ`.
- NOW: certify lemmas (st_ok_iff_stOk, mem_mList, toQ_*, coxQ_eq, coxQ_zpow, certMat_eq, rowSign_cast,
  certEps_toQ, certTest_iff, certify_sound, certify_complete).
- certify lemmas done & Model.lean compiles with no messages (lake env lean). NOW: Yes.lean
  (companion correspondence, Reachable for ±e_i when n ≥ 2, DStep → Reachable, theoremA with σ=1).
- Yes.lean written; `lake build QuiverMutation.UserImpl.Yes` succeeded first try (10 s). NOW: fix lint
  warning, check axioms, sanity #eval of tri_order/mList in scratch, then optional descend_first lemma.
- Axioms OK: yes/yes_companion/is_mutation_acyclic_yes/all faithfulness lemmas -> [propext, Classical.choice,
  Quot.sound]. Sanity #evals of tri_order/st_ok/mList match hand-run Sage semantics. (lean/AxCheckUserImpl.lean
  is a TEMP file: delete before finishing.)
- NOW: adding descend_eq_some_iff (first pair in lex = itertools order), iterDescend_add, LoopEnds.unique,
  Returns.unique.
- descend_eq_some_iff (first passing pair in lex order), iterDescend_add, LoopEnds.unique, Returns.unique
  compile. NOW: polish header docstring (extension points, Sage edge cases), final lake build, axioms,
  delete temp file, update LEAN-PLAN.md status.

## 2026-11-20 DONE (milestones 1 + 2)
- Files: lean/QuiverMutation/UserImpl/Model.lean (1018 lines), Yes.lean (193 lines). Build passes with no
  warnings in these files; no sorry/admit/native_decide/axiom/push_neg. Temp lean/AxCheckUserImpl.lean deleted.
- Axioms of yes, yes_companion, runsWith_yes, is_mutation_acyclic_yes and every faithfulness lemma:
  [propext, Classical.choice, Quot.sound].
- LEAN-PLAN.md status line updated.
- Sage edge cases / points for milestone 3:
  * is_mutation_acyclic hard-codes certify's default mmax = 40; (N) "returns True once mmax is large
    enough" needs a larger/computed window (extension point: finalTest's mmax).
  * n = 1, or c with one distinct eigenvalue: Vs[-2] -> IndexError (BeaconOK requires a 2nd root).
  * λ₋, v₋ real is not asserted by Sage; implied by "Eigen tie" (spectrum closed under μ ↦ μ⁻¹ since
    U⁻¹ cᵀ U = c⁻¹). Must be proved when connecting BeaconOK to ρ, ρ⁻¹.
  * w, x not recomputed after the flip: harmless, q(v±)=0 so q(v₊+v₋) is odd in v₋; effective rule:
    sign of v₋ with (v₊+v₋)ᵀU⁻ᵀ(v₊+v₋) > 0.
  * Gam.inverse() raises for singular Γ (unreachable: families are unimodular). U unitriangular not checked.
  * "unexpected entry" `RR(x) == x` read as "x real" (Sage coerces both sides to CC).

# Milestone 3: (N)+(T), file lean/QuiverMutation/UserImpl/No.lean

## 2026-11-20 start (M3 agent)
- Read LEAN-PLAN, journal, Sage, Model.lean, Yes.lean, TheoremBT2 (TF.theoremB), Spectral.lean
  (SpectralData: maximal is ≤ only), SpectralExists.spectral_dominant (strict), CoxInv.charpoly_coxInv'
  (charpoly c⁻¹ = charpoly c), BipartiteSpec.isRoot_of_realEig, Mathlib LinearMap.finrank_eigenspace_le.
- MODEL ISSUE FOUND: TF.theoremB picks s AFTER lp, lm (s depends on A = -κm/κp, i.e. on the relative
  scaling of v₊, v₋). BeaconOK allows any scaling of the eigenvectors, so the set of ψ with
  BeaconOK U s ψ covers every effective s' = s·sqrt(a/b) > 0: "∃ s ∈ S, ∀ ψ, BeaconOK U s ψ → …"
  is NOT provable with the current BeaconOK. Sage's eigenvectors_left returns the echelonized
  kernel basis (first nonzero entry = 1; kernel over the number field, mapped into QQbar), which is
  computed before s is used. Fix: split BeaconOK into EigenOK (s-independent) + beaconOf s, and add
  IsEchelon vp, IsEchelon vm (faithful). Uniqueness of echelon eigenvectors needs 1-dim eigenspaces:
  ρ simple root (sd.simple) + finrank_eigenspace_le; for ρ⁻¹ use c⁻¹ (charpoly_coxInv').
- Plan (a): lp = ρ by Eigen tie + spectral_dominant; lm⁻¹ root via c⁻¹, ρ⁻¹ root via sd.ym, then
  lm = ρ⁻¹; q(v)=v·U⁻ᵀv = 0 for eigenvalue ≠ -1 (U c = -Uᵀ), so q(vp-vm) = -q(vp+vm).
- Plan (b): strong form ∀ eigen choice ∀ S ∃ s; user form ∃ s ∀ ψ BeaconOK via uniqueness.
- Model.lean edited: signForm, IsEchelon, EigenOK, beaconOf; BeaconOK = 0<s ∧ ∃ lp lm vp vm,
  EigenOK ∧ IsEchelon vp ∧ IsEchelon vm ∧ ψ = beaconOf U s vp vm. NOW: rebuild Model + Yes.
- No.lean part (a1) written (eigenOK_lambda). NOW: first build.
- eigenOK_lambda compiles. NOW: signForm lemmas, eigenOK_theoremB (theoremB hyps), echelon uniqueness.
- (a) done: eigenOK_lambda, eigenOK_theoremB, eigenOK_unique compile. NOW: (b) NoInfiniteDescent, halts_of_noInf, no_core/no_of_eigenOK/no.
- (b) done: halts_of_noInfiniteDescent, no_core, no_of_eigenOK, no, no_runsWith compile. NOW: axioms check (temp lean/AxCheckNo.lean).
- axioms: beacon lemmas std only; no/no_core/no_of_eigenOK/no_runsWith: std + clusterModel_exists + fuKeller_gvec_mutation. NOW: (c) investigate select_*', anyclass_lambda, adj_descent_correct_lambda.
- (c) findings: Λ(B) = InLambda (winding numbers); classes = SameOr (same orientation on joined
  pairs); writeup thm:select: exactly one class O⁺ passes the λ₊ test, one O⁻ the λ₋ test.
  TF.theoremB's σ passes the λ₋ test (hstok, certexists_minus) so it is in O⁻, not necessarily O⁺.
  corR2 (ProperOrders) = termination+obtuse at EVERY o ∈ Λ(B') via isTransport_of_inLambda'.
  Plan (c): theorem at every σ ∈ Λ(B) passing the λ₊ test (certexists_plus) or λ₋ test
  (certexists_minus), redoing theoremB's proof with the given transport L. Then O⁺ uniqueness via
  select_unique' as a remark/corollary.
- GAP noticed: (N) "∀ ψ, BeaconOK → Returns true" is vacuous if Sage's asserts fail. Adding
  beaconOK_exists (no assert fails at U with the Coxeter polynomial of B⁰): eigenvectors exist
  (det), echelon scaling, min-modulus via root inversion over ℂ (charpoly_coxInv'), and
  signForm(v₊+v₋) = (1-ρ)·v₊(U⁻ᵀv₋) ≠ 0 by dot_left_right_ne_zero (simple ρ). No transport L needed.
- (d) plan: WindowOK θ ρ lp lm M := ∀k, |lm k| < θρ^{2M}|lp k| ∧ θρ^{-2M}|lp k| < |lm k|;
  window = Nat.find; certify_window via certify_stable_big/small (Gset.lean) with θ = s².
- (c) plan: theoremB_at (copy of TF.theoremB proof for a given transport L, test on λ₊ or λ₋,
  exporting heights > 0 on reachable families and lp,lm entries ≠ 0), then no_at, no_best_class.
NOW: writing beaconOK_exists.
- no/no_runsWith now include ∃ ψ BeaconOK (beaconOK_exists) and compile. NOW: window lemmas (WindowOK, window, exists_windowOK, certify_window) + theoremB_at.
- window lemmas compile (WindowOK, window, window_spec/min, exists_windowOK, certify_window). NOW: SignTest, heights_pos_of_transport, theoremB_at.
- theoremB_at compiles (imports ProperOrders, Discharged). NOW: two_le_of_wild, sageWindow, no_at (explicit window), SageSelected, no_best_class.
- no_at, no_best_class compile. NOW: O⁺ class uniqueness/existence corollaries (select_unique', select_exists'); then axioms.
- O⁺ corollaries compile (selected_plus_sameOr, selected_plus_exists, no_plus_class). NOW: axioms for all main theorems.
- AXIOMS: no_at / no_best_class (every σ ∈ Λ(B) passing the λ₊ or λ₋ sign test) use ONLY std
  axioms (theoremB_at avoids TF.signstable). no/no_core/no_of_eigenOK/no_runsWith,
  selected_plus_sameOr/_exists, no_plus_class: + clusterModel_exists, fuKeller_gvec_mutation.
- NOW: general window_exact (any U with λ₊ > 0, nonzero eigenvector entries and nonzero final
  heights: certify with the computed window ⟺ certify with any window); needs λ₋ = λ₊⁻¹ from
  Eigen tie + reciprocity only (no H5).
- certify_window_exact compiles. NOW: move the sign test in theoremB_at to the CertifyOK conjunct, add (T) at every σ ∈ Λ(B) (halts_lambda).
- halts_lambda compiles. NOW: header docstring, grep forbidden tokens, final axioms, LEAN-PLAN window formula + Sage diff.
- final axioms checked (see report); AxCheckNo.lean deleted. NOW: LEAN-PLAN.md (status, model change, statements, window formula, Sage diff).

## 2026-11-20 DONE (milestone 3)
- Files: UserImpl/Model.lean (BeaconOK split: signForm, IsEchelon, EigenOK, beaconOf), UserImpl/No.lean
  (new). lake build QuiverMutation.UserImpl.No passes, no warnings in UserImpl files; no
  sorry/admit/native_decide/axiom/push_neg. Temp AxCheckNo.lean deleted.
- Std axioms only: eigenOK_lambda, eigenOK_theoremB, eigenOK_unique, beaconOK_exists,
  halts_of_noInfiniteDescent, certify_window, certify_window_exact, eigenOK_lm_eq, theoremB_at,
  no_at, no_best_class, halts_lambda, yes.
- + clusterModel_exists, fuKeller_gvec_mutation: no_core, no_of_eigenOK, no, no_runsWith,
  selected_plus_sameOr, selected_plus_exists, no_plus_class.
- Window formula + Sage diff written to LEAN-PLAN.md ("Milestone 3: results").

# Milestone 4: adjacent program + entry cap E (files UserImpl/AdjModel.lean, AdjYes.lean, AdjNo.lean)

## 2026-11-20 start (M4 agent)
- Read is_mutation_acyclic_adj.sage, LEAN-PLAN, journal, Model/Yes/No (statements), AdjDescent
  Moves/Correct/AnyClass/Precedence. Key: AStep.fwd at (π,p) = Sage moved=b (new y-αx at p, x at
  p+1); bwd = moved=a. Hurwitz uses U+Uᵀ pairing, equal to G[a,b] since lower entry of the
  reordered Gram is 0 (needs IsUnitri (gram U C): invariant from isUnitri_gram_start/AStep.isUnitri).
- Design (AdjModel.lean):
  * adjGram U C = Matrix.of C * U * (Matrix.of C)ᵀ; Sage's prec table = Prec (G ≠ 0) (lemma: any table
    satisfying the DP recurrence equals Prec); wiggle test = AdjDescent.WiggleAdj.
  * wigOrd a b = filter(<a) ++ L ++ [a,b] ++ R ++ filter(>b); p = a + |L|; adjResult via getD.
  * moves list = combinations order, each pair twice (σ: moved=b first, then σ⁻¹); adjStep = find?.
  * loop = state machine LoopState.run C / .done b, body with a cap predicate (none / entries > E,
    checked at the TOP of each iteration, so every visited state is checked);
    AdjReturnsCapped U ψ E mmax b, AdjReturns U ψ mmax b := ∃ k, body^[k] (run init) = done b.
  * halting: total height Σ ψ(C i) strictly decreases; bounded families finite.
  * preservation by simulation; YES via reach_dstep + dstep_reachable + theoremA (γ = Γ∘Q).
- (4) beacon: Sage adj uses s = AA(2)^(1/(2(n+1))) (real, not rational): new AdjBeaconOK with s : ℝ.
  EntryBoundOK fixed at the Sage s (EntryBoundOKAt for general s). Adjacent NO at the best class
  needs theoremB_at rerun for AStep (s from n+1 rationals); genericity of the Sage s is NOT available
  (tu-walls; next milestone).
NOW: writing AdjModel.lean definitions.
- Linear-extension proof plan: wigOrd Pairwise (x ≠ y ∧ ¬ x≻y) block by block (no blk function);
  π from exists_perm_ofFn; positions via List.getElem_of_append. NOW: writing AdjModel.lean part 1
  (defs, machine lemmas, wigOrd combinatorics, adjResult forms, height decrease, halting).
- AdjModel.lean part 1 written (defs, prec DP, machine, wigOrd perm, adjResult forms, heights,
  halting, preservation, AStep faithfulness). NOW: first build.
- AdjModel.lean builds, no warnings (halting adj_capped_halts, preservation, adjStep_astep,
  adjStep_none_iff, Visited.reach). NOW: adjStep_eq_some_iff (first move in Sage order), then
  AdjYes.lean.
- adjStep_eq_some_iff (MoveLt order) compiles; AdjModel.lean 1012 lines, no warnings. NOW: AdjYes.lean
  (adj_yes via reach_dstep + reachable_of_chain + theoremA with γ = C∘Q, π = Q⁻¹; capped YES;
  capped program returns False on non-mutation-acyclic input).
- AdjYes.lean builds first try (adj_yes, adj_yes_capped, adj_capped_false, adjFinal_finalTest).
  NOW: AdjNo.lean: whole-program defs (sageS, beaconOfR, AdjBeaconOK, adjWindow, AdjRunsWith,
  is_mutation_acyclic_adj), EntryBound defs + corollary, astep_neg, theoremB_at_adj (copy of
  No.theoremB_at's proof, ending with adj_descent_correct instead of TF.prop_descent),
  adj_halts_of_noInf, adj_no_at, adj_no_best_class (+ capped).
- AdjNo.lean builds (theoremB_at_adj, astep_neg, adj_no_at, adj_no_best_class(_capped), EntryBound
  defs + corollaries). NOW: #print axioms on all main theorems (scratch file).
- Axioms: all 35 main theorems std only (dp_table_eq_prec: propext, Quot.sound). No forbidden tokens.
  NOW: small stepping stone for next milestone: Visited.height_le (every vector ever held has height
  in [0, max_j |ψ_j|]), then LEAN-PLAN.md section.
- Visited.heightInv added; 36 theorems checked, std axioms only. Files: AdjModel 1064, AdjYes 114,
  AdjNo 645 lines. NOW: LEAN-PLAN.md milestone-4 section + status line.

## 2026-11-20 DONE (milestone 4)
- Files: UserImpl/AdjModel.lean (1064 lines), AdjYes.lean (114), AdjNo.lean (645). `lake build
  QuiverMutation.UserImpl.AdjNo` passes, no warnings in these files; no sorry/admit/native_decide/
  axiom/push_neg. Axiom check (scratch file, outside the project): 36 theorems, all std axioms
  (dp_table_eq_prec uses only propext, Quot.sound).
- Key statements: adj_capped_halts, adjReturnsCapped_of_adjReturns / _iff_of_bounded,
  adjReturns_of_capped_true, adj_yes, adj_yes_capped, EntryBoundOK(At), capped_iff_of_entryBound,
  is_mutation_acyclic_adj_capped_iff, theoremB_at_adj, adj_no_best_class(_capped, _entryBoundAt).
- Open for next milestone: explicit E (height bound → entry bound), genericity of the default
  irrational s = 2^{1/(2(n+1))} for the uncapped True at that s. LEAN-PLAN.md updated.
