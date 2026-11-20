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
