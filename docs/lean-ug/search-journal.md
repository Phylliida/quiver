# Simple-basis search rule (soundness S + completeness C) — journal

## 2026-11-29 start
- Task from coordinator: formalize SEARCH-RULE-BLUEPRINT.md (Theorem S, Theorem C, end-to-end). Files
  UserImpl/Search*.lean. Plan: read blueprint, RunLift.visited_lift, SpectralExists.spectralData_nonempty.
- Read blueprint. Math check notes:
  * C3 connectedness: simpler than blueprint's charpoly-block argument: masks of left eigenvectors of a
    block-diagonal c_B are eigenvectors; 1-dim (EigenCheck transported) ⇒ ℓ± each supported in one block;
    cross case excluded since isotropy (bform_isotropic) + block-diag B⁻¹ ⇒ J = 0, but J ≥ Σd² > 0.
  * |lp| > 1 follows from EigenOK + reciprocity; lm = 1/lp also derivable.
  * C4 needs y⁺ > 0 (spectral data of B_sk = N − Nᵀ) and ℓ₊·y⁺ ≠ 0 (simple root). Searching Lean for the
    latter.
- C4 simplification: for fixed N fix a reference candidate S₁; for any candidate S, M = S⁻¹S₁ ∈ Aut(U), so by
  `pen_aut` (ZEmptyFrame) d(S) = pen(sκ) ᵥ* S₁⁻¹ = sκ ℓ₊⁰ + (sκ)⁻¹ ℓ₋⁰ (ℓ±⁰ = v± S₁⁻¹). With y = sd.yp of
  B_sk = N − Nᵀ (ρ_B = lp): d·y = sκ (ℓ₊⁰·y) (ℓ₋⁰·y = 0, ℓ₊⁰·y ≠ 0 by `dot_left_right_ne_zero`), and
  d·y = (h·v_E) y_j / (q·v_E) with v_E = P₀⁻¹ S₁⁻¹ y. So y⁻ and J-isotropy not needed for recovery.
- C2 is cheap: `sum_sq_le_trace` (Trace.lean) gives Σ N² ≤ n + tr(coxeter B_sk) = n + tr(c_U) (similarity).
- Files plan: SearchDefs (IsCand, CandOK, loopBodyS with state (C, K), SRunsTo, AdjSRunsWith, invariants,
  YES soundness, follow-lemma), SearchSound (Theorem S, best class), SearchCong (C1 c_B S = S c_U, J transport,
  C2 bound), SearchConn (C3), SearchFin (C4), SearchHalt (C5, C6, end-to-end).
- Writing SearchDefs.lean.
- SearchDefs builds (AdjSRunsWith takes R : beacon → family → Prop). Writing SearchSound.lean (Theorem S + best
  class for R = no rule and R = AllRules).
- SearchDefs + SearchSound build (Theorem S `cand_of_obtuse`, best class true/not false for search alone and
  search + AllRules). Committing.
- Writing SearchCong.lean: quivN (N − Nᵀ), companion = 1 − N, S c_U = c_B S, charpoly/trace equal, N bound.
- SearchCong builds (cand_conj, cand_charpoly, cand_trace, cand_N_le). Next SearchConn.lean (C3).
- SearchConn builds (cand_eigline_p/m, cand_wild, cand_rho, cand_connected via masks + J). Committing.
- Next: SearchFin.lean (C4: Cand 0 finite), then SearchHalt.lean (C5, C6, end-to-end).
- Writing SearchFin.lean (C4). Representation: columns F k = S *ᵥ Γ0 k (family box), S = colMat F * P0⁻¹;
  row j of T = fun k => (S *ᵥ Γ0 k) j; d = G(d·y) with G z = (z/L)ℓ₊⁰ + (z/L)⁻¹ℓ₋⁰; d·y from (j, q).
- SearchFin builds (C4: candS_finite, cand0_finite). Committing. Next: SearchHalt.lean (C5, C6, end-to-end).
- SearchHalt builds (cand_dies, sRunsTo_halts = Theorem C, adjS_halts/correct/false_of_cyclic/correct_best).
  +QuiverMutation builds; check_axioms all parts OK (452 reports). DONE. No blueprint gap found; deviations:
  connectedness via masks + J (no charpoly block factorization), recovery via pen_aut (no y⁻, no J-isotropy in B).
