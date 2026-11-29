# LinAlg kit — progress journal

## 2026-11-29 session 1
Plan:
- Files: `lean/QuiverMutation/LinAlg/Cost.lean` (bit-cost primitives, sums, dot, mulVec, matMul),
  `LinAlg/Adjugate.lean` (adj(XI-A) expansion, math), `LinAlg/Berkowitz.lean` (Samuelson + Berkowitz,
  costed), `LinAlg/Bounds.lean` (coefficient bounds via majorization by n!(X+E)^n).
- Import `QuiverMutation.DecideCost` for `Costed`, `tick`, `iterC`.
- Cost strategy: uniform operand bound W; every op costs <= (size W + 1)^2.
- Math: adj(XI-A) = sum X^k B_k, B_k = sum_{l<n-k} p_{l+k+1} A^l, proved via matPolyEquiv +
  Cayley-Hamilton + cancellation of the monic charpoly. Samuelson via det_succ_row_zero,
  det_succ_column_zero, adjugate_fin_succ_eq_det_submatrix.
- DONE Cost.lean (compiles): bits, opCost, addC/subC/mulC/divC, sumC, vecC/matC, dotC, mulVecC,
  matMulC with W-uniform bounds and `_le_entry` corollaries.
- DONE Adjugate.lean (compiles, generic CommRing+Nontrivial, any Fintype index): adjCoeff, adjPoly,
  adjCoeff_rec, adjCoeff_last, matPolyEquiv_adjugate_charmatrix, coeff_adjugate_charmatrix.
- NEXT Berkowitz.lean: Samuelson `charpoly_succ`, coefficient recurrence, pure `berk` (lists), `berk_eq`.
- DONE Berkowitz.lean (compiles): charmatrix_submatrix, samuelson_term, charpoly_succ (Samuelson),
  dot_adj_sum, charpoly_coeff_succ, pure `krylov`, `berkStep`, `berk`, `berk_eq`, `berk_getD`.
- NEXT Bounds.lean: Maj p q := ∀ k, |p.coeff k| ≤ q.coeff k; maj_mul/prod/sum/det; charpoly and
  adjugate-of-charmatrix coefficient bounds n! * choose n k * e^(n-k).
- THEN BerkowitzCost.lean: krylovC (iterC), coeffC, mapC, berkC, adjLoopC, adjC, detC + costs,
  global W = (2(n+1)(E+1))^(2n+2).
- DONE Bounds.lean (compiles): Maj, maj_det, abs_charpoly_coeff_le(_nat), abs_adjCoeff_le(_nat),
  natBound_le: N! (E+1)^(N-k) C(N,k) <= (2(N+1)(E+1))^N.
- NOW writing CharpolyCost.lean (costed berkC/adjC/detC). Stage invariants: b >= 2(n+1)(E+1),
  W >= b^(2n+2); V_j = n^j E^(j+1) <= b^(j+1) (uses nE <= b); stage cost <= 6(n+1)^3 opCost W.
- DONE CharpolyCost.lean compiles: mapC, krylovC, coeffC, berkStepC, berkC (val_berkC_eq,
  cost_berkC_le/explicit/poly), addDiagC, adjLoopC, adjC (val_adjC, coeff_adjugate_eq_adjC,
  adjugate_eq_sum_adjC, cost_adjC_le/explicit/poly), detC (val_detC, cost_detC_le/poly), linW.
- NEXT: axioms check, #eval sanity test in scratch, an umbrella file LinAlg.lean? (not allowed to
  edit QuiverMutation.lean; the lib glob `.andSubmodules` picks up LinAlg/* automatically).

## Status at end of session 1 (2026-11-29): ALL TASK ITEMS DONE, all files compile, no warnings
Files (lines): Cost 302, Adjugate 144, Berkowitz 162, Bounds 155, CharpolyCost 622 (total 1385).
Import order: Cost (imports DecideCost) ; Adjugate (Mathlib) -> Berkowitz, Bounds -> CharpolyCost.
Main theorems (namespace QuiverMutation.LinAlg):
- berk_eq / val_berkC_eq : (berkC n A).val = (List.range (n+1)).map A.charpoly.coeff
- cost_berkC_le (via W), cost_berkC_explicit: <= 6 n^4 ((2n+2)(size(n+1)+size(E+1)+1)+2)^2,
  cost_berkC_poly: <= 384 (n+1)^8 (size E + 1)^2
- coeff_adjugate_charmatrix (generic R): (adjugate (charmatrix A) i j).coeff k = adjCoeff A k i j
- val_adjC, coeff_adjugate_eq_adjC, adjugate_eq_sum_adjC; cost_adjC_le/explicit/poly (576 (n+1)^8 ...)
- val_detC : (detC n A).val = A.det ; cost_detC_le/poly (448 (n+1)^8 ...)
- sizes: every operand <= linW n E = (2(n+1)(E+1))^(2n+2) (bits_le_of_le_linW);
  bits_charpoly_coeff_le, bits_adjCoeff_le, bits_pow_mulVec_le, bits_krylov_le.
Axioms: all main theorems -> [propext, Classical.choice, Quot.sound].
Check: scratch file importing QuiverMutation.LinAlg.CharpolyCost with #print axioms; sanity #eval:
  berk 3 !![2,-1,3;4,0,5;-2,7,1] = [-28,-23,-3,1], detC = 28.
Possible follow-ups (not required): rectangular mulVec/matMul; tighter n^4 -> per-stage sums;
formal "operand trace" semantics (Costed has no trace, so operand bound is only in proofs).
