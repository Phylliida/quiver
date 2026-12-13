# AFFCLASS journal

## Goal
Classification of connected PSD simply-laced diagrams in library language (dir `lean/QuiverMutation/AffClass/`):
1. PD cartan B (connected, skew) ⇒ Dynkin (Gabriel.IsDynOrient / FiniteType.DynkinFamily).
2. PSD singular ⇒ affine list (Ã₁, Ã_{n-1}, D̃, Ẽ₆₇₈) with radical spanned by δ.
3. Corollary: δ_i ≤ 6, ‖δ‖₁ ≤ 2n+30 (sharp constant TBD) in SDESC `AffBound` shape.

## Current state
- Part 1 DONE: AffClass/Basic.lean (push, bil_push, submatrix/relabel PD/PSD, bil_push_one, two_mul_le_sum_abs,
  sum_abs_split, exists_last_adj), AffClass/Dynkin.lean (isDynOrient_of_posDef, posDef_iff_isDynOrient,
  last_cases trichotomy, leaf_abs, not_posDef_of_double/sum/nullRoot, bil_push_null).
- Family.lean (AffFamily A1/A/D/E, quiver, Valid, delta, cartan_mulVec_delta, delta_pos, exists_delta_eq_one,
  delta_le_six, sum_delta_le ≤ 2n+12) and Leaf.lean (LeafAff, leaf_dich_aff = copy of Gabriel.leaf_dich naming Y) compile.
- Part 2 DONE: Affine.lean (IsAffOrient, radical_eq, not_isAcyclic_of_sum, isAffOrient_of_psd, affine_of_psd); all
  in CheckAxioms, std axioms only; `lake build QuiverMutation.AffClass.CheckAxioms` OK.
- Part 3: Bound.lean DONE (blockQ bridge, affB_classify, affB_bound: Σd ≤ 2|J|+12 ∧ d ≤ 6); SDesc.lean DONE
  (cfgCls n = ⟨2n+12, 2n+12⟩, affBound_cls : AffBound n (cfgCls n) 6) — coordinator asked for exactly this.
- SDescFinal.lean DONE (descend_terminates_cls via SimpleDesc.descend_terminates; Nbound_cls_le:
  Nbound n Z (2n+12) 6 ≤ 4·10⁷(n+1)⁸Z² for Z ≥ 1), after SDESC2's Final.lean built again.
- ALL DONE (2026-12-12). `lake build QuiverMutation.AffClass.CheckAxioms` OK; 19 headlines, std axioms only.
  10 files, 1466 lines. No sorry/native_decide. Final report sent.
- Converse.lean DONE (psd_of_isAffOrient via UGPattern.psd_of_u, not_posDef_of_isAffOrient, psd_not_posDef_iff, trichotomy).

## Plan
Library facts found:
- `cartan`, `bil` in Roots.lean; `FiniteType.PosDef S := ∀ x ≠ 0, 0 < bil S x x`; PSD written `∀ x, 0 ≤ bil (cartan B) x x`.
- `Gabriel.IsDynOrient B := ∃ X, X.Valid n ∧ ∃ σ, ∀ i j, |B (σ i) (σ j)| = |X.quiver n i j|` (Classify.lean).
- `Gabriel.classify` structure: exists_relabel_connected_restrict → dropLast; r = last row; (b1) |r a|≥2,
  (b2) two nbrs, (b3) leaf → `leaf_dich` (LeafGood → Dynkin; LeafBad → ∃ E HasNullRoot, injective f, |E|=|leafQ∘f|).
  PROBLEM: LeafBad's E is existential → need refined copy `leaf_dich'` with E ∈ {dtil m, et6, et7, et8}.
- `CKFin.cycle_of_not_forest`: connected PSD + ugraph not acyclic ⇒ 3 ≤ n ∧ relabel σ Q = cycQ n s. (Ã case!)
- `isotropic_full_support` (UnitBase.lean), `isotropic_bil_zero`.
- SDESC target shape: `SF.affb : ∀ J d, AffB D.G J d → J ⊆ D.S → J.Nonempty → ∑ c, d c ≤ D.K ∧ ∀ c, d c ≤ μ`
  (SimpleDesc/SData.lean); `AffB` in SimpleDesc/Aff.lean (GCM G, CutConn, PSDJ, d>0 on J, null, gen).
  No `AffBound` structure exists in Lean yet (SDESC journal: "AffBound κ μ" planned).
- Sharp bounds: Σδ: Ã_{n-1}: n; Ã₁: 2; D̃ (n nodes): 2n-4; Ẽ6: 12 (n=7); Ẽ7: 18 (n=8); Ẽ8: 30 (n=9) ⇒ Σδ ≤ 2n+12
  (sharp at Ẽ8), max δ ≤ 6 (sharp at Ẽ8).
Files (AffClass/): Basic (relabel/pushforward/restriction/counting lemma), Leaf (refined leaf_dich'),
Dynkin (part 1), Family (AffFamily, quiver, delta, nullity, bounds), Affine (part 2), Bound (part 3), CheckAxioms.
Key arguments:
- counting lemma: connected on N ⇒ Σ_{i,j}|b_ij| ≥ 2(N−1) (induction by non-cut vertex). (b2) ⇒ Σ ≥ 2N ⇒ bil(1,1) ≤ 0.
- PD (b2) contradiction; PSD (b2): 1 isotropic ⇒ radical ⇒ all degrees 2 ⇒ not tree (Mathlib
  IsTree.exists_vert_degree_one_of_nontrivial) ⇒ cycle_of_not_forest.
  Simpler: in part 2 first split on ugraph acyclic.
- (b3) PSD: LeafGood ⇒ PD contradiction; LeafBad' ⇒ pushforward δ_E isotropic ⇒ full support ⇒ f bijective.
- radical over ℤ: δ has an entry 1 at i0; x − x_{i0}δ isotropic with a zero ⇒ 0.
- Part 3: GCM G, AffB G J d → orient B i j (i<j: −G, j<i: G) on Fin (card J) via J.equivFin; part 2 ⇒ d|_J = δ_Y∘σ⁻¹.

## Log
- 2026-12-12: read COMMON.md, library survey (above).
- 2026-12-12: parts 1–3 + converse + SDESC corollary built; final report.
