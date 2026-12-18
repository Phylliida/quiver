# LEAFLEAN journal

## Goal
Formalize the leaf reduction (paper Section 7, new) in `lean/QuiverMutation/Paper/Leaf/`, following
`docs/dyadic-descent/leaf/LEAN-ROUTE.md` (M1–M6) and `LEAF-PROOF.md`. Headlines in `QuiverMutation.Paper`:
`leaf`, `lemma_7_1_a`, `lemma_7_1_b`, `lemma_7_1_c`, `lemma_7_2`, `cor_7_3`; `Index.lean`, `CheckAxioms.lean`.

## Current state (2026-12-18): DONE
All headlines proved, axioms [propext, Classical.choice, Quot.sound] (leaf: [propext]).
Build: `lake build QuiverMutation.Paper.Leaf.Main QuiverMutation.Paper.Leaf.Index
QuiverMutation.Paper.Leaf.CheckAxioms` succeeds, no warnings in Paper/Leaf.
Files (lines): Defs 197, Orbit 176, Types 294, Main 276, Index 34, CheckAxioms 16 (total 993).
Hypotheses: psd/pd are Mathlib's `(toReal (Smat B)).PosSemidef` / `.PosDef`.

## Plan (refined 2026-12-18, hypothesis-free; no TclassSep, no tcls)
Conventions: new vertex w = index 0, old vertex j = Fin.succ j. `ext B r : Mat (n+1)` (row w = r,
column w = -r); `leaf B v = ext B (3 e_v)` (b_wv = 3). B̂0 = ext B0 (3 e_i) is UpperLabelled if B0 is.
- M1 `mutate (succ k) (ext B r) = ext (mutate k B) (rowMut k B r)` (B skew); seq version; row i of
  (seedOf B0 ks).C = rowMutSeq ks B0 e_i; positive homogeneity; `mutate 0 (ext B r) = ext B (-r)` for
  sign-coherent r; relabel: leaf (relabel π B) a = relabel π̂ (leaf B (π a)), π̂ = decomposeFin.symm (0,π).
- M2 `bil_projClass` + `bil_dvec_cvec`: d_a = ε[P_i] ⇒ C i b = ε δ_ab.
- M3 reroot: dvec_srcRep_append / dvec_revRep_append / mutateSeq_srcRep' / seedOf_revRep_append_B.
- M4 orbit lemma: if no tauD^m d_a and no tauInvD^m d_a is ±[P_i], then Φ^m d_a ≤ 0 real root ∀ m∈ℤ.
  * Dynkin (PosDef cartan B0): finite_of_posDefOn ⇒ repeat Φ^p x = x ⇒ z=ΣΦ^i x fixed ⇒ cartan z=0 ⇒ z=0,
    but z ≤ x ≤ 0, x≠0. Contradiction for every a.
  * Affine: affine_of_psd gives δ (radical = ℤδ, δ>0, δ_e=1). ∂(x)=bil U x δ, Φ-invariant, ∂(δ)=0.
    Some a has ∂(d_a)≠0 (Dᵀ U C = 1). Finite set {x : x_e=0, q≤2} (isotropic_full_support ⇒ PD on it);
    r(x)=x-x_eδ ⇒ repeat Φ^p x0 = x0+kδ; all Φ^m x0 ≤ 0 (m∈ℤ) ⇒ k=0 ⇒ z fixed ⇒ z=cδ ⇒ ∂z=0≠p∂x0.
- M5 exists_acyclic_seed + seed_order_frame + text_4_congr (Thm48 pattern) + quad_congr: Smat psd/pd ⇒
  cartan Q0 psd/pd (invert P, L0 over ℝ).
- M6 assembly + headlines.

## Log
- 2026-12-18: read COMMON, LEAN-ROUTE, LEAF-PROOF, BLUEPRINT. Created dir + journal.
- 2026-12-18: Defs (M1), Orbit (M2/M3), Types (M4a/M4b), Main (M5/M6, headlines), Index, CheckAxioms;
  all built and axiom-checked. Sanity #eval of `leaf` on a 2-vertex quiver correct.

## HANDOFF
Complete. Not done / notes for coordinator:
- Lemma 7.2 is stated in leaf form (MutationAcyclic (leaf B v)), not the path-avoiding form of
  LEAF-PROOF §1 (allowed by the task). Cor 7.3 pd part gives every v (paper: v = 1 suffices).
- No TclassSep, no Coxeter periodicity lemma needed: M4b done via finiteness of real roots mod δ
  (CKFin.finite_of_posDefOn on {x_e = 0}, isotropic_full_support) + defect argument.
- Retiring Seven/ + Plane/FreeGame (old §7) is the coordinator's call; not touched.
