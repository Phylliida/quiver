# COQ4 — FN §10 tree quivers: Ex 10.5, 10.6, 10.7 (complete, unconditional)

## Goal
FN (arXiv 2406.03604, COQ-9.tex) Ex 10.5 (Δ of six 6-vertex trees; exactly six trees), Ex 10.6 (Δ equality of the
two 8-vertex trees; d_7 congruence mod 3; sole example n ≤ 8), Ex 10.7 (47 trees on 9 vertices; 37 unique Δ;
5 collision pairs = Figs 2-3; Fig 2: d_8 congruence mod 2 for one of each pair, not the other ⇒ not conjugate;
Fig 3: cosquares GL(9,ℤ)-conjugate, explicit matrices). Lean dir lean/QuiverMutation/COQ4/.

## Current state
- 2026-12-08 DONE. Final rebuild of CheckAxioms (incl. Ex107Data) EXIT 0, 23/23 headlines clean. All COQ4 modules build;
  `lake build QuiverMutation.COQ4.CheckAxioms` succeeded; every headline theorem depends only on
  [propext, Classical.choice, Quot.sound]. No sorry/native_decide.
- Headlines: alexPoly_leaf_gen (LeafRec), apoly_spec (SubsetRec), alexPoly_eq_treePoly (TreeDefs),
  parGraph_isTree / exists_parGraph_iso (TreeGraph), tree_classification / treeList_noniso (TreeEnum),
  alexLattice_dvd (MinorComp), fn_ex_10_5(+_factor) (Ex105), fn_ex_10_6_alex/_sole/_lattice/_distinguished
  (Ex106), fn_ex_10_6_taylor(+_left) (Ex106Taylor), fn_ex_10_7_trees/_unique/_pairs/_factor/_fig2/_fig3,
  fig3_drawn_erratum (Ex107; data + heavy kernel decides in Ex107Data, ~6.5 min).
- Build times: TreeEnum ~55 s, Ex106 ~60 s, Ex107Data ~6.5 min, rest seconds.
- Not done / notes: FN Ex 10.6 "alternatively evaluate p(t) at the cosquare" is COQ3's fn_ex_10_6_mod3
  (identity order only). PLAN.md (coq/) not edited (not my folder): coordinator may add rows.

## Plan
A. Python (docs/formalization-survey/coq4/scripts): enumerate trees n ≤ 9 as parent arrays (par k < k),
   Δ via leaf recursion, leaf-extension iso certificates, figure transcriptions, d_7/d_8 congruences,
   Fig 3 conjugating matrices (kernel of X C1 = C2 X, search unimodular).
B. Lean:
 B1 general leaf lemma: last vertex leaf with parent p (any position):
    det M = (X-1) det M[castSucc] + X b² det M[castSucc ∘ p.succAbove] (M = tU - Uᵀ).
 B2 StrictMono-subset recursion; computable polys as List ℤ; correctness `toPoly`.
 B3 parent-array trees; Δ certificates by decide.
 B4 enumeration: L_n lists; completeness by leaf-extension certificates; bridge SimpleGraph.IsTree → parent array.
 B5 Δ invariant: tree quiver B (|b|≤1, graph a tree), any order o ⇒ Δ = poly of iso class
    (forest_companion_congr for order; relabel; orientation via b²).
 B6 non-iso via invariants (Δ, degree sequence).
 B7 Alexander lattices d_7/d_8: computable minors (sparse Laplace), congruence checks.
 B8 Fig 3 conjugacy: explicit X, decide X C1 = C2 X, X Y = 1.

## Log
- Python (coq4/scripts/trees.py, figs.py; output /tmp/coq4): tree counts 1,1,1,2,3,6,11,23,47 ✓; n ≤ 8 unique
  Δ except n=8 pair (L8,R8) ✓; n=9: 37 unique + pairs (16,18),(23,29),(24,30),(28,34),(35,36) ✓ (indices in
  my enumeration). Figure transcriptions: all Δ match, EXCEPT Fig 3 pair 3 right (F3cR): as typeset
  (b5→a5) it is tree 32 with Δ = t^9-t^8-t^7+4t^6-7t^5+7t^4-4t^3+t^2+t-1 (unique Δ); with b5→a4 it is tree 29
  with the displayed Δ. ERRATUM reported to main (2026-12-08). Formalize with corrected tree + erratum lemma.
- Fig 3 conjugating matrices found (conj.py → /tmp/coq4/conj.json; kernel dims 15/9/15, entries ≤ 4, inverses
  ≤ 14). Lattice congruences verified (lattice.py): L8 ✓/R8 ✗ at minor (0,0); F2aR ✓/F2aL ✗; F2bL ✓/F2bR ✗.
- Lean: COQ4/LeafRec.lean (alexPoly_leaf_gen) BUILDS. COQ4/SubsetRec.lean (padd/pXm1/toPoly, apoly fuel
  recursion on increasing vertex lists, ParentOrdered, apoly_spec) BUILDS.
- Next: COQ4/TreeDefs.lean: paf, ValidPar n par, parGraph, ugraph B := fromRel (B i j ≠ 0), bOf, IsForest of
  parent-ordered, treePoly n par := apoly (paf par) n (range n), T1 alexPoly_eq_treePoly (φ : ugraph B ≃g
  parGraph n par, any o).
- COQ4/TreeDefs.lean BUILDS: ugraph, IsTreeQuiver, paf, ValidPar n par, parGraph, treePoly, bOf, ParOrd,
  isForest_of_parOrd, **alexPoly_eq_treePoly** (B skew, |b|≤1, φ : ugraph B ≃g parGraph n par, any o).
  Kernel: `treePoly 9 [...] = [...] := by decide` takes < 1 s.
- COQ4/TreeGraph.lean BUILDS: delIso, isTree_del, isTree_of_leaf, paf_append_*, parGraph_castSucc_adj,
  parGraph_last_adj, validPar_append/dropLast, extIso, parGraph_isTree, exists_parGraph_iso, iso_degree,
  leaf12 (# ordered adjacent (deg1,deg2) pairs; distinguishes all 6 collision pairs), leaf12_iso.
- Next: COQ4/TreeEnum.lean: data L n (n=1..9), certs (P,T',σ) for leaf extensions, isoB checker + soundness,
  completeness by induction, non-iso via treePoly/leaf12.
- TreeData.lean (generated, gen_enum.py) + TreeEnum.lean BUILD (55 s): isoB/iso_of_isoB, treeList_valid,
  certProp, treeList_length, treeList_complete, **tree_classification**, parMat/parMatIso, treePoly_iso,
  nonIsoProp, **treeList_noniso**.
- MinorComp.lean BUILDS: pmul, detL (Laplace row 0, zero-skip), toPoly_detL, pcEntry, minorL, toPoly_minorL,
  linP/linL, orderEmb_eq_succAbove, **alexLattice_dvd**, minor_mem_alexLattice.
- TreeFacts.lean BUILDS (iso_of_perm, alexPoly_tree, isTreeQuiver_of_iso, isForest_of_iso, alexLattice_forest,
  IntConj.trans', cosquare_conj_forest). Ex105.lean BUILDS: **fn_ex_10_5**, **fn_ex_10_5_factor**.
  Pattern for per-figure certificates: state `∀ i : Fin k, ...` and `decide +kernel` once (fin_cases leaves
  `(fun i => i) ⟨0,_⟩` terms that break rw).
- Kernel cost: 64 minors 7×7 (treeL) ≈ 45 s.
- Next: Ex106.lean (treeL/treeR from COQ3.Trees8; Δ, non-iso, d_7 mod 3 for all orders, not conj all orders,
  sole example n ≤ 8 via Collide check), then Ex107.lean.
- Ex106.lean BUILDS (58 s): fn_ex_10_6_alex, fn_ex_10_6_sole (Collide check), fn_ex_10_6_lattice,
  fn_ex_10_6_distinguished. 81 minors 8×8 (9-vertex) ≈ 76 s per functional per tree.
- Writing Ex107.lean (fig quivers BFS-labelled, certificates from figcerts.py; Fig 3 matrices
  /tmp/coq4/fig3mats.lean from conj.json).
- Ex107 first build: errors fixed (namespace COQ3 for cosquare_eq_of, IntConj.trans' explicit, o/o' binders,
  revert-decide). Split into Ex107Data.lean (figures, certificates, all heavy kernel decides: collide9,
  Fig 2 minors, Fig 3 cosquares/conjugators) and Ex107.lean (theorems). Building Ex107Data (log
  /tmp/coq4/ex107d.log).
