# COQ3 — COQFIX (renumber COQ/) + remaining FN results

## Goal
Step 0 (COQFIX): fix FN/Neville theorem numbers in COQ/ names+docstrings per COQ2 numbering table, keep old
names as @[deprecated] aliases (where no clash), adjust COQ2/Numbering.lean, CheckAxioms, coq/PLAN.md; rebuild;
message main.
Then: FN Thm 2.16 (LP construction), Thm 19.8 (n=3), Prop 16.12 E_k^(1,1) total properness (kernel decide),
Ex 9.5, 9.6 lattice claims, Ex 10.5-10.7, cosquare matrices Ex 10.1-10.3. Complete, unconditional.
Lean dir lean/QuiverMutation/COQ3/ (+ may edit COQ/, COQ2/).

## Current state
- 2026-12-08 END OF SESSION. Build: `lake build QuiverMutation.COQ3.CheckAxioms QuiverMutation.COQ.CheckAxioms
  QuiverMutation.COQ2.CheckAxioms` EXIT 0; all COQ3 headline theorems ⊆ {propext, Classical.choice, Quot.sound}.
- DONE: Step 0 (COQFIX); FN Thm 2.16 (LP.lean: fn_thm_2_16, lpSet_eq_polyhedron); Thm 19.8 (Braid3.lean:
  fn_thm_19_8); Prop 16.12 E6/E7/E8^(1,1) (Elliptic.lean: fn_prop_16_12_E{6,7,8}_11; EllCert.lean generic
  certificate meta-theorem; data Ell/ 288 generated files, 18 MB: E6 49, E7 506, E8 5739 quivers up to
  relabelling; E8 build ≈ 10 CPU-h, 17 min wall); Ex 9.5/9.6 lattice claims (Lattice9.lean); cosquares
  Ex 10.1-10.3 (Cosquare.lean); Ex 10.6 mod-3 criterion + non-conjugacy (Trees8.lean).
- NOT DONE: Ex 10.5 (Δ of the six 6-vertex trees; "six trees"), Ex 10.6 (Δ equality of the two trees,
  d_7 congruence, "sole example n ≤ 8"), Ex 10.7 (47/37/5 counts, Fig 2 d_8 congruence/non-conjugacy,
  Fig 3 conjugacy). Plan: general leaf lemma Δ(B) = (t-1)Δ(B') + t b² Δ(B'∖p) for last vertex a leaf with
  parent p at any position; with parent<child labelling every vertex subset's max vertex is a leaf or
  isolated, so the recursion stays inside prefix/induced submatrices (no relabelling). Fig 2 transcriptions
  validated in /tmp/coq3/trees9.py (Δ matches); no simple q(M) mod p criterion found for Fig 2.
- Regeneration: scripts in docs/formalization-survey/coq3/scripts (mclass.py → /tmp/coq3/ell/X.json;
  cert.py (Λ orders, E6/E7) or prop.py (propagation, E8); gen.py → X_data.json; emit2.py NAME DATA OUTDIR
  CHUNK with chunks E6 10, E7 25, E8 50). Scripts use /tmp/coq3/ell paths.

## Plan
0. COQFIX. DONE.
1. Thm 2.16 (COQ3/LP.lean). Model: lpSet B len C w ⊆ (Fin n → Fin n → ℝ): edges: 1≤θuv≤n-1, θvu=n-θuv;
   non-edges θ=0; cycles Σ_j θ(C j, C j+1) = n(ℓ_i + w_i). SpansH1: every integer circulation f (antisym,
   supp on edges, Σ_v f u v = 0) is ℤ-comb of cycVec C_i. Construction lpOrder: G = SimpleGraph.fromRel
   (B u v ≠ 0); root r(v) = (connectedComponentMk v).out; walk p_v (Reachable.some); R v = Σ_darts θ;
   x v = R v - n⌊R v / n⌋; order by Lex (x v, v) (own rank fn on LinearOrder keys).
   Key lemma (no parity): for any list l of edge pairs, S(l)=Σθ = Σ_{u<v} vec_l(u,v) θ(u,v) + n·N.
   So closed walk sums ∈ nℤ ⇒ R v − R u − θ u v ∈ nℤ ⇒ θ = x_v − x_u + n[x_v<x_u] ⇒ Σθ over C = n·desc,
   wind = desc − ℓ. Converse (Lemma 3.x lp feasible): θ_o(u,v) = pos v − pos u + n[pos v<pos u].
   Also: lpSet = {θ | ∀ c ∈ L, c.1 θ ≤ c.2} with |L| = 4n²+2m (O(n²+m) linear inequalities).
2. Order now: (a) cosquares Ex 10.1-10.3 general n (famMat arrA/arrD/arrE from COQ2/TreeAlex; prove
   Uᵀ M = U); (b) Ex 9.5 (Q_m = quiv3 m m (-2); lattice = span of 4 cols; distinct for m ∈ ℕ via
   L ∩ ℤt = (m²-4)ℤt), Ex 9.6 (quiv3 m 2 (δ-m); 9 cols = 8 cols; δ=10, m∈0..5: only coincidences
   m=0~4, 1~5: equalities by explicit combos, inequalities by functional mod N; dMulti distinguishes);
   (c) Thm 19.8: Lean form PMClass ↔ LOQOrbit for IsProperCOQ (B,o),(B',o') on Fin 3; ← via fn_cor_19_3
   (LOQOrbit ↔ RMClass) + claims A (rev orbit has proper elt), B (two proper elts of a rev orbit are PM-equiv),
   C (PMStep p q ⇒ ∃ proper p'∈R(p), q'∈R(q), PMClass p' q'); (d) Ex 10.5-10.7 (Δ of listed trees;
   d_7 mod-3 congruence; enumerative claims need verified tree enumeration: attach-leaf + iso certificates);
   (e) Prop 16.12 E^(1,1).

## Log
- COQFIX edits done (2026-12-08): AlexLattice (fn_prop_8_6, fn_cor_8_7, fn_cor_8_8 [=old 8_9]; deprecated
  fn_prop_8_7, fn_cor_8_9), Congruence (fn_cor_8_5, fn_prop_8_10, fn_prop_8_11 [=old 8_12]; deprecated
  fn_cor_8_6, fn_prop_8_12; (8.2)->(8.1) verified: eq:delta-Q-char-poly is 1st numbered eq of §8),
  TotallyProper (fn_prop_14_9, fn_cor_14_10 + deprecated), CycleReduce (Lemma 14.8, alias fn_lemma_14_8),
  Defs (Def 6.7->6.6 for PMClass [6.7 is eg:A3], Def 14.20->14.18), BraidGcd (Def 19.16, fn_prop_19_17,
  Lemma 19.20->19.18, Obs 19.17->19.15), Neville (neville_thm_4_4(_of_lambda) + deprecated). Old names
  fn_cor_8_8 / fn_prop_8_11 clash with corrected names -> now mean the corrected results (no alias possible).
  COQ2/Numbering.lean made doc-only (aliases would be ambiguous). COQ2 uses updated. Neville Cor 7.x not in COQ/.
  Build started /tmp/coq3_build0.log.
