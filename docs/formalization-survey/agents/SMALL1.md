# SMALL1 journal

## Goal
Four items, in order, each in its own dir:
1. KACU (`lean/QuiverMutation/KacU/`): generalize `KacThm.kac_theorem`, `kac_theorem_rep` from `K : Type` to `K : Type u`.
2. QP3 (`lean/QuiverMutation/QP3/`): DWZ I Prop 4.5 (J(Q ⊕ T) ≅ J(Q) for trivial T) + other missing DWZ I §§2–5 statements.
3. BN72 (`lean/QuiverMutation/BN72/`): (a) Burcroff–Neville Conj 7.2 counterexample; (b) ESC 16-vertex C-matrix entries → ∞.
4. LOWB (`lean/QuiverMutation/LowB/`): DESCENT.md lower bounds (U_k, Kronecker, kernel descent 5-vertex).
Send one-line status to main after each.

## Current state
- Item 1 KACU DONE (2026-12-08): `KacU/Mat.lean` (289 l), `KacU/Rep.lean` (411 l), `KacU/CheckAxioms.lean`.
  `KacU.kac_theorem_mat` (PhiM, matrix form) and `KacU.kac_theorem_rep` (URep, spaces in Type u, literature
  IsIndec) for `K : Type u`; axioms = propext, Classical.choice, Quot.sound. Build: `lake build QuiverMutation.KacU.CheckAxioms`.
- Item 2 QP3: Prop 4.5 DONE (`QP3/Jac.lean`: `jacobian_algebra_invariant`, `jac_sum_trivial`,
  `mem_jac_sum_trivial_iff`, `inl_mem_jac_sum_iff`; axioms OK). Remaining DWZ §§2–5 gap: Prop 4.15
  (reduced part 2-acyclic iff D ≠ 0 + regular map H). Lemma 5.3 is in QP/MutWellDef (ψ construction).
- FINDING Prop 4.15 "if" direction is FALSE literally: Q: 1⇄2 with a1,a2: 1→2, b1,b2: 2→1, S = (a1+a2)(b1+b2).
  Collection {(a1,b1),(b2,a2)} (a'_2 = b2, b'_2 = a2; both b'_k a'_k cyclic, maximal) has D = x_{b1a1}·x_{a2b2} = 1
  (off-diagonal x_{a2a1} = x_{b1b2} = 0), but A_triv = span{a1+a2, b1+b2}, A_red has one arrow each way.
  Correct: red part 2-acyclic ⟺ ∀ i≠j rank X_ij = min(n_ij,n_ji) ⟺ D ≠ 0 for some collection with consistent
  orientation (per vertex pair all a_k point the same way).
- QP3/Reduced.lean BUILT: `reduced_twoAcyclic_iff` (rank form of Prop 4.15 part 1, ungraded = GQP V k Unit 0).
- QP3 DONE (2026-12-08): Prop415Counter.lean BUILT: `dwz_prop_4_15_if_false` (any field k; (4.1),(4.2), max
  collection, D = 1, splitting exists, no reduced part 2-acyclic). CheckAxioms OK (5 thms).
  NOT done: corrected D-form of Prop 4.15 (consistent orientation), Prop 4.15 part 2 (regular map H).
- Item 3 BN72 in progress. BN Conj 7.2 (BN paper docs/papers/burcroff-neville-2605.12865, line 2051): connected
  quiver with ≥1 frozen vertex, reduced weakly balanced monotone M (monotone = labelled distance to Q, full quiver
  incl. frozen arrows, strictly increases) ⇒ ∃T ∀j>T sign-coherent (red/green: all frozen arrows toward/away).
  PLAN (a): refute via ESC escB (16 mutable + rows a,−a): mutable-part monotone (SignCoherence.monotone) ⇒ framed
  monotone; not_signCoherent at t=4m; need connectivity proof of escB.
  DONE (a): BN72/Conj72.lean `not_BNConj72`, `not_BNConj72Weak` (axioms OK).
  (b) numerics (/tmp/small1/escC*.py): principal C along (1..16)^∞: no zero entry from t=23 on, min|entry|
  nondecreasing from then (checked to t=200), log(min) grows ~quadratically (t=24: 1092, t=48: 3e21, t=80: 8e61);
  EVERY mutation is green (column k ≥ 0 when mutating k), so C^(t) = Π E_s (linear). Sign pattern at block
  boundaries: last-mutated block's columns ≤ 0, others ≥ 0. A proof needs a quantitative closed form; NOT done. C4 principal-framing example NOT formalized
  (framed monotonicity is [paper]). (b) explore ESC principal C-matrix numerically first.
- (old) PLAN QP3/Prop415Counter.lean: concrete QP (Fin 2, arrows a1 a2 : 0→1, b1 b2 : 1→0, S = (a1+a2)(b1+b2)),
  IsMaxCollection + Dmat definitions, D(mixed collection) = 1, trivSpan block dims = 1 via cder_arr_mul_arr,
  so no splitting has 2-acyclic reduced part. Skip corrected D-form (heavy: minors, block det, collection combinatorics)
  and part 2 (regular map H) — report as NOT done.

## Plan
KACU design (2026-12-08): Mathlib ACF lemmas are polymorphic; universe-0 lock is in project infra
(`ST.Rep k` needs `k : Type`, `V : Fin n → Type`; `RepCl`, `PhiN`, realize lemmas all at Type).
- `KacU/Mat.lean`: `UMR/UVM/UIsHomM/IndecM/IsoM/PhiM` for `K : Type u`; copy realize lemmas at matrix level
  (`realize_phiM : phiF.Realize K ↔ PhiM K`); for K : Type, PhiM ↔ PhiN via `realize_phiF`; transfer
  K : Type u ↔ Ω p / AlgebraicClosure ℚ via `ACF_isComplete.realize_sentence_iff`; `kac_theorem_mat`.
- `KacU/Rep.lean`: `URep (K : Type u)` with `V : Fin n → Type u` (NOT arbitrary Type v: if v < u and K is
  large, no nonzero K-spaces in Type v, existence fails), literature IsIndec (direct sums), RepIso;
  bridge to matrices (idempotent char., exists_ofMU, iso ↔ IsoM); `kac_theorem_rep`.

## Log
- 2026-12-08: started; read COMMON.md.
- KACU done: realize lemmas copied at universe u (matrix level), transfer via ACF completeness to Ω p / ℚ-bar,
  URep framework (sum, iso, idempotent char via im/ker split, matrix bridge).
