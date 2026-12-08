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
- Next: item 2 QP3.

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
