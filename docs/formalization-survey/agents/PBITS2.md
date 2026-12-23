# PBITS2 — bit sizes inside the fold solver

## Goal (coordinator, 2026-12-23)
Close the one gap left by PBITS (journal `agents/PBITS.md`, files `lean/QuiverMutation/SimpleDesc/PhaseBits*.lean`):
bound the intermediate rationals of the linear solver `Affine.gsolve` (`lean/QuiverMutation/Affine/MacroF.lean`)
as it is called by the PHASE fold `foldT` (`SimpleDesc/PhaseRule.lean`) on the system `G_FF w = p_F`.

Deliverable (new files `lean/QuiverMutation/SimpleDesc/PhaseBitsSolve*.lean` only):
1. A general lemma about `gsolve k M r` for an integer matrix `M` (entries `|M i j| ≤ a`) and an integer right-hand
   side (`|r i| ≤ b`): every rational computed in the recursion (each reduced matrix entry
   `M (i.succAbove j) l.succ − M (i.succAbove j) 0 / M i 0 * M i l.succ`, each reduced right-hand side, each pivot
   quotient, each partial sum and value of the back substitution) has numerator and denominator bounded by an
   explicit function of `k`, `a`, `b` (polynomial bit size, e.g. `≤ (k·a)^k · max(b,1) · k!`-type bounds), via the
   classical fact that the entries after elimination are ratios of minors of the augmented matrix (Schur complement
   / Sylvester identity / Bareiss), with any row permutation chosen by `find?`. State it in a form that a later
   bit-cost proof can use (bounds on the values passed to each arithmetic operation in the recursion).
2. The PHASE instance: with `a = 12` (`AffSit.G_le`) and `b` from `phaseBits_state`, every such intermediate value
   in a PHASE fold is at most `bitV s n Z` (or an explicit bound of the same order; if `bitV`'s constant 2000 is
   not enough, define a slightly larger `bitV'` and state the headline with it). Headline `phaseBits_solve`, same
   hypotheses as `phaseBits_fold`.
Add the headlines to a new `PhaseBitsSolveCheckAxioms.lean` with `#print axioms`.

Do not edit existing files (PhaseBits* are committed; PhaseCost* and PhaseCostK* belong to PCOST, Evict* to LEVICT3).

## Current state
**DONE (2026-12-23)**, everything builds, axioms clean (propext, Classical.choice, Quot.sound).
Build: `lake build QuiverMutation.SimpleDesc.PhaseBitsSolveCheckAxioms`. Files (lean/QuiverMutation/SimpleDesc/):
PhaseBitsSolveGen.lean 371, PhaseBitsSolveStep.lean 187, PhaseBitsSolve.lean 95, PhaseBitsSolveCheckAxioms.lean 16.
- General: `gsolve_bits` (PhaseBitsSolveStep): injective integer system, `|M i j| ≤ a` (1 ≤ a), `|r i| ≤ b`; at
  every level `GLevel M r (k'+1) M' r'` with pivot `i = find?`, `StepB M' r' i (gB k a b)`, where
  `gB k a b = (k+1)·(k!·a^k·max(b,1))²` and `StepB` = den and |num| ≤ B (`RatB`) for: entries, rhs, pivot
  quotients `M'(σj,0)/M'(i,0)`, products with `M' i l.succ` and `r' i`, reduced entries `redM`/`redR`,
  recursive solution `x'`, products `M' i l.succ * x' l`, partial sums over any `S`, `r' i − Σ_S`, final quotient,
  level output `gsolve (k'+1) M' r' j`. `GLevel.find_some`: pivot always exists (no `none` branch).
  Core: `chio` (Chio condensation), `MInv` invariant (+`base` β = k!a^k max(b,1), `step`, `sol` via Cramer).
- PHASE: `phaseBits_solve` (PhaseBitsSolve): hypotheses of `phaseBits_fold` minus `0 < L` (unused); for every
  level of the fold's gsolve: pivot exists and `StepB … (bitV s n Z)`; via `solve_gB_le`: gB k 12 K² ≤ lam^743.

## Plan
Library search: no reusable Chio/Schur-minor lemma for `gsolve` (Plane/Bit/Elimination is a different, Laurent
elimination; PhaseBitsFold.solve_bound only for the output). Approach (Chio condensation + invariant):
1. `PhaseBitsSolveGen.lean` (general, namespace `QuiverMutation.SimpleDesc.Phase`):
   - `elimA A i j l = A (σj) l.succ − A (σj) 0 / A i 0 * A i l.succ` on rectangular `Fin (m+1) → Fin (q+1) → ℚ`;
     `augA M r = Fin.snoc (M i) (r i)` (rhs = last column); `augA (redM M i) (redR M r i) = elimA (augA M r) i`.
   - Chio: `A i 0 * det(elim minor f g) = det(A minor (cons i (σ∘f)) (cons 0 (succ∘g)))` (row ops
     `det_eq_of_forall_row_eq_smul_add_const` + `det_succ_column_zero`).
   - `MInv A D β`: `D ≠ 0`, `|D| ≤ β`, every minor (s ≤ m rows `f` arbitrary, cols `g` injective) has
     `D·det ∈ ℤ`, `|·| ≤ β`. Base: integer aug matrix, `β = k!·a^k·max(b,1)` (Laplace on the rhs column for the
     ≤ 1 rhs column). Step: `D' = D·pivot`.
   - `GLevel` inductive (levels of the recursion, pivot by `find?`); `Inj` preserved (copy of gsolve_spec's hinj).
   - Cramer per level: `x_j = (D·det updateCol)/(D·det M_t)`.
   - Headline `gsolve_bits`: at each level with pivot `i`, entries, rhs, quotient, products, reduced entries,
     solution of the sub-level, products `M i l.succ * x' l`, partial sums over any `S`, `r i − sum`, final
     division: `RatB x ((k+1)·β²)` (den and |num|).
2. `PhaseBitsSolve.lean`: PHASE instance `phaseBits_solve` (a = 12, b = K², k ≤ n) ≤ lam^743 ≤ bitV.
3. `PhaseBitsSolveCheckAxioms.lean`.

## Log
- 2026-12-23: Gen (chio, MInv, base, levels, Cramer) built; Step (StepB, gsolve_bits) built; PHASE instance built;
  CheckAxioms clean. No upstream edits needed.
