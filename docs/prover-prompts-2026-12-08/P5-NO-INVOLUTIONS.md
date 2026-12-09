# P5 — Restoring groups of strict sources have no involutions

## Goal (one statement)
Let `P` be an `n × n` skew-symmetric integer matrix with all entries even, and `v ∈ ℤⁿ` with `v > 0`, `Pv = 0`, and
`S_k(P,v) := Σ_j [P_kj]₊ v_j > 2v_k` for every `k` (a *strict source*). Prove that the restoring group `𝒢(P)` has **no
element of order 2**. (The case `corank P = 2` alone would already complete a Lean theorem; the general case is wanted.)

## Definitions
* Mutation `μ_k` is the usual matrix mutation; kernel transport `(B, u) ↦ (μ_k B, u′)` with `u′_k = S_k(B,u) − u_k`,
  `u′_j = u_j` (j ≠ k), where `S_k(B,u) = Σ_j [B_kj]₊ u_j`; it maps `ker B` to `ker μ_k B`.
* A word `w` is *restoring* if `μ_w(P) = P` (labelled). `R_w` is its transport on `ker P`.
* Two restoring words are identified when they act identically on every skew-symmetric frozen extension of `P`
  (frozen rows and the frozen–frozen block included). `𝒢(P)` is the resulting group.

## Known (proved in Lean, standard axioms)
* Kernel determination: `g ↦ R_g` is injective, and already `R_g v = v ⇒ g = 1` (`Restoring.kernel_determination`,
  `orbit_injective`). Tang's normalization: every word has a representative along which the transported positive
  vector never decreases (`Tang.normalize`, strict version `normalize_strict`).
* Corank 2: `𝒢(P)` has a cyclic subgroup of index ≤ 2 and every element outside it is an involution
  (`Restoring.corank_two_structure`); if moreover `rank P = 2`, `𝒢(P)` is free (`restoringGroup_isFree`), hence trivial
  or ℤ. So for corank 2 the statement is exactly "no involutions".

## Equivalent form (proved reduction)
For every restoring word `a` with `a·a` acting trivially, put `f₀ = v + R_a v` (then `R_a f₀ = f₀`, `f₀ > 0`). Then some
greedy descent from `(P, f₀)` — repeatedly mutate at any `k` with `S_k(B,f) < 2f_k`, transporting `f` — ends at a
**strict** source. (If `(B′, f′)` is the end and strict, the conjugate of `a` restores `B′` and fixes `f′`, so it is
trivial by kernel determination at `(B′, f′)`.)

## Barriers
* Descent always ends at a **weak** source (`S_k ≥ 2f_k`), since coordinate sums decrease; weak normalization then shows
  an involution forces exact flats at the end (`S_k = 2f_k` along the loop), with `φ_k(u(y)) = −φ_k(u(gy)) ≠ 0`.
  Averaging over `{1, g}` cannot remove the flats.
* Known paper route (not usable as is in Lean): free action on a CAT(0) cube complex (lifted states `(B, u)`, commuting
  mutations as cubes) + Bruhat–Tits fixed point ⇒ an invariant cube ⇒ contradiction. A combinatorial replacement for
  the fixed-point step is what is wanted (e.g. a finite-orbit/convexity argument directly on lifted states).
* Numerics (`docs/formalization-survey/resto/run_checks.py`): no torsion found on 200k–860k lifted states per example
  (4-cycle, D2 S, P₅).
