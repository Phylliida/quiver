# Toward a combinatorial proof of Theorem M (exploration notes; the finished argument is in PROOF.md)

Notation: Q0 is connected, wild and acyclic. a = y⁺, c = y⁻ (positive Perron vectors of Φ), r = c/a, h = log_ρ r.
Eigen-equations:
- (ρ+1)a_k = ρ Σ_out b a_j + Σ_in b a_i
- (ρ+1)c_k = Σ_out b c_j + ρ Σ_in b c_i
Facts used: u(P_i) = ρ⁻² r_i and u(τ⁻¹X) = ρ⁻² u(X).

## Reductions (pure linear algebra)
1. The algorithm uses Theorem M only for AR arrows (successor closure). The arrow version is equivalent to:
   for every arrow i→j of Q0, 0 < h_j − h_i < 2. Arrows plus directedness give back the full Hom version.
2. Reversing the cut S → Sᶜ (S predecessor-closed) is linear algebra: it multiplies a by ρ⁻¹ on S and c by ρ on S, so r by ρ² on S.
   A reversed arrow with increment d gets increment 2 − d.
   Hence: arrow version for Q0 ⇔ r strictly increases along every arrow, for every orientation in the reflection class (lower bound only).
3. ~~Equivalently, the fundamental chamber meets the Coxeter axis, for every orientation.~~ FALSE: a linearly oriented path has spread 3. Not needed.
4. Averaging identity: r_k = Σ_out α_e (r_j/ρ) + Σ_in β_e (ρ r_i), where α_e = ρ b a_j/((ρ+1)a_k), β_e = b a_i/((ρ+1)a_k), and Σα + Σβ = 1.

## Proved
- Arrows with b ≥ 2. From the four eigen-equations at the ends of the arrow:
  ρ²b²/(ρ+1)² ≤ r_j/r_i ≤ (ρ+1)²/b², which lies inside (1, ρ²) when b ≥ 2.
  For b = 1 the same argument leaves a factor (1+1/ρ)² gap.
- Trees and graded quivers: increment exactly 1.
  Bipartite orientations have r = 1 on sources and ρ on sinks, and reflections preserve this.

## Numerical facts (scripts in this directory)
- No violation in 16k random integer quivers; the bounds are sharp (approached within 1e-8). Tight case: a weak b = 1 arrow parallel to a heavy path.
- The inequality FAILS at t ≠ ρ (test_sym.py), so it needs the Coxeter eigen-equation.
  A monotone-in-t generalization ("Claim G") is false (test_claimG.py).
- REAL weights (test_real.py): holds whenever all weights are ≥ 1 (12k cases, no violations).
  Fails often once weights < 1 are allowed.
  So integrality is not needed, only b ≥ 1. An analytic proof is plausible.

## Remaining gap (CLOSED 2026-11-14, see PROOF.md)
- Prove r_i < r_j for b = 1 arrows (any orientation), using b ≥ 1 on all arrows.
- Then the rest of the combinatorial completeness proof:
  - Real-root split: sign-changing Φ-orbits pass through the n inversions of c, given Speyer's "powers of Coxeter elements are reduced". This part is done.
  - Strict p < 0 < q on regular roots: needs an argument.
  - Slice chambers via sink/source reflections: combinatorial.
  - Speyer–Thomas: black box, allowed.
