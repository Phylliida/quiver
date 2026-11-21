# Queued: proof-only agent for termination of the user's adjacent descent (first-found rule)

Start when an agent slot frees (max two agents). Brief:

Goal: PROVE that the user's adjacent descent (`descend_adjacent` in user-impl/is_mutation_acyclic_adj.sage:
first admissible move in itertools.combinations pair order, σ before σ⁻¹, wiggle reordering
range(a)+L+[a,b]+R+…) halts for every integer upper unitriangular U with a simple strictly dominant
real eigenvalue ρ (|ρ|>1) of c = −U⁻¹Uᵀ, at the algebraic s = 2^{1/(2(n+1))} (s² of degree n+1, never in
Q(ρ)), and if possible at every rational s outside an explicit exceptional set. Proof-only mindset:
another agent searches for counterexamples; you look for the argument.

Start from docs/adjacent-descent/TERMINATION.md:
- Theorem 1: finite root windows ⇒ every run halts (Case A, Lorentzian).
- Theorem 5.1: structure of an infinite run (Z = particles with limit height 0; |Z| ≠ 1; |Z| = 2 forces
  s² ∈ S_exc = {−λ_-(x−μy)/λ_+(x−μy)}, μ² − αμ + 1 = 0, α ≥ 3).
- §6: what a proof needs — a reason the rule cannot sustain a Z = ∅ regime (heights → K > 0 with
  overshoot moves, αh_p − 2h_m → 0) or a |Z| ≥ 3 regime.
Steps: (1) exclude |Z| = 2 at the algebraic s by a field-degree argument (s*² ∈ Q(ρ, √(α²−4)),
degree ≤ 2n; handle the edge case n odd with [Q(ρ):Q] = (n+1)/2). (2) Analyze Z = ∅ under the first-found
rule: in an infinite run with all heights converging to positive limits, every late move is an
overshoot of tiny decrease; show the first-found order would eventually pick a move with decrease
bounded below, or that the limit configuration is obtuse/stalled (contradiction). (3) Analyze |Z| ≥ 3
(Markov-type rank-1 blocks, isotropic sublattices) under first-found and the algebraic s.
(4) Write docs/adjacent-descent/TERMINATION-PROOF.md: full proof, or the strongest partial theorem
with an exact statement of what remains. Numerics only to test lemmas.
Rules as usual (journal docs/adjacent-descent/proof-journal.md before each tool call; command ls/grep/find;
no pkill -f; edit only new files; no commits).
