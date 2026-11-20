# Where the user's v2 implementation and the paper's algorithm disagree (2026-11-20)

Simulation: `user_v2_sim.py` (first-found moves, Sage echelon eigenvector normalization, sign fix,
s = 1.12, strict decrease with a 1e-40 tie tolerance, final test = acyclicity of the congruent
skew form). Scripts: `trace334.py`, `trace_pos.py`, `stats_v2.py`.

Under the user's assumptions no difference was found on mutation-acyclic inputs (every class of
Λ(B) ends obtuse + triangular, so the skew-form test answers YES correctly). Differences are on
non-mutation-acyclic inputs:

1. **Triangle (3,3,4)** (1→2 ×3, 2→3 ×3, 3→1 ×4; Markov constant −2, mutation-cyclic by BBH), order
   (1,2,3) ∈ Λ(B): dominant eigenvalue −2−√3 (negative; the user's asserts pass, the paper's
   Spectral rejects the order). One step (C₂ ← 3e₁+e₂, height 3.186 → 2.852), then stuck with all
   pairings positive; Gram not triangular; skew form acyclic ⇒ user YES. Certificate: rows not
   sign-coherent for |m| ≤ 3. Markov constant of the user's R is 214 ≠ −2.
2. **Rank 4, b = (−3,2,0,−3,3,3)**, order (2,1,3,0) ∈ Λ(B), paper: NO. ρ ≈ 41.85 > 0 (passes
   Spectral). Two steps (heights 4.804 → 0.374 → 0.307), stuck with (C₁,C₂) = 3 > 0; Gram not
   triangular; skew form acyclic ⇒ user YES. Certificate fails (row (3,−1,0,3) at m = 0). Coxeter
   polynomial of user's R: x⁴−243x³−263x²−243x+1 ≠ x⁴−45x³+133x²−45x+1 (U's).
3. **Statistics** (60 random rank-4 NO instances, |b_ij| ≤ 3; 204 orders from Λ(B) classes):
   124 orders hit the asserts (no real dominant simple eigenvalue), 55 correct NO, 25 false YES
   (20 with negative or non-real dominant eigenvalue, 5 with ρ > 1). All false YES ended stuck
   (not obtuse).
4. Earlier claim that FN Q at order (1,3,0,2) gives a false YES was a floating-point artifact
   (spurious steps on exact height ties); with exact tie handling the user's code says NO there.
5. Bug: `beacon_vector` uses a global `U`.
