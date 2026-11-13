## REPORT

### Question
Conjecture UG (accel moonshot; writeup sec:ug): the height-bounded numbers game on a symmetric GCM of rank r can be
played to a stopping position with poly(r)(X+1) steps (single firings / affine macro-firings), X = log2 B,
B = h(y)/min_i h(alpha_i). Priority: r = 3, which gives rank 4 through Theorem G.

### Results (labels)

**1. Reformulation (PROVED).** Theorem G only needs a *T-position*: p <= 0, or some p_i > 0 with p_i h_i >= h(y)
(a case-2 move is available). Every fired value v satisfies 1 <= v < B, and the sum of fired values is < B. A play
may use any *composition of case-1 firings* as one macro-step (that is all ACCEL / Theorem G require); our affine
macro-steps are such compositions but may stop before the end of the maximal allowed J-play (they stop where the
straight line leaves the cusp), i.e. they are "partial affine macro-firings".

**2. The straight-line play SLP (PROVED, any rank; code/slp.py, code/slp_fast.py).** Fix f' in the open
fundamental chamber (positions q = -g, g > 0) and follow lambda_T = f' + T z: at each step fire the i with p_i > 0
minimising -q_i/p_i, stopping before a case-2 firing. The fired word is reduced (also true for every legal play:
NOTES (S1)), the gallery is the one met by the segment {lambda_T}, the walls crossed up to time T are the positive
roots with T(z,beta) > g(beta), and the play ends at a T-position or at dominance. Exact implementation; A~1 runs
(maximal alternations on a pair with A_ij = -2) are computed in closed form with O(log length) evaluations
(NOTES Lemma 9; agreement with the naive SLP on 6000/6000 instances, u5).

**3. Theorem UG3 (PROVED; NOTES "Rank-3 theorem", Lemmas 1-11, Props 7-8, (S1)-(S2)).** For every rank-3 instance
(any symmetric GCM, any realisation, any integer start, any positive heights) the SLP reaches a T-position or the
dominant end after at most
        U_3(B) <= 146 log2 B + 173 macro-steps
(single firings, closed-form A~1 runs, and for type A~2 one closed-form jump), each costing O(log B) exact
operations on polynomial-size numbers. Finer: reducible <= 2 ceil(log2 B) + 3; A3 <= 6; A~2: 1 jump; Lorentzian
with z timelike/lightlike: <= 44 log2 B + 46; Lorentzian with z spacelike: <= 146 log2 B + 173.
Proof ingredients: (a) classification: rank-3 symmetric GCMs are reducible, A3, A~2, or Lorentzian (signature
(2,1)); (b) rigidity: two walls meet at pi/2 or pi/3, are asymptotic, or are ultraparallel at distance
>= arccosh(3/2); three pairwise intersecting walls are concurrent (Gram det >= 0 vs < 0), <= 3 per point;
(c) monotone values (algebraic): along a non-affine dihedral ray, V_j = A lam^j + B lam^-j with AB = (z_P,z_P)/2,
so for (z,z) <= 0 the values of two crossed walls of one dihedral subgroup differ by a factor >= (3+sqrt5)/2;
(d) per value-range counting: walls in one dyadic range pairwise intersect or are asymptotic, hence all have an
endpoint among <= 6 ideal points; non-cusp points carry one wall, cusp points carry <= 6 crossings outside the
horoball {y > w} plus one consecutive block (= one A~1 run); <= 42 macro-steps per range; (e) spacelike z: the SLP
line is perpendicular to l = z^perp; same-side walls differ by factor cosh(arccosh 1.5) = 1.5, walls crossing l
pass within arcsinh(1) of the foot o, giving <= 84 steps; (f) crossings outside H^2 (only when some pairing is >= 3
and z is outside the closed future cone) stay in the caps at ONE ultra-ideal vertex, i.e. they are walls of one
non-affine dihedral subgroup: <= 2 ceil(log2 B) + 1 of them; a degenerate passage through a cusp point is one run.
The A~2 jump (NOTES Lemma 10) is specified (alcove of the normalised point + Kac (6.5.2) + bisection on T) but
NOT implemented.
Consequence: with Theorem G *as stated*, n = 4 would need <= 4X + 3(4X+1)(146X+173) = O(X^2) macro-steps. But see 5.

**4. Experiments (COMPUTED, exact integers/rationals unless noted).**
| script -> output | result |
|---|---|
| u1_cycles.py -> out/u1_cycles.jsonl | rank 3 (all GCMs, entries <= 3) and rank 4: position cycles (bounded infinite plays) only inside affine components (A~1, A~2, A~3) |
| u2_doubling.py -> out/u2_doubling.jsonl | rank-3 growth games: max abs position doubles within <= 3 macro-steps (A~1 runs compressed) for all Lorentzian (a,b,c) <= 5 |
| u3_spacelike.py -> out/u3_spacelike.jsonl | spacelike z, starts up to 1e5, adversarial: <= 15 firings per x64 growth for types without A~1 pairs, independent of scale |
| u4_slp3.py -> out/u4_slp3.jsonl | SLP, 20000 rank-3 Lorentzian games, all causal types, X <= 40: macros <= 1.00 (X+1) |
| u4b_outside.py -> out/u4b_outside.jsonl | strictly-outside crossings only for entries >= 3, <= 29 per game, crossed roots span rank <= 2 (one pencil), as Lemma 11 says |
| u5_fastcheck.py -> out/u5_fastcheck.jsonl | closed-form A~1 runs = naive SLP on 6000/6000 games; X up to 400: macros <= 0.772 (X+1), up to 2^193 firings compressed |
| u6_episodes.py -> out/u6_episodes.jsonl (float ACCEL-R) | 10227 rank-3 episodes of real descents (n = 4, 5): Lorentzian 6187 (z future 3028, spacelike 1695, lightlike/zero 1464), 2472 Lorentzian with a pairing >= 3 and z not future |
| u7_thmG_gap.py, u7b_example.py -> out/u7_thmG_gap.jsonl, out/u7b_example.txt (float ACCEL-R) | see item 5 |

**5. Gap in Theorem G (FALSE as stated; COMPUTED with float heights, exact Gram).** Fact (d) of the accel REPORT
("two episodes of one call are separated by a thick step or by the end of the call") is false: a top reduction can
end with y BELOW all its positive partners sigma in S; the case-2 stop is then not covered by fact (b) (Lemma 1(d)
needs y to be the bigger vector), and the next step can be another episode. In 15108 float ACCEL-R descents at O+
(n = 3..10): 2105 descents contain a call with >= 2 consecutive episodes (none for n = 3), at most 3 in a row; the
inequality E_l <= T + 1 used in the proof fails in 45 descents; sum_l E_l <= 12 (T+1) always. Concrete n = 4
instance: out/u7b_example.txt. Theorem R3 (ACCEL, n = 3) is not affected (its thin-run analysis handles the drop of
t below m, item (iv)). Repair needed: CONJECTURED that a call ACCEL-R(I) has at most |I| - 1 consecutive episodes
without a thick step; this would give E_l <= (n-1)^{l+1} (T+1) and hence, with item 3, O(X^2) macro-steps for n = 4
and poly(X) for every fixed n (exponent independent of n, constant exponential in n).

**6. General r (partial).** PROVED for every rank: SLP legality, reducedness of legal plays (S1), closedness of
inversion sets on dihedral subgroups (S2), and the monotone-value Lemma 5 for Lorentzian U (signature (r-1,1)) and
(z_U,z_U) <= 0; also three pairwise intersecting walls share a (finite or ideal) point in any Lorentzian rank.
NOT available: (i) a bound on families of walls crossed by a geodesic of H^{r-1} that pairwise intersect or are
asymptotic (four or more pairwise intersecting walls need not be concurrent; finite parabolics of rank up to r-1
and affine cusps of rank up to r-1 appear); (ii) any hyperbolic geometry when the signature has >= 2 negative
directions; (iii) closed forms for affine cusps of rank >= 3 inside the SLP (straight-line alcove walks + bisection,
as in Lemma 10, should work). CONJECTURED: UG for Lorentzian GCMs of every rank via the SLP, with per-range bounds
depending only on r; COMPUTED support only from the accel moonshot's E7b (terminating games) and u1 (no bounded
infinite plays outside affine components in rank 4).
Note: the accel E7/E7b experiments only tested terminating games (built backwards from a dominant end); infinite
games cut by the budget (z spacelike/past) are the typical case for rank-3 episodes in real descents (u6) and are
covered by items 3-4 here.

**7. What a proof requires of the algorithm / write-up.**
 - Top reduction for r = 3: replace "case-1 firings with periodic-run jumps" by the SLP (any f' in the open
   chamber; f0 = Perron vector of 2I - A for the proof) with closed-form A~1 runs (code/slp_fast.py), stopping at
   the first case-2 crossing; for S of type A~2 the jump of Lemma 10. Exact arithmetic: comparisons of
   -q_i/p_i are comparisons in Q(rho) when g = h.
 - writeup sec:ug: define affine macro-steps as closed-form compositions of case-1 firings (partial J-plays), not
   only maximal allowed J-plays, and stopping positions as T-positions (that is what Theorem G uses).
 - Theorem G: fix fact (d) (item 5) before claiming polynomiality for n = 4.

**8. Next steps.** (1) Repair Theorem G's episode count (item 5): prove a bound on consecutive episodes per call,
or change the episode (e.g. continue with the partner when y drops below it). (2) Implement and test the A~2 jump
(Lemma 10). (3) Integrate the SLP top reduction into an exact ACCEL-R for n = 4 and test the O(X^2) bound at frames.
(4) Lorentzian rank r: per-range bounds in H^{r-1} using the integrality (pairings in Z) of the root system.
