# Moonshot "ugr" — Conjecture UG in general rank: running notes

Goal: prove Conjecture UG (writeup sec:ug, Conjecture 8.14) for general rank r, or the strongest partial results,
building on the rank-3 proof in docs/moonshots/ug (NOTES "Rank-3 theorem", REPORT).
Labels: PROVED / COMPUTED / CONJECTURED / FALSE. Code in code/, outputs in out/.
Conventions as in ug/NOTES: A symmetric GCM, alpha_i, (z, .) = (y_0, .) (z = start vector), p = positions,
q = positions of f' (q = -g initially), SLP = straight-line play lambda_T = f' + T z, T-position = p <= 0 or some
p_i > 0 with p_i h_i >= H. C = {lam : (lam, alpha_i) <= 0} (closed fundamental chamber), X = W C Tits cone.

## Journal

- 2026-11-12 start. Read ug REPORT/NOTES (rank-3 proof), accel REPORT, writeup sec:ug.
  First ideas (to be checked):
  (I1) In ANY rank and signature: for a non-affine infinite dihedral reflection subgroup W', the crossed walls of W'
       are an initial segment a_0..a_k of one ray (Dyer + (S2)); values V_j = A lam^j + B lam^-j; at most 4 of them in
       a dyadic value range (2 per monotone side), 1 if AB <= 0.
  (I2) Lorentzian + (z_U,z_U) <= 0: walls crossed with values in [V,2V) have pairwise |pairing| <= 2 (ug Lemma 5 +
       (S2), valid in rank r). If their span S is nondegenerate, each is determined by its pairings with a basis of S
       inside the family => at most 5^r walls. If S is degenerate, its radical is an isotropic line xi (Lorentzian),
       all walls pass through the cusp xi.
  (I3) Real roots with pairing +-2: xi = beta + beta' (both positive, pairing -2) reduces by simple reflections with
       (xi, alpha_i) > 0 to an element of Kac's K (connected support) => xi is a positive imaginary root, W-conjugate
       to delta_J of an affine standard parabolic J, and xi lies in the Tits cone. Any signature.
       Consequence: GCMs with entries in {0} u {<= -3} have no pairs with |pairing| in {1,2} (Tits: finite subgroups
       lie in conjugates of finite parabolics).
  (I4) Star of a face is convex => the SLP crossings inside v W_J C are consecutive (any J, any signature).
  (I5) Cusp xi (Lorentzian): hemispheres not through xi have radius <= 2 s (s = spacing of the affine walls), so the
       horoball {t > 2s} lies in star(xi); crossings of xi-walls outside star(xi) lie on two low arcs: O(r^2).
  Plan: (1) general-rank exact SLP code + experiments in Lorentzian and higher signature (no-affine GCMs first);
  (2) write the Lorentzian rank-r proof; (3) affine jumps (closed form) for general affine types; (4) higher
  signature: theory/experiments; application (frames).
- code/slpr.py: general-rank exact SLP (integer arithmetic; g, h positive integers) + closed-form A~1 runs in
  any rank (run_state/run_cost/run_length). Check (scratch t_fast.py): closed-form = naive SLP on 3000/3000 random
  games of rank 3..6 with A~1 pairs (same end p, q, H, kind, #firings). Bug fixed 2026-11-12 in root tracking of
  slp_naive (column update order); E3 rerun after the fix.
- E1 (code/e1_random.py -> out/e1_random.jsonl): 4000 random games, rank 4..8, entry sets {0,3,4,5,8} (no affine
  subdiagram), {0,2,3,4} (A~1 only), {0,3,10,30}; signatures with 1..4 negative eigenvalues. Random starts are easy:
  macros <= 0.76 (X+1) in every class, max 3 macro-steps with first value in one dyadic range, X up to 160.
- E2 (code/e2_search.py -> out/e2_search.jsonl): 480 hill-climbing searches (400 steps each, X = 40) over starts p and
  heights h maximising the per-dyadic-range macro count. Without entries 1 (no affine subdiagram of rank >= 3):
  max 4 per range, macros ~ 0.75 X at X = 20..160, for 1, 2 AND 3 negative eigenvalues. With entries 1 (A~k, D~, E~
  subdiagrams, only A~1 compressed): blow-up (5000-macro cap, up to 2048 per range) -- affine blocks of rank >= 3
  must be compressed, as expected.
- E3 (code/e3_outside.py -> out/e3_outside.jsonl, out/e3_outside_bigX.jsonl): Lorentzian rank 4..6, f' ~ Perron
  vector (timelike), crossings at spacelike lambda_T ('outside H^{r-1}'): 2802 games with outside crossings (X up to
  250). ALWAYS: the outside crossings are the last ones (consecutive), and the node indices fired after the exit form
  a proper subset I (|I| <= r-1) with A_I Lorentzian (2..4 nodes), affine A~1, or finite (A1, A1xA1): the SLP after
  the exit stays in the star of the face F_I of the exit chamber.  => CONJECTURED Lemma O (rank-r analogue of ug
  Lemma 11): after the exit time the SLP is the SLP of a parabolic subgame of rank < r.
  Hypothesis 'I^c = vertices with (lambda, e_k) > 0' is FALSE (761 of 14379 outside crossings violate it).
- 2026-11-12 (cont.): next: code/affine.py (closed-form W_J action for connected affine J of type A~,D~,E~: alcove
  location by rounding in the root lattice + finite reduction, action on all positions and heights by Kac (6.5.2)
  t_b(v) = v + (v,delta) b - ((v,b) + |b|^2 (v,delta)/2) delta), and code/slp_aff.py (SLP with affine star blocks by
  bisection on T; check vs naive SLP).
- 2026-11-13 resumed after usage limit. affine.py written and CHECKED: closed-form alcove location + action
  (positions of all r nodes, height increment, number of crossed walls) = naive W_J reduction on 2814 random
  instances (J of sizes 2..5 inside random GCMs) and 218 explicit D~4, D~5, D~6, E~6, E~7, E~8, A~5 instances with
  0..2 extra nodes (scratch t_aff.py, t_aff2.py): 0 mismatches. Next: test slp_aff.py vs naive SLP.
- code/slp_aff.py (SLP with affine star blocks, bisection on T with one naive look-ahead firing per step) CHECKED
  against the naive SLP: 1440 random games (ranks 3..7, entries with 1's) + 180 hard games from E2 ('one' class):
  identical end states (p, q, H, kind, #firings). Important: degenerate passages (the line through a face F_J
  with |J| >= 2, all J-walls crossed at one time, ties broken by index) occurred in E2's adversarial instances
  (the search produced p_J proportional to h_J with g = h): there the naive SLP plays a tie-broken affine
  numbers game at fixed T (4185 firings in one example). They disappear for generic f' (g random): the bad f'
  lie in countably many proper subspaces span(F) + R z; in theory use a symbolic perturbation of f'. All later
  experiments use random g in [1e6, 2e6]^r.
- E4 launched (code/e4_affine.py -> out/e4_affine.jsonl): hill-climbing with slp_aff, entries incl. 1, ranks 4..8.
