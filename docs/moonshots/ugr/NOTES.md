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
- E4 result (out/e4_affine.jsonl, 400 searches, 150 hill-climbing steps each): with closed-form affine blocks and
  generic f', max 6 macro-steps with first value in one dyadic range, macros <= 1.04 (X+1) for X = 40..320, in
  classes with 0..4 negative eigenvalues (entries incl. 1: affine J of sizes 2..5 present). No blow-up.
- E5 (code/e5_frames.py -> out/e5_frames.jsonl): float ACCEL-R at O+ (as ug/u6), n = 4..9, 977 wild instances,
  86609 top reductions. Ambient form (symmetrised Euler form of Q_0): one negative eigenvalue in 659/977 instances,
  2 in 270, 3 in 37, 4 in 4; degenerate in 7. Gram(S) types: finite, psd-degenerate (affine), Lorentzian
  (r = 2..8: 56156), Lorentzian-degenerate (541), >= 2 negative eigenvalues (8190, r = 4..8). z types for Lorentzian
  S: future 33079, spacelike 22096, null 885, past 1; 13835 episodes are Lorentzian with a pairing >= 3 and z not
  future (so outside crossings matter in practice).
- E3 extended (out/e3_outside_big.jsonl: entries up to 10, rank up to 7): 1383 games with outside crossings, all
  consecutive at the end; the fired set after the exit is proper in 1382; ONE COUNTEREXAMPLE to Lemma O as stated
  (seed 200380, A = [[2,-10,0,0],[-10,2,0,-1],[0,0,2,-2],[0,-1,-2,2]], p = [10,-36,-46,32], g = [8010,8052,166,834],
  h = [1,1,15,3], X = 40): after the exit the SLP fires 2,3,0 (star of the cusp e_1, stabiliser A~1 + A1 = {0,2,3},
  crossed at SPACELIKE points) and then 1,0,1,0,... (star of the ultra-ideal edge F_{01}, a_01 = 10). So Lemma O is
  FALSE; replaced by Lemma O' (CONJECTURED): the outside part splits into a bounded number of consecutive phases,
  each inside the star of a proper face. Phase counts being computed (code/e3_outside.py now records 'phases').
- PROVED facts about the outside part (any rank, Lorentzian): (O1) if lam in a chamber D is spacelike, every facet
  wall of D either meets the polar hyperplane P_lam = lam^perp cap H or lies in {(., lam) < 0}; (O2) the set
  M_T = {facets of the current chamber whose walls meet P_T} is non-decreasing in T along the outside part,
  preserved (as index set) across crossings, and contains every crossed facet. COMPUTED: M_T monotone in all
  14379 outside crossings tested, but M_T = [r] occurs (2227 crossings), so (O2) alone does not give Lemma O'.

## Rank-r theory (written 2026-11-13)

Setting: A symmetric GCM of rank r, realization (V, ( , ), alpha, h), U = span(alpha). When A is nondegenerate,
z_U in U denotes the vector with (z_U, beta) = (y_0, beta) for beta in U (only (y_0, .)|_U matters for the game).
The SLP (ug Lemma 4) is legal and reduced in any rank; the walls crossed up to time T are the positive roots beta
with T (z, beta) > g(beta), g = -(f', .) > 0 on positive roots. Values v = (z, beta) of crossed walls are integers in
[1, B). A *macro-step* is a single firing or an *affine block*: a maximal run of consecutive SLP crossings inside
the star v W_J C of a face F_J (J connected affine) -- a composition of case-1 firings, computed in closed form
(Lemma F). f' is taken generic (no 'degenerate passage': the line never meets span(F) for a face F of codim >= 2;
in an algorithm: symbolic perturbation of f').

### Lemma A (dihedral rays; any rank, any signature) -- PROVED
Let w be the element reached by a legal play, W' an infinite non-affine dihedral reflection subgroup (canonical
simple roots delta1, delta2, m' = -(delta1, delta2) >= 3, rays a_j = u_{j+1} delta1 + u_j delta2). (a) The crossed
walls of W' (roots of W' in Inv(w)) lie on ONE ray (ug (S2)). (b) Their values V_j = (z, a_j) = A lam^j + B lam^-j,
lam = (m' + sqrt(m'^2 - 4))/2 >= 2.618, AB = (z_P, z_P)/2 where z_P is the projection of z to P = span(delta1,delta2)
(the computation of ug Lemma 5 uses only that P has signature (1,1)). (c) If (z_P, z_P) <= 0, two crossed walls of
W' have values differing by a factor >= 2.618. (d) In general at most 4 crossed walls of W' have values in any
[V, 2V): the positive sequence V_j satisfies V_{j+1} + V_{j-1} = m' V_j, is valley-shaped, and on each monotone
side every step after the first at least doubles (V_j >= V_{j-1} => V_{j+1} >= (m'-1) V_j >= 2 V_j).
(c) holds for every dihedral plane P when U is Lorentzian and (z_U, z_U) <= 0 (P^perp positive definite).

### Lemma B (pairing +-2 => cusp in the Tits cone; any signature) -- PROVED
If beta, beta' are real roots with (beta, beta') = +-2, beta != +-beta', the dihedral reflection subgroup they
generate is of affine type; with its canonical simple roots delta1, delta2 (positive, pairing -2) put
xi = delta1 + delta2 (isotropic, in Q^+). Then xi is a positive imaginary root, W-conjugate to xi' in Kac's set K
with supp(xi') of affine type; in particular xi lies in the Tits cone X, and the stabiliser of xi contains a
conjugate of the affine parabolic W_{supp xi'}.
Proof. If (xi, alpha_i) > 0 then delta1, delta2 != alpha_i (else (xi, alpha_i) = 2 - 2 = 0), so s_i delta1,
s_i delta2 are positive roots with pairing -2 and s_i xi has smaller height; iterate to xi' = w xi = gamma + gamma'
with (xi', alpha_i) <= 0 for all i. supp(xi') = supp(gamma) u supp(gamma') is connected (if the two supports were
disjoint and non-adjacent, (gamma, gamma') = 0). So xi' in K [Kac, Ch. 5], hence a positive imaginary root, and
xi' in C (our sign convention). Isotropy: 0 = (xi', xi') = sum_i xi'_i (xi', alpha_i) with all terms <= 0, so
(xi', alpha_i) = 0 on supp(xi'); a connected GCM with a positive null vector is affine [Kac, Ch. 4]. QED.
Corollaries. (i) If A has no affine sub-diagram, no two real roots have pairing +-2. (ii) If moreover A has no
entry -1 (finite parabolics are products of A1's), no two real roots have pairing +-1 (a pair with pairing +-1
generates a dihedral group of order 6, which lies in a conjugate of a finite standard parabolic subgroup by Tits'
theorem on finite subgroups of Coxeter groups). So for GCMs with off-diagonal entries in {0} u {<= -3}, distinct
real roots are orthogonal or have |pairing| >= 3.

### Lemma C (stars are convex; any J, any signature) -- PROVED
For v in W and J subset [r]: v W_J C cap X = X cap {lam : (lam, v beta) <= 0 for all beta in Phi^+ - Phi_J}.
(=>) u in W_J permutes Phi^+ - Phi_J. (<=) take w of minimal length with lam in v w C; if beta in N(w) - Phi_J
then (lam, v beta) = 0 and lam in v s_beta w C with l(s_beta w) < l(w); so N(w) subset Phi_J, i.e. w in W_J.
Since X is convex [Kac, Ch. 3], the SLP is inside v W_J C for an interval of times, and the crossings in that
interval are walls of v W_J v^-1 (firings of nodes of J). In particular an affine block is ONE macro-step per
visit of the line to the star.

### Lemma D (families with pairwise |pairing| <= 2; Lorentzian) -- PROVED
U nondegenerate of signature (r-1, 1); F a finite set of roots with |(beta, beta')| <= 2 for all beta, beta' in F,
S = span F. (a) If S is nondegenerate, |F| <= 5^{dim S}: a basis B of S inside F has nonsingular Gram matrix, and
beta in S is determined by ((beta, b))_{b in B} in {-2,...,2}^B. (b) If S is degenerate, rad S = R xi with xi
isotropic (a totally isotropic subspace of a Lorentzian space is a line), S is contained in xi^perp (psd), all walls
of F pass through the ideal point xi, and there are roots beta in F and c != 0 with beta + c xi a root.
Proof of the last claim: let W_F = <s_beta : beta in F>. If W_F were finite it would act semisimply on S, so
S = R xi + S' with S' W_F-stable; for beta in F write beta = a xi + beta'; s_beta beta = -beta and s_beta xi = xi
give a = 0, so F subset S', contradicting span F = S. W_F acts on S/R xi through the finite group generated by the
reflections in the images of F (norm-2 vectors with integer pairings in a positive definite space: a finite root
system), so the kernel is infinite and contains some w: v -> v + phi(v) xi with phi != 0 on S; pick beta in F with
phi(beta) != 0. QED.

### Lemma E (cusp count; Lorentzian, crossings at timelike points) -- PROVED
Let xi be isotropic with two roots beta, beta + c xi (c != 0) in xi^perp. In the upper half-space model of H^{r-1}
with xi = infinity, walls through xi are vertical hyperplanes; the roots in xi^perp project to a finite simply-laced
root system Phi_bar in xi^perp / R xi (rank <= r-2, at most N(r-2) positive roots, N(n) = max number of positive
roots of a rank-n ADE system <= n(n-1) + 64). (a) Every wall H_gamma not through xi is a hemisphere of radius
R_gamma <= 2 s_a for every direction a in Phi_bar having >= 2 vertical walls, s_a = their minimal spacing.
[Chart (mu, xi) = -1, mu = x + s xi + eta: a non-vertical wall is s = L_gamma(x) with
2 L_gamma(x) - |x|^2 = R^2 - |x - m|^2, R = sqrt2/|(gamma, xi)|; the vertical walls beta, beta + c' xi in direction a
are at spacing |c'|/sqrt2, and (gamma, c' xi) = (gamma, beta + c' xi) - (gamma, beta) is a nonzero integer, so
R <= sqrt2 |c'|.]  (b) Hence the horoball {height > R_max} meets only vertical walls, lies in the star of xi
(vertical-ray argument), and xi in X if the SLP geodesic enters it. (c) A geodesic segment crosses at most
6 N(r-2) vertical walls at points of height <= R_max (two arcs of horizontal extent <= R_max, or one of extent
<= 2 R_max; at most 3, resp. 5, walls per direction). (d) Inside the star of xi = v W_K C (K = J u F, J the unique
connected affine component -- two affine components would give a 2-dim totally isotropic subspace -- F finite) the
crossings are consecutive (Lemma C) and form at most |Phi_F^+| + 1 affine J-blocks (one between consecutive
F-crossings) and |Phi_F^+| F-firings: <= 2 N(r-2) + 1 macro-steps.

### Theorem L (Lorentzian, timelike crossings) -- PROVED
A nondegenerate of signature (r-1,1) (possibly reducible), any realization, f' in C° timelike and generic. Suppose
every SLP crossing up to the stop lies at a timelike point. Then the SLP with macro-steps (single firings, affine
J-blocks) reaches a T-position or the dominant end after at most
   (z_U, z_U) <= 0:   5^r ceil(log2 B)      macro-steps,
   (z_U, z_U) > 0 :   5^r (2 ceil(log_{1.5} B) + 2)  <=  5^r (3.42 log2 B + 4).
Each macro-step costs poly(r, log B, bits) exact operations (Lemma F).
Proof. (z_U,z_U) <= 0: charge each macro-step to the dyadic value range [2^t, 2^{t+1}) of its first wall. The
crossed walls F_t with values in one range have pairwise |pairing| <= 2 (Lemma A(c)). If span F_t is nondegenerate,
<= 5^r of them (Lemma D(a)). Otherwise all pass through one cusp xi (Lemma D(b)); those crossed outside star(xi) are
crossed below the horoball (Lemma E(b)), <= 6 N(r-2) of them (E(c)); macro-steps starting inside star(xi) with first
wall in F_t number <= 2 N(r-2) + 1 (E(d), choosing among candidate blocks the one crossing most walls). Since
8 N(r-2) + 1 <= 5^r, at most 5^r macro-steps per range, and there are ceil(log2 B) ranges.
(z_U,z_U) > 0: the crossings lie on the geodesic sigma = segment cap H, which lies in the plane span(f', z) and is
therefore orthogonal to the hyperplane l = z^perp cap H. Walls disjoint from l: (z, beta) = sqrt2 |z| cosh d(l, H_beta);
two such crossed walls on the same side of l that are ultraparallel are nested along sigma, so the farther one is
at distance >= arccosh(3/2) more from l (it is separated from l by the nearer one), values differ by >= 1.5. Per
range [1.5^t, 1.5^{t+1}) sqrt2|z| and side, the family has pairwise |pairing| <= 2: <= 5^r macro-steps as above.
Walls crossing l (and sigma): pass within arcsinh 1 of o = sigma cap l (right triangle in the 2-plane through o and
the two crossing points), so ultraparallel chains have length <= 2 (2 arccosh(3/2) > 2 arcsinh 1); Mirsky: two
antichains, each pairwise |pairing| <= 2: <= 2 * 5^r. QED.
Corollary L1 (PROVED). If z_U is in the closed future cone the hypothesis holds (segment from a future timelike f'
in direction z stays future timelike): UG holds with 5^r ceil(log2 B) macro-steps.
Corollary L2 (PROVED). If C has no ultra-ideal vertex (every A_{[r]-k} finite or affine), then X lies in the closed
future cone (C is spanned by future causal vectors, W preserves the future cone); for generic f' the line cannot
reach a null point of X except at cusps (non-generic), so every crossing is timelike, for every z: UG holds with
<= 5^r (3.42 log2 B + 4) macro-steps. (Finite-volume hyperbolic simplex types; exist only for r <= 10.)

### Lemma F (closed-form affine blocks; any rank) -- PROVED, implemented (code/affine.py, code/slp_aff.py)
J connected affine (A~k, D~k, E~6,7,8), delta = sum c_j alpha_j, j0 with c_{j0} = 1, J0 = J - j0. For lam with
positions mu and (lam, delta) < 0 the chamber of lam in v W_J C is v u C with u = t_b w0, where b in Z^{J0} is
obtained by rounding the finite part y = A0^{-1} nu (nu = finite pairings of lam/(-(lam,delta))) and correcting
while |(y + b, alpha)| > 1 for a root alpha (|y + b|^2 strictly decreases; O(1)-size search for fixed rank), and
w0 = greedy reduction by finite simple reflections (<= |Phi_0^+| steps). The positions of u^{-1} lam, u^{-1} z,
u^{-1} f' for ALL r nodes and the height h(u^{-1} y) follow from Kac (6.5.2) t_b(v) = v + (v,delta) b -
((v,b) + (b,b)(v,delta)/2) delta (valid in any realization: t_b is a product of reflections) and <= |Phi_0^+|
reflections; the number of crossed walls is sum_{alpha in Phi_0^+} f((lam_bar, alpha)) with f(s) = floor(s) + 1
(s > 0), floor(-s) (s < 0). The block end is found by bisection on T (the predicate 'lam_T in the star and
height > 0' holds on an initial interval of T by Lemma C and monotone heights); crossing times are ratios
g(beta)/(z, beta) of integers, so O(log(T_max) + log B + log max g) bisection steps; each step O(r^3) operations
on numbers of polynomial size (b and the coefficients are bounded by the translation length, <= poly(B)).
COMPUTED: closed form = naive reduction on 3032 instances (all types up to E~8); SLP with blocks = naive SLP on
1620 games (identical end states); E4: <= 6 macro-steps per dyadic range, macros <= 1.04 (X+1).

### Lemma O (outside crossings) -- FALSE as stated; Lemma O' CONJECTURED
Claim O ('after the exit from the light cone the SLP stays in the star of one proper face') holds in 1382/1383 large
-entry games and all 2802 earlier games but FAILS for seed 200380 (journal). Lemma O' (CONJECTURED): the outside
part is a concatenation of at most c(r) phases, each inside the star of a proper face F_I (I ⊊ [r]; A_I finite,
affine(+finite) or Lorentzian of rank < r). Conditional theorem (PROVED modulo O'): by induction on r, with the
inductive statement for arbitrary generic segments of X (Theorem L handles the timelike part, which is one
interval; each outside phase is the SLP of the projected game of W_I: a finite group (<= N(r) crossings), an affine
star (<= N(r) + 1 macro-steps), or a Lorentzian game of rank < r):
    U_r(B) <= 5^r (3.42 log2 B + 4) + 2 c(r) max(U_{r-1}(B), N(r) + 1) = O_r(log B).
- Phase counts (code/e3_outside.py -> out/e3_phases_{0,100000,200000,300000}.jsonl; 7184 games with outside
  crossings, rank 4..7): 1 phase in 7181 games, 2 phases in 3 (seeds 200380, 300614, 302328), never more. All three
  2-phase games have an A~1 pair (entry 2) joined by an entry 1 to a pair with entry 10: first a phase in the star of
  the A~1 cusp (crossed at spacelike points), then a phase in the star of the ultra-ideal dihedral face. => Lemma O'
  CONJECTURED with c(r) = 2 consistent with all data.
- E6 (code/e6_highsig.py -> out/e6_highsig.jsonl): 240 hill-climbing searches (300 steps, X = 60) on GCMs of rank
  4..6 with 2 or 3 negative eigenvalues (entries incl. 1, 2, 6, 10, 12; commuting A~1 pairs possible): max 6
  macro-steps per dyadic range, macros <= 0.79 (X+1) for X = 60..640.
- E5 sanity check: with a Lorentzian nondegenerate ambient form every Gram(S) must be finite, psd of corank 1, or
  nondegenerate Lorentzian (a degenerate subspace of a Lorentzian space is psd with <= 1-dim radical; interlacing).
  This holds in 48704 episodes; 10 episodes from 2 instances (seeds 1266, 2088) violate it -- impossible by
  interlacing, so these are float artefacts of the float ACCEL-R state (E5 is float exploration; exact Gram entries
  would be needed for a clean census).

## REPORT

### Question
Conjecture UG (writeup sec:ug, Conj. 8.14): the height-bounded numbers game on a symmetric GCM of rank r can be
played to a stopping position in poly(r)(X+1) steps (single firings / affine macro-firings), X = log2 B,
B = h(y)/min h(alpha_i). Proved for r = 3 in docs/moonshots/ug (straight-line play, SLP). Target here: general r.
Conventions as in ug: steps are single firings or closed-form compositions of case-1 firings inside an affine
parabolic W_J ('affine blocks', partial affine plays); the play ends at a T-position (p <= 0, or a case-2 firing is
available) -- what Theorem G uses. f' is generic in C° (symbolic perturbation).

### Results (labels)

**1. Tools valid in every rank and signature (PROVED; NOTES 'Rank-r theory').**
 - Lemma A (dihedral rays): the crossed walls of an infinite non-affine dihedral reflection subgroup lie on one ray,
   their values are V_j = A lam^j + B lam^-j with AB = (z_P, z_P)/2; at most 4 of them lie in any dyadic value
   range, and if (z_P, z_P) <= 0 any two differ by a factor >= (3+sqrt5)/2.
 - Lemma B: two real roots with pairing +-2 span an affine dihedral subgroup whose imaginary direction xi is a
   positive imaginary root (reduction to Kac's set K with affine support), so xi lies in the Tits cone and is a
   cusp. Corollary: GCMs with no affine sub-diagram have no root pairs with |pairing| = 2; with entries in
   {0} u {<= -3}, distinct roots are orthogonal or have |pairing| >= 3.
 - Lemma C: v W_J C cap X is convex (intersection of X with half-spaces), so the SLP visits each star once and its
   crossings there are firings of J: an affine block is one macro-step per visit.
 - Lemma F (closed-form affine blocks, all types A~k, D~k, E~6,7,8): alcove location by rounding in the root
   lattice + finite reduction; action on all r positions and on the height by Kac's translation formula t_b;
   crossing count in closed form; block end by bisection on T. Implemented exactly (code/affine.py,
   code/slp_aff.py). COMPUTED: = naive reduction on 3032 instances (incl. E~8), = naive SLP on 1620 games.
 - Degenerate passages (the line through a face F_J, |J| >= 2, all J-walls crossed at one time) occur for f' = h on
   adversarial inputs (one tie-broken block of 4185 firings at a single T, E2 instance seed 75): FALSE that the SLP
   with g = h is safe; for generic f' they do not occur.

**2. Theorem L (PROVED): Lorentzian rank r, crossings inside H^{r-1}.** A nondegenerate of signature (r-1,1), any
realization, f' timelike generic in C°, every SLP crossing at a timelike point. Then the SLP with single firings and
affine blocks reaches a T-position or the dominant end within
     5^r ceil(log2 B) macro-steps if (z_U, z_U) <= 0,     5^r (3.42 log2 B + 4) if z_U is spacelike.
 Proof outline: values in one dyadic range => pairwise |pairing| <= 2 (Lemma A); such a family with nondegenerate
 span has <= 5^{dim} members (each root is determined by its pairings in {-2..2} with a basis inside the family,
 Lemma D(a)); with degenerate span it lies in xi^perp for a cusp xi containing two parallel roots (Lemma D(b),
 via the unipotent kernel of W_F -> finite group); in the chart (mu, xi) = -1 every wall not through xi is a
 hemisphere of radius sqrt2/|(gamma, xi)| <= 2 x (spacing of parallel xi-walls), so a horoball lies in star(xi),
 the xi-walls crossed outside star(xi) lie on two low arcs (<= 6 N(r-2) of them), and inside star(xi) there are
 <= 2 N(r-2) + 1 macro-steps (Lemma E). Spacelike z: the geodesic is orthogonal to l = z^perp; same-side nested
 walls differ by factor 1.5, walls crossing l pass within arcsinh 1 of the foot (as ug Prop. 8, unchanged in
 H^{r-1}). Corollaries: (L1) z_U in the closed future cone: UG with 5^r ceil(log2 B) macro-steps; (L2) if no vertex
 of the fundamental simplex is ultra-ideal (all A_{[r]-k} finite/affine) every crossing is timelike: UG for all z.
 Each macro-step costs poly(r, X, log max|a_ij|, log max g) exact operations (bisection + O(r^3) per evaluation).

**3. Crossings outside H^{r-1} (spacelike lambda_T).**
 - Lemma O ('after the exit the SLP stays in the star of one proper face', the rank-r analogue of ug Lemma 11):
   FALSE. Counterexample (exact): A = [[2,-10,0,0],[-10,2,0,-1],[0,0,2,-2],[0,-1,-2,2]], p = [10,-36,-46,32],
   g = [8010,8052,166,834], h = [1,1,15,3], H = 2^40: after the exit the SLP fires 2,3,0 (star of the A~1 cusp,
   at spacelike points), then 1,0,1,0,... (star of the ultra-ideal edge with a_01 = -10); fired set = all 4 nodes.
 - PROVED partial structure: (O1) for spacelike lam in a chamber D, every facet wall of D meets the polar hyperplane
   of lam or lies in {(., lam) < 0}; (O2) the set M_T of facets whose walls meet the polar hyperplane is
   non-decreasing along the outside part, preserved across crossings, and contains every crossed facet. (M_T = [r]
   does occur, so (O2) does not finish the proof.)
 - Lemma O' (CONJECTURED): the outside part is a concatenation of at most c(r) phases, each inside the star of a
   proper face. COMPUTED: 7184 games (rank 4..7, entries up to 10, budgets up to 2^250): 1 phase in 7181 games,
   2 phases in 3 (all: A~1 cusp star, then ultra-ideal dihedral star), never more; outside crossings are always the
   last ones. Conditional (PROVED modulo O'): UG for every nondegenerate Lorentzian GCM, by induction on r applied
   to generic segments of the Tits cone: U_r(B) <= 5^r (3.42 log2 B + 4) + 2 c(r) max(U_{r-1}(B), N(r) + 1) = O_r(log B).

**4. Higher signatures (>= 2 negative eigenvalues): CONJECTURED (no proof).** Only Lemma A(d), Lemma B, Lemma C
and products (components' counts add) are available; the pairwise-|pairing| <= 2 property fails (cosh-shaped
dihedral values), and no hyperbolic geometry. COMPUTED evidence (exact integer SLP): E1 (4000 random games, rank
4..8), E2 (adversarial searches in the classes without affine subdiagrams of rank >= 3; the class with
uncompressed A~k blows up, as expected), E4 (400 adversarial searches with affine blocks of sizes up to 5), E6 (240
adversarial searches on GCMs with 2-3 negative eigenvalues, X up to 640): never more than 6 macro-steps with first
value in one dyadic range, macros <= 1.04 (X+1) overall, <= 0.79 (X+1) in E6.

**5. What occurs at frames (COMPUTED, float ACCEL-R at O+, E5: n = 4..9, 977 instances, 86609 top reductions).**
Ambient symmetrised Euler form: one negative eigenvalue in 659 instances, 2 in 270, 3 in 37, 4 in 4 (7 degenerate).
PROVED: if the ambient form is nondegenerate of signature (n-1,1), every Gram(S) met is finite, psd of corank 1
(one affine component plus finite ones), or nondegenerate Lorentzian (a degenerate subspace of a Lorentzian space is
psd with a <= 1-dim radical; interlacing) -- so Theorem L covers these top reductions when z is future causal
(33079 of the 56156 episodes with Lorentzian Gram(S); Theorem L only needs U = span S Lorentzian, whatever
the ambient form) and, modulo Lemma O', all of them. For n = 4 only r <= 3 occurs (ug Theorem UG3
suffices; rank-3 GCMs never have two negative eigenvalues). For n >= 5, Gram(S) with >= 2 negative eigenvalues
occurs (8190 episodes, r = 4..8), so the application genuinely needs item 4.

**6. Dependence on r.** Our per-range constant is 5^r (exponential); polynomial dependence is open (natural
examples have O(r^2) walls per range; observed <= 6). For the application a constant c(r) suffices (Theorem G's
repaired count is already exponential in n).

### Experiments (all exact integer/rational SLPs unless marked)
| script -> output | result |
|---|---|
| code/slpr.py (scratch t_fast.py) | closed-form A~1 runs in any rank = naive SLP on 3000/3000 games |
| e1_random.py -> out/e1_random.jsonl | 4000 random games r = 4..8, 1-4 negative eigenvalues: macros <= 0.76 (X+1), <= 3 per range |
| e2_search.py -> out/e2_search.jsonl | 480 adversarial searches: <= 4 per range without entries 1; with A~k (k >= 2) uncompressed: blow-up (cap 5000) |
| e3_outside.py -> out/e3_*.jsonl | Lorentzian r = 4..7, 7184 games with crossings outside H: always last, 1 phase (7181) or 2 (3); Lemma O counterexample seed 200380 |
| affine.py, slp_aff.py (scratch t_aff*, t_slpaff*) | closed-form affine blocks = naive on 3032 reductions and 1620 games |
| e4_affine.py -> out/e4_affine.jsonl | 400 adversarial searches with affine blocks: <= 6 per range, macros <= 1.04 (X+1), X <= 320 |
| e5_frames.py -> out/e5_frames.jsonl (float ACCEL-R) | census of top reductions at O+, n = 4..9 (item 5); 10 episodes from 2 instances are float artefacts |
| e6_highsig.py -> out/e6_highsig.jsonl | 240 adversarial searches, 2-3 negative eigenvalues: <= 6 per range, macros <= 0.79 (X+1), X <= 640 |

### What is needed next
1. Lemma O' (outside phases) for Lorentzian GCMs: the counterexample shows one must allow a cusp phase before a
   funnel phase; (O1)-(O2) give monotone structure. A proof would complete UG for all Lorentzian GCMs (constant
   exponential in r) and, through item 5, for all top reductions of quivers with a Lorentzian Euler form.
2. Higher signatures: a substitute for the pairwise-|pairing| <= 2 lemma (e.g. a bound on 'far' pairs with
   values in one range via the valley structure of Lemma A(d)), or a reduction to Lorentzian pieces.
3. Polynomial dependence on r of the per-range constant (families of roots with pairwise |pairing| <= 2 crossed by
   one geodesic; observed <= 6).
4. Integrate slp_aff (with product blocks for commuting affine components, needed only in higher signature) into
   an exact ACCEL-R and test at frames; the repaired episode count of Theorem G (agent 'thmg') is still required.

### Proposed write-up text for sec:ug (replace the r = 3 bullet of Remark 8.15 by these two items)
\item A third moonshot (\code{docs/\allowbreak moonshots/\allowbreak ugr}) treated general $r$, with the
straight-line play and closed-form affine blocks: maximal runs of the play inside the star $vW_JC$ of a face of
affine type $J$ ($\tilde A_k,\tilde D_k,\tilde E_{6,7,8}$), computed by rounding in the root lattice of $J$, the
translation formula $t_b(v)=v+(v,\delta)b-((v,b)+\tfrac12(b,b)(v,\delta))\delta$, and bisection on the time
parameter. Stars are convex, so each visit of the play to a star is one step. Proved: if $A$ is nondegenerate of
signature $(r-1,1)$ and every crossing of the play lies inside the hyperbolic space (for instance if the projection
of $y$ to the span of the $\alpha_i$ lies in the closed future cone, or if no vertex of the fundamental simplex is
ultra-ideal), the play reaches a stopping position of the kind ACCEL needs after at most $5^r(3.42\log_2B+4)$ steps,
and at most $5^r\lceil\log_2B\rceil$ when the projection of $y$ is not spacelike. The proof replaces the planar
rigidity of the rank-$3$ case by two facts: walls whose values lie in one dyadic range pairwise meet or are
asymptotic, and such a family either has at most $5^r$ members or passes through one cusp, where walls not through
the cusp are hemispheres of radius at most twice the spacing of the cusp walls. Crossings outside the hyperbolic
space are not covered: the rank-$3$ fact that they stay near one ultra-ideal point fails in rank $4$ (an exact
counterexample is recorded), and the conjectured replacement allows a bounded number of such phases. For
signatures with two or more negative directions nothing is proved. These cases do occur in descents for $n\ge5$.
\item Computed evidence for general $r$: in $640$ adversarial searches over symmetric Cartan matrices of
ranks $4$ to $8$ with up to four negative eigenvalues, with exact arithmetic and $X$ up to $640$, the
straight-line play with affine blocks never needed more than $6$ steps whose first value lies in one dyadic range,
and at most $1.04\,(X+1)$ steps in all ($480$ further searches on matrices without affine subdiagrams of rank at
least $3$ gave at most $4$ per range). The play must start from a generic point: with the default choice, inputs
were found on which it passes through an affine face and plays thousands of firings at one time.
Suggested restatement of Conjecture~\ref{conj:UG} (what ACCEL and Theorem~G use): steps are single firings or
closed-form compositions of allowed firings inside an affine parabolic subgroup, the game is stopped at a position
where $p\le0$ or a firing would make the height nonpositive, and the bound $q(r)(X+1)$ may be weakened to
$c(r)(X+1)$ for the polynomiality of the descent at each fixed $n$.
