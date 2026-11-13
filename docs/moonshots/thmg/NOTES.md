# Moonshot "thmg" — running notes

Goal: repair the episode count of Theorem G (accel moonshot) so that UG at ranks r < n gives a poly(X) descent at
rank n; with UG3 (ug moonshot) this gives rank 4. Labels: PROVED / COMPUTED / CONJECTURED / FALSE.
Code in code/, outputs in out/. Final report under "## REPORT" at the end.

## Journal

- 2026-11-12 start. Read accel REPORT/NOTES (ACCEL, R3, Theorem G, facts (a)-(d)), accelr.py, ug REPORT/NOTES
  (UG3 via SLP, T-positions, gap item 5, u7b example), writeup sec 3-4, 6.5-6.6, 8 (R1, Thm selectdecide, sec:ug,
  Remark ugstatus).
- KEY OBSERVATION (to be written up as Lemma D'): if an episode of a call ACCEL-R(I) is followed DIRECTLY by another
  episode of the same call (no thick step in between, call not finished), then its top reduction lowered h(y) by a
  factor > 2. Reason: the T-position is not dominant, so some sigma in S has p = (y', sigma) > 0, p h(sigma) >= h(y').
  If h(sigma) < h(y'): case 2 with y' bigger -> k >= 1 -> thick (fact (b)) -> next step thick, contradiction.
  So h(sigma) > h(y') (no ties in a positive pair). The macro-move of sigma by y' is not thick, which (Lemma 1/2)
  forces case 1 and h(sigma) - p h(y') > h(sigma)/2, i.e. p h(y') < h(sigma)/2. And h(sigma) <= h(y_start) because
  y_start was the top of I at the start of the episode and heights at each index never increase. So
  h(y') < h(y_start)/2: Psi drops by > 1 during that top reduction.
  => with D = #such episodes, T + D <= Psi_0 <= nX, and E_l <= E_{l-1} + T_l + D_l, E_l <= 1 + T + D <= 1 + nX.
  => Theorem G holds with the ORIGINAL bound nX + (n-1)(nX+1) max_{r<n} U_r(X). Next: write the full proof,
     check every hypothesis, then exact implementation.
- t0 (code/t0_float_check.py -> out/t0_float_check.jsonl; float ACCEL-R exactly as u7, seeds 0..2999): 30548
  descents (n = 3..10): Lemma D' holds in all (max h_end/h_start over directly-followed episodes = 0.4889 < 1/2),
  E_l <= E_{l-1} + T_l + D_l always, T + D <= Psi_0 always; 5447 descents have D > 0; up to 4 consecutive
  episodes; old bound E_l <= T + 1 fails in 74. (Float only: exploration; exact check below.)
- NEXT: exact ACCEL-R (code/xaccelr.py): exact thick search, SLP top reductions of any rank with closed-form A~1
  runs (rank-r version of ug Lemma 9 formulas), A~2 jump (ug Lemma 10, parametrised by rational u with
  mu(u) = q/g_d + u (q d + g_d p)/g_d), per-episode statistics and exact checks of Lemma D'.
- code/xaccelr.py (exact ACCEL-R): first version used g = h in the SLP (as ug/code/slp.py). AUDIT POINT: the
  H^2 arguments of UG3 (Props 7, 8, Lemma 11(e)) start the segment at a TIMELIKE f' (f0 = Perron vector); with
  g = h the point f' can be spacelike when some a_ij >= 3. Changed the default to gmode 'perron': for connected
  Lorentzian S, c > 0 rational with A c < 0 (rationalised least eigenvector, checked exactly) and g = -A c, so
  f' = sum c_i alpha_i is in the open chamber and (f', f') = c^T A c < 0. Rational q = -g also makes the SLP
  comparisons rational. (First rational attempt by rounded power iteration failed on Gram entries ~1e64; fixed.)
- x1 (code/x1_u7b_exact.py -> out/x1_u7b_exact.txt): u7b counterexample reproduced EXACTLY at the u7b value of s
  (a rational not equal to the solver's current grid rationals; any rational in the window is a grid value):
  top-level call: ... episode (top 0, ends 'T-below' after 11 firings, h_end/h_start = 0.042) directly followed
  by episode (top 1, dominant). Lemma D' holds exactly. Same with the SLP rule. Ends = plain Descent ends.
- x2 (code/x2_validate.py), x3 (code/x3_slp_unit.py): running (see below).

## Theorem G' (repaired Theorem G): statement and proof (written 2026-11-12)

### Setting and definitions
Setting S (accel REPORT item 0): phi generic, Inv(phi) finite, P = P_phi, Pi = Pi_phi, h = phi,
h_min = min_{pi in Pi} h(pi); every beta in P lies in N Pi (Lemma tits), so h(beta) >= h_min and
{beta in P : h(beta) <= c} is finite for every c. A state Gamma = (gamma_1..gamma_n) is a Z-basis of the root lattice
inside P obtained from the initial basis by moves gamma_i -> +-s_{gamma_j}(gamma_i). H_0 = max_i h(gamma_i^0),
X = log2(H_0/h_min), Psi(Gamma) = sum_i log2(h(gamma_i)/h_min) >= 0, Psi_0 = Psi(Gamma^0) <= nX.
Positive pair: i != j with alpha = (gamma_i, gamma_j) > 0; then h(gamma_i) != h(gamma_j) (h strictly increases
along a ray of the dihedral subsystem, accel Lemma 1(b),(c)).
Macro-move of a positive pair {x, y}, h(x) < h(y), alpha = (x, y):
  (div) alpha = 2 and h(y) < 2h(x): (x, y) <- (beta_1, beta_2) (canonical simple system of <s_x, s_y>, one
        Euclidean division); gain h(x)h(y)/(h(beta_1)h(beta_2));
  (mv)  otherwise y <- eps (y - alpha x), eps = sign h(y - alpha x) (nonzero: y - alpha x is a root, phi generic);
        gain h(y)/h(y_new).
Thick: gain >= 2.
(F1) [accel Lemmas 1-2, "Division"] a macro-move lowers the moved heights and is a composition of admissible moves
     (Lemma F moves when eps = +1, Lemma R moves when eps = -1, the division = Lemma R ray moves + one Lemma F move).
(F2) [case 2 of the bigger vector is thick] h(x) < h(y), alpha = (x,y) > 0, h(y) - alpha h(x) < 0 => the
     macro-move of {x, y} is thick. (accel Lemma 1(d): y - alpha x = -a_{k-1} with alpha >= 2, k >= 1, since for
     k = 0 or alpha = 1 it is beta_2 > 0. alpha >= 3: ratio <= 1/4 (Lemma 2(a)); alpha = 2: k >= 1 <=> h(y) < 2h(x),
     division, gain >= 7 + 4 sqrt 3 (Lemma 2(b)).)
(F3) [non-thick pairs are cross-scale] if the macro-move of {x,y} (h(x) < h(y)) is not thick, then
     alpha h(x) < h(y)/2. (By (F2) and Lemma 2(b) it is (mv) with eps = +1, and gain h(y)/(h(y) - alpha h(x)) < 2.)
Numbers game (ug NOTES "Setting and goal") for an obtuse S inside a state and a further vector y of the state:
firing at sigma in S allowed iff p_sigma := (y, sigma) > 0 and h(y) - p_sigma h(sigma) > 0 (case 1);
y <- s_sigma(y) = y - p_sigma sigma (a move of the state with eps = +1: a Lemma F move; it lowers h(y)).
T-POSITION: p_sigma <= 0 for all sigma in S (dominant), or some sigma in S has p_sigma > 0 and
p_sigma h(sigma) >= h(y). A TOP REDUCTION = finitely many macro-firings (each a composition of allowed firings)
ending at a T-position.
Hypothesis UG_r(U) (U non-decreasing): for every such (S, y) with |S| = r, the algorithm's top reduction uses at most
U(X_S) macro-firings, X_S = max(0, log2(h(y)/min_S h)).
[UG3 (ug REPORT item 3) is exactly UG_3(146X + 173) for the SLP (timelike f' for Lorentzian A) with M1/M2/M3:
its realisation hypotheses hold: A = Gram(S) is a symmetric GCM (roots of norm 2, integer pairings <= 0 since S is
obtuse), S is linearly independent (part of a basis), p is integral, h > 0 on S and on y.]

ACCEL-R(I), I a set of indices:
  loop: (1) if I contains no positive pair: return;
        (2) elif some positive pair in I has a thick macro-move: perform one (a THICK STEP of this call);
        (3) else (an EPISODE): choose y in I with h(y) = max_I h; call ACCEL-R(I - {y}); then a top reduction of y
            modulo S := I - {y}.
Levels: ACCEL-R({1..n}) has level 0; the call made by an episode of a level-l call has level l+1 (|I| = n - l).

### Lemma A (invariants; PROVED)
(a) Every step changes only vectors with index in I, by compositions of moves; the state stays a state.
(b) The height at each index never increases; a thick step lowers Psi by >= 1; a firing lowers h(y).
(c) When the sub-call of an episode returns, S = I - {y} has no positive pair (obtuse), so the top reduction is a
    numbers game on the symmetric GCM Gram(S); the top reduction changes only the vector at index y.
Proof: (F1), the firing rule, and "a call returns only at (1)". QED

### Lemma B (progress, termination, end; PROVED)
Each loop iteration of a call lowers at least one height. ACCEL-R terminates, and ACCEL-R({1..n}) ends at Pi.
Proof. Thick steps lower heights (F1). Episode: if the sub-call changes nothing, S was already obtuse. If moreover
the top reduction made no firing, y was at a T-position; not a dominant one, since then I (S obtuse, p <= 0) would
have no positive pair, contradicting (1). So some sigma in S has p_sigma > 0 and p_sigma h(sigma) >= h(y); y is a
top of I and the pair is positive, so h(sigma) < h(y), and h(y) - p_sigma h(sigma) < 0 (nonzero by genericity);
(F2) gives a thick macro-move, contradicting that (2) was not taken. Termination: by induction on |I|; heights lie
in the finite set {h(beta): beta in P, h(beta) <= H_0} and never increase, and each iteration lowers one. At the end
the full basis has no positive pair, i.e. is obtuse, hence equals Pi (Kac + Dyer, proof of Lemma R1). QED

### Lemma D' (consecutive episodes; PROVED) -- replaces the false fact (d) of accel Theorem G
Let an episode of a call ACCEL-R(I) have top index y; let y_s be the vector at index y when the episode starts and
y_e the vector when its top reduction ends. If the next step of the SAME call is again an episode, then some
sigma in S has p := (y_e, sigma) > 0 and 2 p h(y_e) < h(sigma) <= h(y_s); in particular h(y_e) < h(y_s)/2.
Proof. After the top reduction S is still obtuse (Lemma A(c)). The call does not return, so I has a positive pair,
which contains y_e: the T-position is not dominant, and some sigma in S has p = (y_e, sigma) > 0 and
p h(sigma) >= h(y_e). If h(sigma) < h(y_e), then h(y_e) - p h(sigma) < 0 (nonzero by genericity) and (F2) gives a
thick macro-move: the next step would be a thick step. Hence h(sigma) > h(y_e) (no ties in a positive pair), and as
the macro-move of {y_e, sigma} is not thick, (F3) with x = y_e, y = sigma gives p h(y_e) < h(sigma)/2. Finally, at
the start of the episode y_s was a top of I, so every index of S had height <= h(y_s), and heights never increase
(Lemma A(b)): h(sigma) <= h(y_s). QED
(Fact (d) of accel Theorem G claimed that consecutive episodes cannot occur; they can (u7b, x1), but each such
episode halves its top vector, i.e. pays for itself in the potential Psi.)

### Theorem G' (PROVED, any n; repaired Theorem G)
Assume UG_r(U_r) for 1 <= r <= n-1. Let T_l, E_l, D_l be the numbers of thick steps, of episodes, and of episodes
directly followed by another episode of the same call, in calls of level l; T = sum T_l, D = sum D_l. Then
 (i)   T + D <= Psi_0 - Psi_end <= Psi_0 <= nX;
 (ii)  E_l <= E_{l-1} + T_l + D_l (E_{-1} := 1), hence E_l <= 1 + T + D <= 1 + Psi_0; E_l = 0 for l >= n-1;
 (iii) #macro-steps (thick steps + macro-firings) <= T + sum_{l=0}^{n-2} E_l U_{n-1-l}(X)
                                                  <= Psi_0 + (1 + Psi_0) sum_{r=1}^{n-1} U_r(X)
                                                  <= nX + (nX + 1) sum_{r=1}^{n-1} U_r(X)
       (<= nX + (n-1)(nX+1) max_{r<n} U_r(X): the bound claimed for Theorem G holds).
Proof. (i) Psi >= 0 never increases; a thick step lowers it by >= 1 (Lemma A(b)); the top reduction of a directly
followed episode lowers log2 h(y) by > 1 and no other height (Lemmas D', A(c)); these are disjoint operations.
(ii) In a call of level l with episodes e_1..e_m, for i < m the call performs between e_i and e_{i+1} either some
thick step (counted in T_l; distinct i give distinct thick steps) or nothing (then e_i is counted in D_l); so
m <= 1 + (its thick steps) + (its D-episodes). The level-l calls are one per episode of level l-1 (one call at
level 0); summing gives (ii); induct. A call of level >= n-1 has |I| <= 1 and returns at once.
(iii) An episode of level l reduces y modulo |S| = n-1-l = r vectors with X_S <= X (h(y) <= H_0 by Lemma A(b),
min_S h >= h_min); UG_r gives <= U_r(X) macro-firings. QED

### Lemma U2 (ranks 1, 2; PROVED)
U_1 = 1: one allowed firing makes p_sigma = -p < 0 (dominant). Rank 2, A_12 = -a, any f' in the open chamber:
the SLP alternates (after firing i, p_i < 0). a = 0: <= 2 firings; a = 1: <= 3 (legal plays are reduced, ug (S1));
a = 2: after the first firing the SLP's next choice is the partner, and with no third node the run predicate is only
"value > 0 and case 1", so the whole play is one M2 run: <= 1 macro-step (<= 2 counting a first single firing).
a >= 3: the fired values V_t (integers, 1 <= V_t < B := h(y)/min h) satisfy V_{t+1} = a V_t - V_{t-1}
(t >= 2); if V_{t+1} >= V_t then V_{t+2} >= (a-1)V_{t+1} >= 2V_{t+1}, and if V_{t+1} <= V_t then
V_{t-1} >= 2V_t; so from a minimum V_k the sequence at least doubles in both directions: V_{k+-j} >= 2^{j-1},
j <= ceil(log2 B), length <= 2 ceil(log2 B) + 1. So U_2(X) <= 2X + 3 (and 0 if B < 1).

### Corollary G4 (n = 4; PROVED modulo the unaudited UG3)
With U_3(X) = 146X + 173 (UG3), U_2(X) = 2X + 3, U_1 = 1: ACCEL-R with SLP top reductions reaches Pi after at most
   4X + (4X + 1)(148X + 177) = 592 X^2 + 860 X + 177 macro-steps.
(n = 3, Lemma U2 only: 3X + (3X+1)(2X+4) = 6X^2 + 17X + 4; compare Theorem R3's 6X^2 + 20X + 5 for ACCEL.)

### Theorem P4 (rank 4: polynomial descent and decision; PROVED modulo UG3 (unaudited) and the writeup's
### dependencies Theorem M, Lemma D, (H5), as Theorem selectdecide)
Let B be connected of rank n = 4, O+ the class selected by SELECT, and suppose B is mutation equivalent to a wild
acyclic quiver (so O+ has a frame L, Prop anyclass). Let s be a grid value with u(s) delta-good. Then ACCEL-R,
started from the sign-normalised basis (e_a) towards phi = s lam_+ + s^-1 lam_- (transported by L), with
  - thick step: a positive pair of I of maximal gain, if that gain is >= 2 (any thick one suffices for the proof),
  - top: any element of I of maximal height,
  - top reduction: the SLP with f' in the open chamber, f' TIMELIKE when Gram(S) is connected Lorentzian
    (e.g. f' = sum c_i sigma_i with c > 0 rational, A c < 0: a rationalised Perron vector of 2I - A, checked
    exactly); macro-firings M1 (single), M2 (maximal A~1 run, closed form, ug Lemma 9), M3 (A~2 jump, ug Lemma 10),
ends at Pi_phi after at most N_4(X) := 592 X^2 + 860 X + 177 macro-steps, X = log2(H_0/h_min) <= X_* := log2 R_*
(log R_* <= 5 n^4 L, L = log(n(1+beta)); Lemma caps(a) and Lemma heights, the latter through Theorem M).
Every state vector has e-coordinates <= E_* = n! R_*^n, and every macro-step costs poly(L) bit operations.
Consequently Algorithm SELECT with ACCEL-R in place of Descent, each run capped at N_4(X_*) macro-steps and at the
entry cap E_* (and each top reduction at U_r(X_*) macro-firings), decides mutation-acyclicity of rank-4 quivers in
time polynomial in log beta; YES answers are certified (Theorem A); NO answers rest on exactly the results listed
in Theorem selectdecide (Cor Lambda, (H5), [FST], Cor perronNO (Lemma D), Cor R2, Lemma R1, Lemma certexists,
and the caps, i.e. Lemma caps/heights + Theorem G' + UG3).
Proof.
(1) Setting S at a generic s (Prop anyclass, Lemma transport): phi generic with finite inversion set, the
    sign-normalised initial basis is a state. Lemma B: ACCEL-R ends at Pi_phi; Corollary G4 gives the count; X <= X_*
    at delta-good u (H_0 <= H^*, h_min >= h_*).
(2) Soundness: every macro-step is a composition of moves gamma_i -> +-s_{gamma_j}(gamma_i), in fact of Lemma F /
    Lemma R moves ((F1); firings are Lemma F moves; M2/M3 are compositions of firings), so Theorem A, Lemma R1 and
    Corollary R2 apply verbatim, and the depth cap of Theorem depth (#moves <= sum dp(w_a) - n) still holds. Cor R2
    stays valid for ACCEL-R: at a generic s ACCEL-R never stops before the end (Lemma B), and no height is 0.
(3) Bit sizes (accel REPORT item 6 applies: all state vectors lie in P with height <= H_0): every such root is
    sum k_i pi_i with 0 <= k_i <= R_*, so e-coordinates <= E_*, |(x, y)| <= n^2 R_*^2 A_Q for two of them
    (A_Q = max |Cartan entry| of the slice quiver <= 2 sqrt(Lambda)); heights are Z[rho]-combinations with poly-bit
    coefficients, all signs decided in poly time (Lemma liouville). Inside a top reduction: the positions
    p_sigma = (y, sigma) are pairings of two such roots, so |p| <= P_* := n^2 R_*^2 A_Q throughout; the q-positions
    start at -g (poly bits) and each macro-firing multiplies |q|_inf by at most 1 + A_* (M1), 1 + 7 A_* m^2 (M2,
    m = run length <= 2^X since fired values are >= 1 and sum to < 2^X) or poly(m, A_*) (M3, translation part
    |nu| <= m), A_* = max|Gram(S)| <= P_*; so log|q| <= log|g| + U_r(X)(2X + log(8 A_*)) = poly(L), with fixed
    denominators. M2 uses O(X) evaluations (doubling + bisection on m), M3 O(poly(L)) bisection steps on a rational
    parameter (crossing parameters are rationals of poly bit size, so distinct ones are 2^-poly apart).
(4) The certificate at the least m >= 0 with s^2 rho^(2m) in G(O+): G(O+) has <= n breakpoints
    theta_k = -lam_-(e_k)/lam_+(e_k) (Lemma gset), of poly(L) bits; the least such m (exponential + binary search,
    comparisons in Q(rho)) satisfies m log rho <= max_k log(theta_k/s^2) + O(1) = poly(L); the entries of c^m are
    <= (|pr_rho| + rho Y_*) rho^m (Cauchy formula, proof of Lemma caps(c)), so C = (c^m)^T G^-1 has poly(L) bits and
    is computed with O(log m) = O(n^2 L) matrix products (log(1/log rho) <= n log(Lambda + 1), Lemma lower(a)).
    [NB: the solver's certify_tail loop m = 0..400 and the uniform window m_* (~1/sep) are NOT polynomial in log beta;
    the least-m rule of Algorithm select is.]
(5) SELECT before the descents is polynomial (Prop selectpoly); 2n+1 = 9 runs. QED

### Audit notes on UG3 (ug NOTES) and Theorems R3 / G (accel)
- (a) UG3's H^2 arguments need f' TIMELIKE (Prop 7: segment from f0 inside the future cone; Prop 8: geodesic ray
  from f0^; Lemma 11(e): the timelike part of the segment is one geodesic arc starting at f0^). ug/code/slp*.py use
  g = h, for which f' = -A^{-1}h can be spacelike when some a_ij >= 3; the PROVED bound then does not literally
  apply (very likely only an extra O(log B): the initial spacelike part of the segment lies in the cap of C at one
  ultra-ideal vertex e of C, so it crosses only walls of the dihedral parabolic fixing e, <= 2 ceil(log2 B) + 1 of
  them, by Lemma 11(b)(c); CONJECTURED/sketch). Theorem P4 uses timelike f' (implemented: gmode 'perron').
- (b) ug Lemma 9 (closed-form A~1 runs): the "initial segment" property of the run predicate holds in ANY rank,
  by convexity: K = v * union_{j>=0} u_j C (u_j = alternating words of the cusp pair, starting with x) equals
  {lam in Tits cone : N(v^-1 lam) contained in the ray roots}, which is convex because for mu on a segment [lam, lam']
  N(mu) is contained in N(lam) u N(lam'); the run continues exactly while the segment stays in K (modulo
  tie-breaking at codimension-2 faces), and the value and case-1 conditions are initial segments (values form the
  arithmetic progression p_x + m D; heights decrease). So binary search on the run length is valid.
- (c) Macro-step decomposition: my implementation starts an M2 run at the first firing whose SLP successor is an
  A~1 partner; a firing can belong to two maximal alternations (on {i,j} and {j,k}), so a maximal alternation of
  ug's count can be split into at most 2 of my macro-steps (counting bound at most doubles; 7 -> 8 charged walls per
  cusp point in Prop 7(iii)). Irrelevant for polynomiality; the measured counts are far below either bound.
- (d) Theorem R3 (ACCEL, n = 3): re-checked steps (i)-(v); (iv) (t can drop below m only on a move by sigma, after
  which every move of m by t* is thick, since h(t*) > h(t)/2 > h(m)/2) is exactly the n = 3 shadow of Lemma D'.
  No gap found. (In (iii), when both (t, sigma) > 0 and (t, m) > 0 the partner choice is unspecified, harmless.)
- (e) Theorem G as stated in the accel REPORT: fact (d) false (u7b/x1); the final bound nevertheless holds (Theorem
  G'). The accel REPORT's rank-3-via-ACCEL-R bound 12X^2 + 35X + 10 also holds (with U_2 <= 2X + 3 one gets
  6X^2 + 17X + 4 from (iii)).
