## REPORT

### Question
At the selected class O+ (frame L into the root system of a connected wild acyclic Q, prop:anyclass), compute
Pi_phi (the obtuse end of Descent) from the basis (e_a) with poly(n, log beta) arithmetic operations on numbers of
poly(n, log beta) bits, keeping a chain of admissible moves (Theorem A unaffected).

### Results (labels)

**0. Notation.** Setting S: phi generic with Inv(phi) finite, P = P_phi, Pi = Pi_phi, h = phi, h_min = min height
of a simple root (every root of P has height >= h_min, Lemma tits). A *state* is a Z-basis of the root lattice made
of roots of P, reached from the initial basis by moves; an obtuse state equals Pi (Kac + Dyer, as in Lemma R1).
X := log2(H_0/h_min), H_0 = max initial height. At a delta-good grid value of a frame, X <= log2 R_* = O(n^4 L),
L = log(n(1+beta)) (Lemma caps; uses Theorem M through Lemma heights).

**1. Rank-2 structure (PROVED; Lemmas 1-3 in 'Proof details' at the end).** If x, y lie in a state, alpha = (x,y) > 0 and h(x) < h(y),
then {x, y} = {a_k, a_{k+1}} on one ray of the canonical dihedral system (beta1, beta2) of <s_x, s_y>, with
-(beta1, beta2) = alpha (alpha >= 2), or {beta_i, beta1+beta2} (alpha = 1). Hence the move y <- +-(y - alpha x) is
 - thick (ratio <= 1/4) if alpha >= 3 and k >= 1;
 - one division step to (beta1, beta2) (gain >= 7 + 4 sqrt 3) if alpha = 2 and k >= 1 (detected by h(y) < 2h(x));
 - otherwise (k = 0 or alpha = 1) case 1 with ratio (h(y) - alpha h(x))/h(y): thin iff alpha h(x) < h(y)/2.
Case-2 moves are always thick or affine divisions. A configuration with no thick macro-move ("thin") has only
cross-scale positive pairs: alpha h(x) < h(y)/2, the moved vector stays above its reflector.

**2. Algorithm ACCEL (thick/thin accelerated descent).** Psi = sum_i log2(h(gamma_i)/h_min) >= 0. Macro-move of a
positive pair: affine division (alpha = 2, k >= 1) or the single move; thick if it at least halves the product of
the moved heights. Repeat: if a thick macro-move exists do the best one; else a thin step (bottom-up: the
least-height vector that is the bigger end of a positive pair), with jumps for periodic stretches of one vector
by fixed reflectors (dihedral affine pair: exact closed form; general: orbit quadratic, v N^3 = 0). Every macro-step
is a composition of admissible moves (each a Lemma F or Lemma R move, never case 2 with alpha = 1), so
(PROVED) Theorem A, Lemma R1, Corollary R2, the end Pi_phi and the depth cap of Theorem 6.20 hold unchanged:
#macro-steps <= #moves <= sum dp(w_a) - n. Code: code/xalgn.py (exact), code/algn.py (float),
code/accel_solver.py (drop-in for descent_gen).

**3. Theorem R3 (PROVED): rank 3 is polynomial.** For n = 3, ACCEL ends at Pi after at most 6X^2 + 20X + 5
macro-steps. At a frame and a delta-good grid value this is O(L^2) = O(log^2 beta) macro-steps; each costs O(X)
operations in Q(rho) on O(L)-bit numbers (n = 3), so Pi_phi is computed in polynomial time.
Proof. #thick <= Psi_0 <= 3X. Maximal thin runs are separated by thick steps, so there are <= 3X + 1 of them. In a
thin run (sorted sigma < m < t): (i) sigma never moves and stays minimal; (ii) m moves at most once (by sigma, after
which (m, sigma) < 0 for the rest of the run); (iii) t is reflected alternately in sigma and m (fixed,
(sigma, m) = -c'' <= 0); (iv) if t drops below m (only on a move by sigma) no thin move remains and the run ends;
(v) the alternating reduction of t has <= 3 moves (c'' <= 1), <= 1 + 2X moves (c'' >= 3: the integer pairings
A_j >= 1 satisfy A_{j+1} = c''A_j - A_{j-1}, so max(A_0, A_{l-1}) >= 2^{(l-3)/2}, while A_j < H_0/(2h_min) by
thinness), or one JUMP (+ <= 3 moves) for c'' = 2 (pairings form an arithmetic progression, heights a quadratic;
afterwards t is dominant -> obtuse, or the next move is thick). So a run has <= 5 + 2X macro-steps. QED.
Only setting S is used (Lemma tits, Dyer's theorem, Lemmas F, R as in the write-up), plus Theorem M through h_*
for the bound in terms of beta.

**4. Theorem G (PROVED reduction, any n): ACCEL-R.** ACCEL-R(I): while I has a positive pair: thick macro-move if
any; else EPISODE: y = top of I, ACCEL-R(I - {y}) (now I - {y} is obtuse = canonical simple system of its reflection
group W_S), then reduce y modulo W_S (numbers game, case-1 firings only, with affine completions). Facts: a case-2
firing of the top is thick; every episode makes progress; two episodes of one call are separated by a thick step.
With E_l = #episodes at depth l: E_l <= T + 1, so
    #macro-steps <= nX + (n - 1)(nX + 1) max_{r<n} U_r(X),
where U_r(X) bounds the macro-firings of one top reduction modulo a rank-r reflection subgroup ("UG_r").
U_1 = 1 and U_2 <= 5 + 2X (dihedral, as in (v)); so ACCEL-R also gives rank 3 (<= 12X^2 + 35X + 10).
Code: code/accelr.py (float).

**5. Conjecture UG (CONJECTURED, the only gap for general n).** The case-1 reduction of a root y in P modulo the
reflection group of an obtuse set S of r roots of P can be done with U_r(X) = poly(r)·(X + 1) macro-firings, where
a macro-firing is a single firing or an affine completion (for a connected affine sub-diagram J of S: replace y by
the J-dominant element of W_J y, or by the last positive element of a J-reduction path if that element has height
<= 0). If UG holds, Theorem G gives poly(n, log beta) macro-steps at O+ and, with item 7, a polynomial-time
decision procedure.
Status: PROVED for r <= 2. COMPUTED evidence: (a) at frames, every thin run / episode was short (ALGn thin runs
<= 27 at n = 10, ACCEL-R episodes <= 6 macro-firings on the worst E1/E2 instances); (b) directly on 6000 numbers
games of random symmetric GCMs of rank 2..7 with adversarial slow build-ups (E7b), affine completions give
macro-firings <= 6.33 (log2 max|p| + 1), with ends identical to the uncompressed play.
Needed for a proof: uniform exponential growth of the numbers game outside affine sub-games (true for dihedral
groups by the Chebyshev recursion; for hyperbolic groups it is a thick-thin statement), and a closed-form
"maximal case-1 segment" for affine completions of rank >= 3 (exact for A~1 here).

**6. Bit sizes (PROVED, any n, any algorithm whose states stay in P with heights <= H_0: Descent, acc.py, ACCEL).**
At a frame and a delta-good grid value (>= n+1 of the 2n+1 grid values), with lambda_+- normalised as adjugate
rows (sec. 6.5):
 - every vector of every state has e-coordinates <= E_* = n! R_*^n (log2 E_* = O(n^5 L)): its Pi-coordinates are
   <= H_0/h_min <= R_*, and the matrix of Pi is C^{-T} with C the Pi-coordinates of the e_a (|C| <= R_*);
 - the final G has entries <= (n-1)! R_*^{n-1}, G^{-1} entries <= R_*;
 - division quotients k and jump lengths are <= H_0/h_min <= R_* (O(n^4 L) bits);
 - heights are elements of Z[rho] with O(n^5 L + bits(s)) -bit coefficients; every sign decision is a sign of
   such an element (Liouville separation, Lemma liouville);
 - certificate: at O+ the least m >= 0 with s^2 rho^{2m} in G(O+) satisfies s^2 rho^{2m} <= rho^2 max(theta_max,
   s^2), so the rows of C = (c^m)^T G^{-1} (roots of height <= rho^m s X_1 + X_1/s) have entries
   <= poly-bit; c^m by repeated squaring (O(log m) products, entries ~ rho^m · m^n). So the certificate has
   poly(n, L) bits. (The solver's certify_tail tries m = 0..400; for a proven polynomial bound m should be computed
   from the breakpoints of G(O+) directly, Lemma gset.)
So no exponential-size certificate is forced; bit sizes are not the obstruction.

**7. Consequence for NO inputs (PROVED for n = 3; conditional on UG for n >= 4).** Decision procedure: SELECT
(polynomial, Prop 8.13); at O+ run ACCEL at the 2n+1 grid values with cap N(n, L) macro-steps and entry cap E_*;
if some run ends obtuse: not triangular/connected -> NO (Lemma R1, uses Theorem M); else certify at the least m
-> YES with certificate (Theorem A), and NO if that fails (Lemma certexists/gset at O+); if no run ends
obtuse within the caps -> NO. Correct because at a mutation-acyclic input of wild type at least n+1 grid values are
delta-good, and there ACCEL ends at Pi_phi within N (Theorem R3 / Theorem G). Uses: Theorem M (Lemma R1, Lemma
heights), (H5), Lemma D (Theorem select), Theorem P / Corollary Lambda, [FST] for finite type. For n = 3 this gives a
polynomial decision via the descent (BBH already gives one); for n >= 4 it is polynomial iff UG holds.

**8. FALSE / negative findings.**
 - acc.py's conjectured bound fails for general states (FALSE): from the state (pi1, pi2, t^k pi3) of K2+1
   (t = s1 s2; heights ~ k^2 h_min) greedy and acc.py both take 2k steps, because the moved vector is reflected by
   a fixed affine pair with pairings alpha = 2k-1, 2k-3, ... (no repeated move, no jump). ACCEL: 1 jump. Not observed
   from frames (c-vector sets keep the outside vector bounded under Kronecker translation, t4.py), so for acc.py at
   frames the question stays open.
 - Periodic-stretch detection does not compress affine sub-games of rank >= 3 (FALSE as a general strategy):
   numbers games on A~2 (Sturmian alcove walks) and on A~1 x A~1 flats need 197 resp. 1000 macro-firings for
   log2 max|p| = 13 resp. 20 (E7); closed-form affine completions reduce these to O(1) (E7b).

### Experiments (float = exploration; exact = Q(rho) arithmetic)
| Script -> data | Result |
|---|---|
| e1_adv.py -> out/e1.jsonl (float) | 2404 instances, n=3..9, log10 beta <= 60, seed order + O+: acc always = greedy end; acc max iterations 15..100 (n=3..9) |
| e2_deep.py -> out/e2.jsonl (float) | 2868 deep-cusp instances (k up to 6000), n=3..10: acc max 17..137 |
| e3_ratio.py (float) | single-step height ratios mostly <= 0.6; ratios ~0.99 only before jumps -> thick/thin picture |
| e4_algn.py -> out/e4_e1.jsonl, e4_e2.jsonl (float) | 150k descents: ALGn = acc ends; ALGn max 89 (n=9), 124 (n=10); thick <= Psi0/log 2 always; thin runs <= 27 |
| e5_rank3.py -> out/e5.jsonl (exact) | rank 3, 2215 instances (log2 beta <= 2550), 13290 descents at O+: all obtuse, triangular, certified; <= 22 macro-steps; 0 violations of the R3 bound |
| e6_slow.py -> out/e6.jsonl (float) | Lehmer-type trees (n=10..12): greedy ~ acc ~ ALGn, ALGn <= 106, thin runs <= 32 |
| e7_ug.py, e7b_ug.py -> out/e7*.jsonl (exact integers) | 6000 numbers games rank 2..7: periodic jumps only: ratio up to 47; with affine completions: <= 6.33 |
| e8_exact.py -> out/e8_e1.jsonl, e8_e2.jsonl (exact) | 1989 instances, 25420 descents at O+, n=3..10: all obtuse, triangular, certified; max 124 macro-steps (n=10) vs <= 12277 equivalent moves |
| v1_validate.py -> out/v1_*.jsonl (exact solver) | decide() with ACCEL descents: 619 cached quivers, 0 disagreements, 0 fallbacks (also with the spectral path forced: 269 YES by certificates at O+) |
| v2_deep.py -> out/v2_deep.jsonl (exact solver) | 311 deep-cusp YES inputs (n=3..10, L <= 6177), spectral path forced: both YES; time mean 9.8 s -> 1.2 s, max 94 s -> 13 s |
| t1..t9 (scratch) | (2,k,k+2): ACCEL 1-2 macro-steps for k <= 4e5 (exact), = greedy end for k <= 400; outside-vector state (pi1, pi2, t^k pi3), k = 5..320: exact greedy exactly 2k steps, ACCEL 4 macro-steps, same end |

### What is needed next
1. Prove UG for rank-3 reflection subgroups (hyperbolic triangle groups with A~1 cusps, A~2): gives rank 4.
   Then the general uniform-growth statement (thick-thin for the numbers game), with polynomial constants.
2. Closed-form "maximal case-1 segment" for affine completions of rank >= 3 (lattice rounding in root lattices of
   types A, D, E; done for A~1).
3. Exact ACCEL-R with general affine completions (float prototype accelr.py exists).
4. Compute the certifying exponent m at O+ directly from the breakpoints of G(O+) (polynomial), instead of the
   m = 0..400 loop.
5. Induction on rank (promising, not done): the reduction of y modulo W_S is the chamber-location problem in the
   rank-r system W_S for the integer functional -(y, .) (lexicographically refined by phi), starting from the
   simple system S, i.e. a descent problem of rank r with X' <= X (pairings are integers >= 1 in absolute value).
   If the last positive point of a case-1 reduction could also be found by a rank-r descent (or by bisection along a
   compressed reduced word produced by it), UG_r would follow from the rank-r theorem, giving by induction
   (n^2 X)^{O(n)} macro-steps: polynomial in log beta for every fixed n. The obstruction is exactly that case-1
   segment: when the W_S-dominant element y_dom has negative height, the full reduction overshoots and |h| grows.
   (If some right descent sigma of the reducing element has h(s_sigma y_dom) > 0, z = s_sigma y_dom is such a point:
   reachable by case-1 firings and followed by a thick case-2 move.)

### Integration proposal (mutation_acyclic.py; not applied, per the rules)
1. Copy accel_gen (code/accel_solver.py) with its helpers from code/xalgn.py (XState, floor_ratio, first_fail,
   dihedral_jump, single_vector_jump) into the solver; in _select replace descent_gen(od, s, N_cap, E_cap, chunk)
   by accel_gen(od, s, N_cap, E_cap, chunk) (same protocol and outcomes obtuse/stuck/zero/cap). The existing caps
   remain valid (macro-steps <= moves <= sum dp - n; entries <= E_*), as do Corollary R2 ('stuck' cannot occur at a
   frame with generic s: every positive pair has a height-lowering macro-move by Lemma nostuck and Lemma 1) and R1'.
   Validated: v1 (619 quivers, 0 disagreements), v2 (311 deep YES, 8x faster on average).
2. Optionally the same in the fallback class search (_order_task).
3. Write-up: new subsection after 6.6 with Lemmas 1-3, Theorem R3, Theorem G, Conjecture UG; update Prop 8.13 and
   the status table ("the descent at O+ is polynomial for n = 3; for n >= 4 polynomial modulo UG"), and remark
   that bit sizes are polynomial (item 6).
4. Rust/JS: port accel_gen (needs products and floors of Q(rho) elements, already available in the ports' Rho).

### Proof details (Lemmas 1-3)
Setting S; x, y in a state (a Z-basis of the root lattice inside P), alpha = (x, y) > 0, W' = <s_x, s_y>,
chi = {beta1, beta2} its canonical simple system w.r.t. P (Theorem dyer), h1 = h(beta1), h2 = h(beta2) > 0.

Lemma 1. (a) Zx + Zy = Z beta1 + Z beta2 and -(beta1, beta2) = alpha. (b) If alpha >= 2, put u_0 = 0, u_1 = 1,
u_{m+1} = alpha u_m - u_{m-1}, a_m = u_{m+1} beta1 + u_m beta2; after renaming beta1 <-> beta2, {x, y} =
{a_k, a_{k+1}} for some k >= 0, and the bigger of x, y is a_{k+1}. (c) If alpha = 1, {x, y} = {beta_i, beta1+beta2}.
(d) For the bigger y and smaller x: y - alpha x = -a_{k-1} if alpha >= 2 and k >= 1, and = beta2 otherwise.
Proof. (a) x, y in Delta(W') = +-W' chi, which lies in Z beta1 + Z beta2; beta1, beta2 in W'{+-x, +-y}, which lies in
Zx + Zy. The two Gram determinants 4 - alpha^2 and 4 - (beta1,beta2)^2 agree (unimodular change of basis), and
(beta1, beta2) <= 0 < alpha. (b) Delta(W') cap P = {a_m, b_m} (b_m = u_m beta1 + u_{m+1} beta2) and
(a_k, b_l) = u_{k+l} - u_{k+l+2} < 0 (proof of Lemma rays), so x, y lie on one ray, x = a_k, y = a_l with l > k
(h strictly increases along a ray). The determinant of (x, y) in the basis (beta1, beta2) is u_{l-k} (Cassini-type
identity u_{k+1}u_l - u_k u_{l+1} = u_{l-k}); it is +-1 by (a), and u_m = 1 only for m = 1 (u_m >= m), so l = k+1.
(c) Delta(W') cap P = {beta1, beta2, beta1+beta2}, (beta1, beta2) = -1. (d) a_{k+1} + a_{k-1} = alpha a_k, and
a_1 - alpha a_0 = beta2.
Lemma 2. (a) alpha >= 3, k >= 1: h(a_{k-1}) <= h(a_{k+1})/4 (u_{m+1} >= 2u_m for m >= 1). (b) alpha = 2, k >= 1:
h(a_k) h(a_{k+1}) >= ((k+1)h1 + k h2)((k+2)h1 + (k+1)h2) >= (2h1 + h2)(3h1 + 2h2) >= (7 + 4 sqrt 3) h1 h2.
(c) k = 0 or alpha = 1: h(y - alpha x) = h(y) - alpha h(x) > 0.
Lemma 3. If no positive pair has a thick macro-move, then every positive pair has alpha h(x) < h(y)/2, the move is
y* = y - alpha x (case 1), h(y*) > h(y)/2 > h(x), and (y*, x) = -alpha. (From Lemma 2: k >= 1 is thick.)
Division (alpha = 2, k >= 1, detected by h(y) < 2h(x)): delta = y - x = beta1 + beta2, k = floor(h(x)/h(delta)),
beta1 = x - k delta, beta2 = delta - beta1; it is the composition of the ray moves a_{j+1} -> a_{j-1} (Lemma R
moves) and a_1 -> beta2 (a Lemma F move).
