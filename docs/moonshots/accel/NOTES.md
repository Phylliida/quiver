# Moonshot "accel" — running notes

Goal: poly(n, log beta) accelerated descent at O+ (see task statement). Labels: PROVED / COMPUTED / CONJECTURED / FALSE.

## Journal

- 2026-11-12 start. Read descent REPORT, AUDIT, writeup §§2–8. Setting up code/ out/.
- alib.py: float greedy/acc (acc_f = acc.py with option to try all periods), select_od (O+ via SELECT), generators
  nested_kronecker / nested_affine (repeated alternating mutation at |b|=2 pairs, Coxeter words of A~ cycles).
  Sanity: affine families K2+1, A2t+1, A3t+1 up to k=160: acc 7-13 iterations, same ends as greedy.
- E1 (next): adversarial sweep, seed order and O+, n=3..9, log10 beta <= 60. Script code/e1_adv.py -> out/e1.jsonl.
- E1 done (out/e1.jsonl, 2404 instances, n=3..9, log10 beta <= 60, seed order + O+): acc always obtuse = greedy end.
  max acc iterations by n: 15/29/31/47/62/77/100 (n=3..9); mean grows ~linearly in log beta (n=9: 35 -> 60).
  BUT the generators produced no long greedy runs (max greedy < 2000): not adversarial enough.
- E2 (next): deep cusps: prefix + affine translation with k in [100, 5000] + suffix (+ second translation).
- Artificial state Gamma = (pi1, pi2, t^k pi3) (K2+1, t = s1 s2): acc.py makes NO jump, 2k single steps with
  alpha decreasing by 2 per step (outside vector reduced by a fixed affine pair: period has varying alpha, heights
  quadratic in k). So acc.py's period detection cannot handle this state; at frames it was never observed
  (c-vector sets keep the outside vector bounded under Kronecker translation, t4.py).
- E2 done (out/e2.jsonl, 2868 instances, deep cusps k up to 6000, n=3..10, log10 beta <= 50): all obtuse.
  max acc iterations by n=3..10: 17,25,33,45,64,75,92,137; means 8.9..46.7 (~n^2/2). Jumps <= few.

## Theory notes (2026-11-12, after E1-E3)

E3 (code/e3_ratio.py): per-step ratios h_i'/h_i of acc single steps on the worst E2 instances: almost all <= 0.6;
ratios ~0.99 only in the 4 steps before each jump (affine runs) and a few late steps. => thick/thin picture.

Rank-2 facts (pair (gamma_i, gamma_j) in P, positive pairing alpha, h_i >= h_j): the pair is a lattice basis of the
dihedral root lattice, hence consecutive (a_k, a_{k+1}) on one ray of the canonical system (beta1, beta2), c' = alpha
(det = u_{k-l} = +-1 forces consecutive). The admissible move replaces a_{k+1} by a_{k-1} (k >= 1) or by beta2 (k = 0).
 - alpha >= 3, k >= 1: ratio <= 1/4 (thick).  - alpha = 2, k >= 1: full pair reduction (division) gains >= 13.9.
 - k = 0 (any alpha): ratio = h(beta2)/h(gamma_i), thin iff alpha h_j < c h_i ("cross-scale").
 - case-2 moves (eps = -1) occur only for k >= 1, so they are thick unless alpha = 2.
=> c-thin configuration (no thick macro-move): every positive pair is cross-scale case-1. Then the minimal vector
never moves, the hierarchy is bottom-up, and a c-thin phase ends the descent unless a thick move appears.
Rank 3: phase = <= 1 move of the middle vector + dihedral reduction of the top vector modulo <s_low1, s_low2>:
<= 3 + log_mu(H/h_min) steps (Chebyshev growth of integer pairings, c'' >= 3), <= 5 (finite), 1 jump + O(1) (affine).
Potential Psi = sum log(h_i/h_min) >= 0, Psi_0 <= n log(H_0/h_min); thick macro-steps <= Psi_0/log(1/(1-c)).
=> rank 3: O(L^2) macro-steps. PLAN: implement ALGn (code/algn.py), test, then write the rank-3 proof.
General n needs "uniform growth" (UG) of the one-vector reduction modulo the reflection group of lower vectors.
- E4 on E2 deep cusps (out/e4_e2.jsonl, 94460 descents, n=3..10): all ends = acc ends; ALGn max iterations by n:
  11/16/25/33/50/64/87/124 (acc 17/25/33/45/64/75/102/137); thick <= Psi0/log2 (max ratio 0.50);
  max thin-run length 27 (n=10); deep cusps absorbed by affine pair reductions (division).

## Draft: Theorem R3 (rank 3) — statement and proof (written 2026-11-12, to be polished into the REPORT)

Setting S. phi generic with Inv(phi) finite, P = P_phi, Pi = Pi_phi, h = phi. h_min = min_{pi in Pi} h(pi).
(F1) every beta in P is an N-combination of Pi, so h(beta) >= h_min (Lemma tits). A state is a Z-basis Gamma of
the root lattice with all gamma_i in P, obtained from the initial basis by moves; an obtuse state equals Pi
(proof of Lemma R1: Kac + Dyer). In the transported frame setting (prop:anyclass) the initial basis is the frame.

Lemma 1 (pairs). x, y in a state, alpha = (x,y) > 0. W' = <s_x, s_y>, chi = {beta1, beta2} its canonical simple
system w.r.t. P. (a) Zx+Zy = Z beta1 + Z beta2 and -(beta1,beta2) = alpha [Gram determinants agree].
(b) alpha >= 2: with u_0=0, u_1=1, u_{m+1} = alpha u_m - u_{m-1}, a_m = u_{m+1} beta1 + u_m beta2, after renaming,
{x,y} = {a_k, a_{k+1}} [same ray by (a_k,b_l) < 0; |det| = u_{l-k} = 1]. h strictly increases along the ray, so
the bigger of the two is a_{k+1}. (c) alpha = 1: {x,y} = {beta_i, beta1+beta2}. (d) for the bigger y and smaller x:
y - alpha x = -a_{k-1} (alpha >= 2, k >= 1) or beta2 (k = 0 or alpha = 1). In particular h(x) != h(y).
Lemma 2 (ratios), h1 = h(beta1), h2 = h(beta2): (a) alpha >= 3, k >= 1: h(a_{k-1}) <= h(y)/4 (u_{m+1} >= 2u_m).
(b) alpha = 2, k >= 1: h(x)h(y) >= (7 + 4 sqrt 3) h1 h2 > 13 h1 h2. (c) k = 0 or alpha = 1: h(y - alpha x) =
h(y) - alpha h(x).
Macro-move of a positive pair (x smaller, y bigger): if alpha = 2 and h(y) < 2h(x) (<=> k >= 1): replace (x,y)
by (beta1, beta2), beta1 = x - k delta, delta = y - x, k = floor(h(x)/h(delta)), beta2 = delta - beta1 (division);
else replace y by y* = +-(y - alpha x). Gain = product of old heights / product of new heights. Thick: gain >= 2.
Lemma 3 (thin configurations). If no macro-move is thick, every positive pair has alpha h(x) < h(y)/2, the move is
y* = y - alpha x (case 1), h(y*) > h(y)/2 > h(x), (y*, x) = -alpha.
ACCEL3: while some positive pair: THICK if a thick macro-move exists (do one); else THIN: y = least-height bigger
element of a positive pair, x a partner; if the two other vectors sigma, m have (sigma,m) = -2 and both are below y:
JUMP (reduce y alternately by sigma, m in closed form: the pairings A_j = A_0 + j(y, sigma+m) form an arithmetic
progression, heights are quadratic in j; go to the last index before a pairing <= 0 or a height <= 0); else move.
Theorem R3. n = 3. ACCEL3 ends at Pi after at most 6X^2 + 17X + 4 macro-steps, X = log2(H_0/h_min),
H_0 = max initial height.
Proof. Psi = sum log2(h_i/h_min) >= 0, non-increasing, drops >= 1 per THICK; Psi_0 <= 3X => #THICK <= 3X.
Thin runs (maximal runs of THIN steps) number <= #THICK + 1. In a thin run: (i) the minimal vector sigma never moves
and all heights stay >= h(sigma) (moved vectors stay above their partner); (ii) the middle vector m moves at most
once (by sigma; then (m,sigma) < 0 forever in the run); (iii) the top vector t is reflected alternately in sigma and
m (fixed, (sigma,m) = -c'' <= 0); (iv) if t drops below m (only possible on a move by sigma) the run ends (no thin
move remains: t* > h(m)/2 cannot be a thin partner of m, (t*,sigma) < 0, m cannot move); (v) the alternating
reduction has <= 2 moves (c''=0), <= 3 (c''=1), <= 3 + 2 log2(H_0/(2h_min)) (c''>=3: integer pairings A_j >= 1
with A_{j+1} = c''A_j - A_{j-1} satisfy max(A_0, A_{l-1}) >= 2^{(l-3)/2}, and A_j < H_0/(2h_min) by thinness),
and one JUMP (c''=2: afterwards t is dominant for <s_sigma, s_m> -> obtuse, or the next move is case 2 -> thick).
So a run has <= 4 + 2X steps; total <= 3X + (3X+1)(4+2X).  QED
- xalgn.py: exact ACCEL (Q(rho) arithmetic; dihedral JUMP = maximal initial segment of thin alternating moves via
  exact first_fail on quadratics). (2,k,k+2) at the seed order, k up to 4e5: 1-2 macro-steps, same end as the
  exact greedy descent for k <= 400.
- E5 (exact, rank 3, O+, all 6 grid values; out/e5.jsonl): 2215 instances (random paths, nested/deep Kronecker,
  log2 beta up to 2550), 13290 descents: all obtuse, triangular, certified by certify_tail (= YES confirmed);
  max 22 macro-steps (thick <= 22, thin <= 3, jumps <= 1); 0 violations of the Theorem R3 bound 6X^2+17X+4.

## Draft: Theorem G (ACCEL-R, any rank, conditional on UG) — proof

ACCEL-R(I) (I = index set of a sub-basis; initially all n rows):
  loop: (1) if I has no positive pair: return. (2) if some positive pair in I has a thick macro-move (gain >= 2):
  do the best one. (3) else EPISODE: y = top of I (max height); ACCEL-R(I - {y}); then reduce y modulo
  W_S, S = I - {y} (now obtuse, hence the canonical simple system of W_S by Dyer), by firings y <- s_sigma(y),
  sigma in S, (y, sigma) > 0, case 1 only (stop before a case-2 move), with affine completions (UG).
Facts. (a) every operation is a composition of moves among vectors of I; all vectors stay in P; heights only drop.
(b) a case-2 move of the top y by sigma in S has k >= 1 in the dihedral system {sigma, y} (Lemma 1(d)), hence is
thick (alpha >= 3: ratio <= 1/4; alpha = 2: pair reduction; alpha = 1 impossible for the bigger vector).
(c) every episode makes progress: if the sub-call does nothing then I - {y} was obtuse, the positive pairs involve
y, and the first firing is case 1 (else (b) gives a thick move, contradicting step (3)).
(d) in one call, two episodes are separated by a thick step or by the end of the call: after an episode, I - {y}
is obtuse and y is either W_S-dominant (I obtuse: return) or stopped before a case-2 move (thick by (b)).
Count. Psi = sum log2(h_i/h_min) >= 0, non-increasing, drops >= 1 per thick step at any level: T <= Psi_0 <= nX.
Let E_l = #episodes at recursion level l (|I| = n - l). Calls at level l+1 = E_l, and by (d) E_l <= T_l + E_{l-1}
(E_{-1} = 1), so E_l <= T + 1 and #episodes <= (n-1)(T+1). If every top reduction modulo a rank-r reflection
subgroup costs <= U_r(X) macro-firings (UG_r), then
   #macro-steps <= nX + (n-1)(nX + 1) max_{r<n} U_r(X).        (Theorem G)
UG_1: U_1 = 1. UG_2 (dihedral, PROVED): c'' in {0,1}: <= 3 firings; c'' >= 3: integer pairings A_j >= 1 with
A_{j+1} = c''A_j - A_{j-1}, max(A_0, A_{l-1}) >= 2^{(l-3)/2}, A_j < H_0/h_min (case 1) => l <= 3 + 2X;
c'' = 2: one closed-form jump (arithmetic progression of pairings, quadratic heights) + <= 3 firings. U_2 <= 7 + 2X.
=> rank 3: ACCEL-R uses <= 3X + 2(3X+1)(7+2X) = 12X^2 + 49X + 14 macro-steps. (Second proof of the rank-3 bound.)
- E8 (exact, xalgn.accel at O+): E2 sample 1066 instances / 14334 descents, E1 sample 923 / 11086 descents
  (n = 3..10, log2 beta <= 200): ALL obtuse + triangular + certified. Max macro-steps by n (E2): 10/15/20/41/47/
  63/80/124 for n=3..10, while the equivalent single-move counts reach 12277.
- accel_solver.py: accel_gen = drop-in for M.descent_gen (same protocol/outcomes; 'stuck' if no macro-move lowers
  a height). V1 (out/v1_*.jsonl): decide() with ACCEL descents on the 619 cached validation quivers: 0 disagreements
  with the 617 references (2 refs are TIMEOUT), 0 fallbacks; with comb/vortex/sub3 skipped (spectral path forced):
  269 YES by certificates at the selected order, 18 NO by R1', tmax 0.15 s.
- V2 (out/v2_deep.jsonl): deep-cusp YES inputs (E2 generator, n=3..10, L <= 6177, log2 beta <= 99), spectral path
  forced: plain and ACCEL both YES on all 293 finished; time mean 7.5 s -> 0.95 s, max 62 s -> 8.2 s.
