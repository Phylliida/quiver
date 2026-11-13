# Moonshot "ug" — running notes

Goal: prove Conjecture UG (accel moonshot; writeup §sec:ug) or get as close as possible.
Labels: PROVED / COMPUTED / CONJECTURED / FALSE. Code in code/, outputs in out/.

## Journal

- 2026-11-12 start. Read accel REPORT/NOTES, e7/e7b/accelr code, writeup §2.4, §5 (nostuck, descent), §6.6 (depth),
  §8 (R1, sec:ug: self-contained statement of UG for an ARBITRARY realization (V, form, alpha, h, y)).
- Observation 1: in the general (writeup) form any integer start p is realizable (V = R^r + R y). The E7/E7b tests
  only used games built backwards from a dominant end, hence FINITE games. Infinite games stopped by the height
  budget were never tested. First experiment (u1): look for infinite legal plays with bounded fired values
  outside affine sub-diagrams (would contradict UG with affine completions only).
- u1 (code/u1_cycles.py -> out/u1_cycles.jsonl; rank 3 all GCMs with entries 0..3, 300 random p in [-6,6]^3, 3
  deterministic strategies, 4000 steps): position cycles (= infinite plays with bounded values) ONLY for affine
  types (0,0,2)=A~1+A1 and (1,1,1)=A~2; 'long' (4000 steps, values < 1e6) only when some pair has entry 2 (A~1
  cusp, linear growth). No bounded infinite play outside affine sub-diagrams. (rank 4 part still running.)
- scratch runs.py/runs2.py: forward values in terminating games decrease ~geometrically, runs short except A~1.
- KEY REFORMULATION (for the proof): what Theorem G needs from a top reduction is only to reach a
  "T-position": p <= 0, or some i with p_i > 0 and p_i h_i >= h(y) (case-2 available => thick move). Fired values
  satisfy 1 <= v_t and SUM_t v_t < B := h(y)/h_min (each firing costs v_t h_{i_t} >= v_t h_min).
- u1 final: rank 4 cycles also only inside affine components (A~3 cycles, A~2+A1, A~1+anything).
- u2 (code/u2_doubling.py -> out/u2_doubling.jsonl): rank 3 growth games (from p<=0 backwards = forward games from
  nonneg positions), all Lorentzian (a,b,c) <= 5: max|p| doubles within <= 3 macro-steps (A~1 runs compressed);
  macros/(log2max+1) <= 1.43.
- u3 (code/u3_spacelike.py -> out/u3_spacelike.jsonl): spacelike z, |p0| up to 1e5, adversarial (min/max/rand):
  firings until max|p| x64: <= 15 for all types without A~1 pairs, independent of |p0| (no long travel along the
  geodesic z^perp). With A~1 pairs: up to ~2000 uncompressed (cusp runs, linear growth).

## Theory notes (2026-11-12, rank 3)
T1 (classification, PROVED): symmetric rank-3 GCM (a,b,c) = (-A12,-A13,-A23): det A = 8 - 2(a^2+b^2+c^2) - 2abc.
  det>0 iff finite (a^2+b^2+c^2+abc<4: (0,0,0),(1,0,0),(1,1,0) up to perm); det=0 iff affine ((1,1,1)=A~2,
  (2,0,0)=A~1+A1); else det<0 and (trace 6 > 0) signature (2,1): LORENTZIAN. No compact hyperbolic triangle
  (angles pi/2, pi/3 only), every Lorentzian one has a pair with entry >= 2.
T2 (rigidity, PROVED): Lorentzian rank 3 => W_S acts on H^2 (U = span S, sig (2,1)), every real root beta gives a
  geodesic wall. For two roots: |(b,b')| in {0,1}: walls meet at angle pi/2 or pi/3; =2: asymptotic (one common
  ideal point); >=3: ultraparallel, distance arccosh(|(b,b')|/2) >= arccosh(3/2) = 0.9624. Three pairwise
  intersecting walls are concurrent (a triangle would have angles in {pi/2,pi/3,2pi/3}, sum >= pi); at most 3 walls
  through a point.
T3 (straight-line play SLP): fix any g in R^3_{>0} (e.g. g = h) and f' in U with (f',a_i) = -g_i (f' in C°).
  lambda_T = f' + T z. Walls crossed by the segment {lambda_T : 0 <= T <= T1} are exactly the positive roots beta
  with T1 (z,beta) > g(beta) > 0, so they are LEGAL; the chambers met form a minimal gallery (convexity of the Tits
  cone), i.e. a legal play, in order of decreasing ratio (z,beta)/g(beta). Implementation: state (p, q) with
  q = f'-positions (q = -g initially, transformed like p); next wall = argmin_{p_i>0} (-q_i/p_i). Stop before a
  case-2 crossing => T-position. In H^2 (f' timelike): crossings = walls crossed by the geodesic ray from f'^ in
  the direction of z (perpendicular to l = z^perp if z spacelike).
T4 (per-range counting, sketch -> to be written): walls of N(z) crossed by a geodesic, with values in [V,cV):
  no two nested ultraparallel (timelike/lightlike z: value ~ sinh(dist to x), nested walls differ by factor
  >= e^0.9624 = 2.62; spacelike: same-side-of-l walls differ by cosh(0.9624) = 1.50, corner-cutting walls few).
  Pairwise intersecting/asymptotic families: all walls have an endpoint among <= 6 ideal points; cusp walls
  inside the horoball {y > w} are crossed consecutively (one A~1 run), <= 6 crossings outside it.
- 2026-11-12 (resumed after usage limit). code/slp.py (naive SLP, exact), u4 (code/u4_slp3.py -> out/u4_slp3.jsonl):
  20000 rank-3 Lorentzian instances (entries <= 5), all causal types of z, budgets 2^5..2^40: macro-steps (A~1
  runs compressed) / (X+1) <= 0.65 (z future), 1.00 (past), 0.91 (spacelike), 0.61 (lightlike); max 41 macros.
  Out-of-disk crossings (lambda_T spacelike): NONE when f' timelike and z future; they occur for z past/spacelike
  (and when f' is spacelike), only for GCMs with an entry >= 3 (infinite-area triangle groups, Tits cone sticks
  out of the disk). => H^2 argument covers: all z for entries <= 2; z in the closed future cone for all types.
- Algebraic facts found (replace the H^2 arguments where possible):
  (V) values along an ultraparallel dihedral ray: V_j = A lam^j + B lam^-j, AB has the sign of (z_P,z_P) where
      z_P = projection of z on the dihedral plane P. z timelike/lightlike in U (sig (2,1), P sig (1,1), P^perp
      spacelike) => (z_P,z_P) <= 0 => V monotone with ratio >= lam >= (3+sqrt5)/2 between consecutive terms.
  (I) 3 roots with pairwise pairings in {0,+-1}: Gram det = 8-2(a^2+b^2+c^2)+2abc >= 0, but 3 independent vectors
      in sig (2,1) have det < 0 => dependent => they span a positive definite plane => <= 3 walls (A2).
  (P) (b,b') = +-2 => b -+ b' isotropic, orthogonal to both: the common endpoint. A wall has exactly 2 isotropic
      lines in b^perp (sig (1,1)); pairwise-asymptotic families of size >= 4 share one endpoint (EKR for 2-sets).
- NEXT: closed-form A~1 run inside the SLP (code/slp_fast.py), exact check vs naive SLP; then write the rank-3 proof.
- u5 (code/slp_fast.py, code/u5_fastcheck.py -> out/u5_fastcheck.jsonl): closed-form A~1 runs inside the SLP agree
  EXACTLY with the naive SLP on 6000/6000 instances (same end p, H, kind, #firings; same macro counts). With budgets
  2^50..2^400: macro-steps <= 0.772 (X+1), max 290 macros, up to 2^193 firings compressed.
- u6 (code/u6_episodes.py -> out/u6_episodes.jsonl): rank-3 episodes of float ACCEL-R at O+ (n = 4, 5; 1147
  instances, 10227 episodes): Gram type finite 2549 / affine-or-degenerate 1491 / Lorentzian 6187; z future 3028,
  spacelike 1695, lightlike 1464 (mostly z = 0?), past 0. Lorentzian with an entry >= 3 and z not future: 2472 ->
  the case not covered by the H^2 proof DOES occur in practice.
- u7 (code/u7_thmG_gap.py -> out/u7_thmG_gap.jsonl, u7b_example.py -> out/u7b_example.txt): AUDIT OF THEOREM G.
  Fact (d) ('two episodes of one call are separated by a thick step') is FALSE as stated: an episode can end with
  the top y BELOW all its positive partners sigma (then the case-2 stop is not covered by fact (b), which needs y to
  be the bigger vector of the pair), and the next step is another episode. 15108 float descents (n = 3..10): calls
  with >= 2 consecutive episodes in 2105 descents (none for n = 3), max 3 consecutive; the bound E_l <= T + 1 used
  for Theorem G is violated in 45 descents; max sum_l E_l / (T+1) = 12. Example (n = 4): out/u7b_example.txt.
