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
