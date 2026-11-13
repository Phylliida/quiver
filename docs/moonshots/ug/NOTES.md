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

## Rank-3 theorem: statement and proof (written 2026-11-12)

### Setting and goal
General form (writeup sec:ug): A symmetric GCM of size 3, linearly independent alpha_1..3 in (V, ( , )) with
(alpha_i, alpha_j) = A_ij, h linear with h_i := h(alpha_i) > 0, y in V with H := h(y) > 0 and integer pairings
p_i = (y, alpha_i). Firing at i: allowed iff p_i > 0 and H - p_i h_i > 0 (case 1); y <- y - p_i alpha_i.
B := H / min_i h_i, X := log2 B. Fired values satisfy 1 <= p_i < B.
A *T-position* is a position with p <= 0, or with some p_i > 0 and p_i h_i >= H (a case-2 firing is available).
This is exactly what Theorem G needs from a top reduction (stop at dominance or before a case-2 move); a position
where no firing is allowed (the writeup's "stopping position") is a T-position, but not conversely.
Macro-steps used: (M1) a single firing; (M2) an *A~1 run*: a maximal sequence of consecutive firings of the SLP
(below) alternating on a pair {i,j} with A_ij = -2, computed in closed form; (M3) if A is of type A~2, one
closed-form jump. Every macro-step is a composition of case-1 firings (= admissible moves), as ACCEL/Theorem G
require. NOTE: an M2 run may stop before the end of the maximal allowed {i,j}-play (it stops when the straight line
leaves the cusp), so it is a "partial affine macro-firing"; this is allowed by Theorem G (only compositions of case-1
firings are needed) but differs from the literal definition in writeup sec:ug.

### Lemma 1 (classification; PROVED)
(a,b,c) := (-A12, -A13, -A23) in Z_{>=0}. det A = 8 - 2(a^2+b^2+c^2) - 2abc. A is reducible iff two of a,b,c
vanish... (precisely: iff the graph on 3 nodes with edges {a,b,c > 0} is disconnected). Connected cases:
 - finite (positive definite): a^2+b^2+c^2+abc < 4 and connected: (1,0,1) up to permutation (A3);
 - affine: a^2+b^2+c^2+abc = 4, connected: (1,1,1) (A~2) only [(2,0,0) is A~1 + A1, disconnected];
 - otherwise det A < 0, trace A = 6 > 0, so A has exactly one negative eigenvalue: signature (2,1) (LORENTZIAN).
Proof: Sylvester; 2x2 minors 4 - a^2 etc. The integer solutions of a^2+b^2+c^2+abc <= 4 are found by inspection
(if max >= 2 then the other two are 0, giving (2,0,0) with value 4). QED.
Consequence: in the Lorentzian case U := span(alpha) carries a form of signature (2,1); each root (norm 2) is
spacelike and beta^perp meets the hyperboloid model H^2 of U in a geodesic ("wall" H_beta).

### Lemma 2 (rigidity of walls; PROVED)
Lorentzian case, beta != +-beta' roots of W_S (all in Z alpha_1 + Z alpha_2 + Z alpha_3, so (beta,beta') in Z).
(a) |(beta,beta')| <= 1: walls meet at angle pi/2 or pi/3 (cos = |(beta,beta')|/2); = 2: asymptotic (they share
    exactly one ideal endpoint, the isotropic line spanned by beta -+ beta', which is orthogonal to both); >= 3:
    ultraparallel at distance arccosh(|(beta,beta')|/2) >= arccosh(3/2) =: d0 = 0.9624.
(b) No three pairwise-intersecting walls bound a triangle; four pairwise intersecting walls do not exist.
    Algebraic proof: for three roots with pairwise pairings x,y,w in {0,+-1}, the Gram det is
    8 - 2(x^2+y^2+w^2) + 2xyw >= 8 - 6 - 2 = 0; three linearly independent vectors of U (signature (2,1)) have Gram
    det < 0, so the three roots are linearly dependent, i.e. lie in a 2-dim subspace on which the form is positive
    definite (it contains two roots with |pairing| <= 1); their walls pass through the point of H^2 orthogonal to
    that plane. The roots in a positive definite plane with integer pairings form a rank-2 finite crystallographic
    simply-laced root system: A1 x A1 or A2, at most 3 walls. So pairwise-intersecting families have <= 3 walls.
(c) Each wall H_beta has exactly two ideal endpoints (the two isotropic lines of beta^perp, a (1,1)-plane); two
    walls are asymptotic iff they share an endpoint (and then (beta,beta') = +-2: if b^perp, b'^perp share an
    isotropic line xi, the plane span(b, b') is degenerate (xi^perp contains both), so (b,b')^2 = 4). A family of
    >= 4 walls that are pairwise asymptotic shares one endpoint (a pairwise-intersecting family of 2-element sets
    of size >= 4 is a star).
(d) If an ideal point xi is the endpoint of two walls, it is a *cusp*: the walls through xi are exactly the H_beta
    with beta in xi^perp; the reflections in them generate an infinite dihedral group of affine type (pairings +-2)
    fixing xi. In the upper half-plane model with xi = infinity they are the vertical lines x in c0 + (w/2)Z for some
    w > 0 (a discrete group of isometries of R generated by reflections).
(e) (horoball) With this normalisation every wall not through xi is a semicircle of Euclidean radius <= w.
    Proof: a semicircle (centre m, radius R) meets every vertical x = c with |c - m| < R, at an angle with
    cos = |c - m|/R, which must be 0 or 1/2 by (a) (|pairing| <= 1 for intersecting walls); so at most 3 of the
    >= 4R/w - 1 verticals in (m - R, m + R) can be met: R <= w.
    So the horoball B_xi := {y > w} meets only walls through xi, and B_xi is convex.
(f) A geodesic segment sigma crosses at most 6 walls through xi at points outside B_xi, and the crossings with
    walls through xi inside B_xi are consecutive among all crossings of sigma.
    Proof: sigma vertical: crosses no vertical. sigma on a semicircle of radius rho: if rho <= w its horizontal
    extent is <= 2w, at most 5 verticals; if rho > w, its part with y <= w consists of two arcs of horizontal
    extent rho - sqrt(rho^2 - w^2) < w, at most 3 verticals each. sigma ∩ B_xi is connected and B_xi contains only
    walls through xi. QED.

### Lemma 3 (future cone; PROVED)
Lorentzian, connected. K := 2I - A >= 0 is irreducible; A indefinite => Perron root mu > 2; Perron vector u > 0
gives f0 := sum u_i alpha_i with (f0, alpha_j) = (2 - mu) u_j < 0 and (f0, f0) = (2 - mu)|u|^2 < 0.
"Future" := the nappe of f0. C := {lam in U : (lam, alpha_i) <= 0 all i} (the closed fundamental chamber, in the
sign convention where p <= 0 is dominant). For lam in C \ 0: (lam, f0) = sum_i u_i (lam, alpha_i) < 0, so every
timelike or isotropic vector of C is future; W (generated by reflections in spacelike vectors) preserves each
nappe, so every timelike/isotropic vector of the Tits cone W C is future.
The edges of the simplicial cone C are e_k ∝ alpha_i^perp ∩ alpha_j^perp ({i,j,k} = {1,2,3}); e_k is timelike,
isotropic or spacelike according as span(alpha_i, alpha_j) is positive definite (a_ij <= 1), degenerate (= 2) or
Lorentzian (>= 3). Hence if all a_ij <= 2 ("finite area"), C = cone(e1,e2,e3) lies in the closed future cone and
so does the Tits cone.

### Lemma 4 (straight-line play SLP; PROVED, any rank)
Fix g in R^r_{>0} (any; the code uses g = h; in the H^2 arguments below g := -((f0, alpha_i))_i, i.e. f' = f0).
State: p (positions of y), q (positions of a vector f' with (f', alpha_i) = -g_i; q := -g initially), T := 0.
Step: among i with p_i > 0 take i minimising (-q_i/p_i, i); if H - p_i h_i <= 0 stop (T-position); else fire i on
both p and q, T := -q_i/p_i. Stop also if p <= 0 (dominant).
(a) Invariant: q + T p <= 0 componentwise, and the sequence of T's is non-decreasing. Proof: at the chosen i,
    (q + T'p)_i = 0 for T' = -q_i/p_i, and (q + T'p)_l <= 0 for all l (minimality, and l with p_l <= 0 stay <= 0 for
    T' >= T); after firing, (s_i(q + T'p))_l = (q + T'p)_l - A_il (q + T'p)_i = (q + T'p)_l. QED.
    Hence lambda_T := f' + T z lies in the closed chamber v C (v = product of the fired reflections) for T between
    consecutive firing times: the play follows the segment {lambda_T}, crossing at each step the wall through
    lambda_{T'}. A hyperplane is crossed at most once by a segment unless it contains it (excluded by the strict
    choice), so no wall is crossed twice: the fired word is reduced and the play is a minimal gallery.
(b) Every firing has p_i > 0 by construction (legal); the stop rule makes it end at a T-position or at dominance.
(c) The walls crossed up to time T are exactly the positive roots beta with T(z,beta) > g(beta) (they separate
    f'^ from lambda_T); in particular (z,beta) >= 1 for all of them.

### Lemma 5 (monotone values; PROVED)
U of signature (2,1) (or (r-1,1), same proof), z in V with (z_U, z_U) <= 0 where z_U is the projection of z to U
(for the game only (z, .) on U matters; the projection exists since A is nondegenerate). Let delta1, delta2 be
positive roots with -(delta1, delta2) = m' >= 3, a_j := u_{j+1} delta1 + u_j delta2 (u_0 = 0, u_1 = 1,
u_{j+1} = m' u_j - u_{j-1}) and V_j := (z, a_j). Then (V_j) is monotone, and if V_k > 0 and V_l > 0 with k < l then
max(V_k,V_l) >= lam^{l-k} min(V_k,V_l), lam = (m' + sqrt(m'^2-4))/2 >= (3+sqrt 5)/2 = 2.618.
Proof. P := span(delta1, delta2) has signature (1,1) (Gram det 4 - m'^2 < 0); write a_j = c+ lam^j e+ + c- lam^-j e-
with e+- isotropic in P (general solution of the recursion). (a_j,a_j) = 2 gives c+ c- (e+,e-) = 1.
V_j = A lam^j + B lam^-j with A = c+ (z,e+), B = c- (z,e-). Write z_P = x+ e+ + x- e- (projection to P): then
(z,e+) = x- (e+,e-), (z,e-) = x+ (e+,e-), so AB = x+ x- (e+,e-) [c+ c- (e+,e-)] = (z_P, z_P)/2. U = P + P^perp
with P^perp positive (signature count), so (z_P,z_P) <= (z_U,z_U) <= 0, AB <= 0. If A >= 0 >= B then
V_{j+1} - lam V_j = B lam^-j (1/lam - lam) >= 0: increasing, and positive from V_k on; symmetric if A <= 0 <= B. QED.

### Lemma 6 (nesting; PROVED)
Lorentzian rank 3. Let beta != beta' be walls crossed by a minimal gallery from C (i.e. both in the inversion set
of the current chamber E). If the walls are disjoint, they are nested (both separate the open region C ∩ H^2 from
E ∩ H^2, and of two disjoint geodesics separating two connected sets one lies between the other and each set),
(beta, beta') >= 2 (unit normals pointing away from C of nested half-planes have product cosh(dist) >= 1), and if
(beta,beta') >= 3 they lie on one ray a_k, a_l of the canonical simple system {delta1, delta2} of
<s_beta, s_beta'> (writeup Lemma rays / accel REPORT Lemma 1: roots of an infinite dihedral reflection subgroup with
positive pairing lie on one ray). Consequently, if (z_U,z_U) <= 0, the values (z,beta), (z,beta') differ by a factor
>= 2.618 (Lemma 5).

### Proposition 7 (counting, z timelike or lightlike; PROVED when all SLP crossings happen inside H^2)
Lorentzian rank 3, (z_U, z_U) <= 0, and suppose every wall crossed by the SLP is crossed at a point of H^2 (i.e.
lambda_T is timelike at every crossing). This holds (Lemma 3) if all a_ij <= 2, or if z_U is in the closed future
cone (then the segment from f0 to z_U stays in the closed future cone, which is convex).
Then the SLP reaches a T-position or the end after at most 42 * ceil(log2 B) macro-steps (M1/M2).
Proof. All crossed walls have integer values in [1, B) (Lemma 4(c) and case 1: p_i < H/h_i <= B). Split [1,B) into
R_t = [2^t, 2^{t+1}), t = 0..ceil(log2 B)-1. Fix t and let F_t = crossed walls with value in R_t.
 (i) No two walls of F_t are disjoint and ultraparallel (Lemma 6: factor >= 2.618 > 2), so any two meet in H^2
     or are asymptotic.
 (ii) Take a maximal pairwise-intersecting subfamily I_t of F_t (|I_t| <= 3, Lemma 2(b)) and let E_t be the set of
     <= 6 endpoints of its walls. Every wall of F_t \ I_t misses some wall of I_t, hence is asymptotic to it, hence
     shares an endpoint with it (Lemma 2(c)): every wall of F_t has an endpoint in E_t.
 (iii) Charge each macro-step to its first crossed wall. For eta in E_t: if eta is not a cusp, at most one wall has
     endpoint eta. If eta is a cusp, the walls through eta crossed by the SLP are: <= 6 outside B_eta, and those
     inside B_eta, which are consecutive (Lemma 2(f)); consecutive crossings of walls through eta are firings
     alternating on a simple pair {i,j} with a_ij = 2 of the current chambers (the chamber between two consecutive
     crossings has both walls as sides, sharing the ideal vertex eta), hence lie in one M2 run, whose first wall
     is the only one of them that can be charged. So at most 1 + 6 = 7 charged walls per eta, <= 42 per t.
 Every macro-step crosses at least one wall, so #macro-steps <= sum_t 42 = 42 ceil(log2 B). QED.
Remark: the bound is order-free except for (iii), which uses that the SLP follows a geodesic of H^2.

### Proposition 8 (counting, z spacelike, finite area; PROVED)
Lorentzian rank 3, all a_ij <= 2, (z_U, z_U) > 0. Then the SLP (with f' = f0) reaches a T-position or the end after
at most 84 ceil(log_{1.5} B) + 84 macro-steps.
Proof. By Lemma 3 all crossings are in H^2, along the geodesic ray sigma from f0^ in the direction of the pole z_U
of l := z_U^perp ∩ H^2; sigma is perpendicular to l (the plane span(f0, z_U) has normal orthogonal to z_U), meeting
it at o (if at all; if f0^ is on the pole side, sigma moves away from l and only (A) below occurs).
(A) Walls disjoint from l: |(z,beta)| = sqrt(2 (z_U,z_U)) cosh d(l, H_beta) (product of unit spacelike vectors with
    disjoint hyperplanes). If two such crossed walls are disjoint and on the same side of l, the one crossed closer
    to o separates the other from l (both cross sigma, which is perpendicular to l at o), so the distances to l
    differ by >= d0 and the values by a factor >= cosh(d0) = 1.5. Use ranges [1.5^t, 1.5^{t+1}) separately for the
    two sides of l: within a range and a side, walls pairwise intersect or are asymptotic; (ii)-(iii) of Prop. 7
    give <= 42 charged walls per (range, side).
(B) Walls crossing l (and sigma): they cut a right angle at o, so pass within arcsinh(1) of o (right triangle with
    legs a,b: sinh(alt)^2 = sinh^2 a sinh^2 b/(cosh^2 a cosh^2 b - 1) < 1). A chain of three nested ones would need
    distance >= 2 d0 = 1.925 > 2 arcsinh(1) = 1.763 between the outer two: impossible. Nesting (disjoint walls
    ordered along sigma) is a partial order whose incomparable pairs intersect or are asymptotic; height <= 2, so
    (Mirsky) the family is a union of 2 antichains, each charged <= 42 as in (ii)-(iii). Total <= 84.
Sum: 2 * 42 * ceil(log_{1.5} B) + 84. QED.
(Correction to (B): order walls crossing sigma by "W1 < W2 iff W1, W2 are ULTRAPARALLEL and W1 is crossed first";
this is transitive (W2 separates W1 from W3, so d(W1,W3) >= 2 d0 > 0), chains have length <= 2 as stated, and
incomparable pairs intersect or are asymptotic, which is what (ii)-(iii) need.)

### Lemma 9 (closed-form A~1 runs; PROVED; code/slp_fast.py, exact check u5)
Current chamber, SLP fires x and then y with A_xy = -2; k the third node, b = -A_xk, c = -A_yk. For any position
vector P (p or q), D := P_x + P_y is invariant under firings of x and y, and after 2n alternating firings
P = (P_x + 2nD, P_y - 2nD, P_k + n((b+2c)P_x + cP_y) + (b+c) D n(n-1)) (induction on n); firing 2n has value
p_x + 2nD (node x), firing 2n+1 has value p_y + 2p_x + 2nD (node y); the height spent is the corresponding sum
(quadratic in n). The run continues at step m iff (i) the value is > 0, (ii) the height after the firing is > 0,
(iii) the SLP picks the J-node, i.e. p_k <= 0 or (-q_k/p_k, k) > (-q_node/p_node, node).
Each of (i), (ii), (iii) holds on an initial segment of m (so binary search applies; O(log run length) = O(X)
evaluations): (i) the value is linear in n with positive starting value; (ii) on the segment where (i) holds the
height decreases; (iii) map xi^perp (the line at infinity of the projective chart in which xi is the vertical
point at infinity; the Tits cone lies in {(lam, xi) <= 0} because W-translates of xi are positive imaginary
roots, Kac Prop. 5.1, so the segment {lambda_T} does not cross it): the walls through xi are vertical lines
x = t_m, the cusp chambers u_m C are the strips {t_m <= x <= t_{m+1}, y >= M_m(x)} whose lower sides M_m have
slopes increasing linearly in m (the parabolic translation acts by the shear (x,y) -> (x+w, y + 2wx + w^2)), so
Gamma := sup_m M_m is convex and "the SLP stays in the strip chain at step m" <=> the segment is above Gamma at the
next vertical; segment minus Gamma is concave, so these m form an interval containing the start. QED.
(The same argument shows the crossings of xi-walls inside the convex region {y > Gamma} are consecutive, in the
projective chart, even outside H^2; only the bound on xi-walls crossed below Gamma uses H^2 (Lemma 2(f)).)
Degenerate case: if lambda_T passes exactly through a cusp point xi (isotropic), all walls through xi have the
same crossing time; the tie-broken SLP alternates on the cusp pair, i.e. one M2 run (it must end by the budget:
beyond xi the segment leaves the closed future cone, so in finite area the play cannot continue past T_xi).

### Lemma 10 (the A~2 jump; PROVED as a method, NOT implemented)
A of type A~2, delta = a1+a2+a3 spans rad A, d := p1+p2+p3 is invariant. The SLP is defined while
(lambda_T, delta) = -g(delta) + T d < 0 (the Tits cone of an affine group). Normalising to level -1,
mu_T := (q + Tp)/(g(delta) - T d) moves on a straight segment (or ray) of the affine plane E = {sum mu = -1}, and
the walls are the lines {(mu, alpha) = k}, alpha in {a1, a2, a1+a2}, k in Z. For any T the chamber of lambda_T is
the alcove of mu_T: v_T = w t_nu with nu given by the integer parts of (mu_T, alpha) and w in W(A2) (6 candidates);
the state after v_T is (v_T^-1 p, v_T^-1 q, H - (h(y) - h(v_T^-1 y))) with v_T^-1 y given by Kac (6.5.2)
t_nu(x) = x + (x,delta) nu - ((x,nu) + (nu,nu)(x,delta)/2) delta (as in accel/code/e7b_ug.py:complete). The height
is non-increasing along the segment (legal play), so the last chamber with positive height is found by bisection
on T; consecutive crossing times are ratios g(beta)/(z,beta) of numbers of poly bit size, so O(poly(X, bits))
bisection steps suffice. The result is the end of the SLP: a T-position or the dominant end. One macro-step.

### Theorem UG3 (status per case)
For r = 3 the SLP with macro-steps M1/M2/M3 reaches a T-position (or the end) after at most
 (1) A reducible (components of rank <= 2): 2 ceil(log_{2.618} B) + 6 macro-steps (rank 2 with a >= 3: the values
     of an alternating play form a positive Chebyshev sequence, hence valley-shaped with factor >= 2.618 per step
     away from its minimum; a = 2: one M2 run; a <= 1: <= 3 firings; components are played one after another, a
     T-position of a component being one of the whole game)  -- PROVED;
 (2) A finite (A3): <= 6 firings (the SLP is reduced, Lemma 4)  -- PROVED;
 (3) A affine (A~2): one M3 jump  -- PROVED (method), not implemented;
 (4a) A Lorentzian, z_U timelike or lightlike, and [all a_ij <= 2 or z_U in the closed future cone]:
     <= 42 ceil(log2 B)  -- PROVED (Prop. 7);
 (4b) A Lorentzian with all a_ij <= 2, z_U spacelike: <= 84 ceil(log_{1.5} B) + 84  -- PROVED (Prop. 8);
 (5) A Lorentzian with some a_ij >= 3 and z_U NOT in the closed future cone (past timelike, spacelike, or past
     lightlike): CONJECTURED (same form). Gap: the SLP then crosses walls while lambda_T is spacelike (outside H^2,
     inside the part of the Tits cone that sticks out of the disk along funnels); Lemma 2(f) (<= 6 cusp walls crossed
     outside the horoball) and, for spacelike z, Prop. 8 (A)/(B) use the geodesic sigma in H^2. Lemmas 5, 6,
     2(a)-(e) and 9 hold there unchanged, so what is missing is only: (G1) a bound on walls through a cusp xi
     crossed by the segment below the convex curve Gamma when the segment is outside H^2, and (G2) for spacelike z
     the analogue of (A)/(B) for crossings outside H^2.
     COMPUTED: u4 (20000 instances, all causal types): macros <= 1.00 (X+1); u5 (6000, X up to 400): <= 0.77 (X+1).
Each macro-step costs O(X) exact evaluations (binary searches) on numbers of polynomial bit size.
In every proved case: U_3(X) <= 144 X + 168 (crude: 84 log_{1.5} B <= 143.6 log2 B).

### Lemma 11 (crossings outside H^2; PROVED) -- closes case (5)
u4b (code/u4b_outside.py -> out/u4b_outside.jsonl): the large 'out' counts of u4 were DEGENERATE passages of the
segment through a cusp point (N(lambda_T) = 0, all walls of the cusp crossed at the same T; e.g. seed 7206 with
symmetric data h2 = h3, p2 = p3). Strictly spacelike crossings: only for GCMs with an entry >= 3, at most 29 per
instance (7863 instances), and the roots crossed there always span a space of rank <= 2. Proof of what this shows:
(a) Caps. For a chamber vC (a projective triangle whose sides are walls, each meeting the open disk), the part
    outside the closed disk is a disjoint union of "caps", one at each ultra-ideal (spacelike) vertex e, bounded by
    the two sides through e and an arc of the circle. [K := disk ∩ triangle is convex and meets every side; for an
    outside vertex e pick c, c' in K on the two sides through e; the segment [c,c'] ⊂ K cuts e off from the third
    side and from the other vertices.]
(b) The segment {lambda_T} meets the closed disk in a connected set; once lambda_T is strictly outside, it stays
    outside, and (Lemma 4(a)) it stays in the Tits cone, hence in caps. A cap at e can only be left through a side
    through e, and the neighbouring chamber's cap across that line is again at e (the reflection fixes the line
    pointwise). So all walls crossed while lambda_T is outside pass (projectively) through one ultra-ideal point
    e = v e_k: their roots are orthogonal to e, i.e. they are roots of the stabiliser v W_{ij} v^-1 of e
    (stabiliser of a point of v C = parabolic generated by the reflections fixing it), an infinite dihedral group
    with m' = a_ij >= 3.
(c) Crossed walls of this group are pairwise disjoint and crossed by one minimal gallery, hence nested with positive
    pairing and on one ray (Lemma 6); their values V_j (integers, 1 <= V_j < B) satisfy V_{j+1} + V_{j-1} = m' V_j.
    A positive such sequence is valley-shaped and at least doubles per step away from its minimum (if
    V_{j+1} >= V_j then V_{j+2} >= (m'-1) V_{j+1} >= 2 V_{j+1}), so at most 2 ceil(log2 B) + 1 walls are crossed
    outside H^2, each one M1 step.
(d) Degenerate passage through a cusp point xi (lambda_T isotropic): (f', xi) < 0 strictly (xi is a W-translate
    of delta_J, a nonzero nonnegative combination of simple roots after translation; f' in C°) and
    (lambda_T, xi) = (T - T_xi)(z, xi) changes sign at T_xi, while the Tits cone lies in {(lam,xi) <= 0}: the
    play cannot pass T_xi, so the crossings at T_xi form one M2 run that ends at a T-position (budget).
(e) The crossings while lambda_T is timelike are crossings of the geodesic sigma = segment ∩ H^2 (from f0^ to the
    exit point), so Prop. 7 (for (z_U,z_U) <= 0) and Prop. 8 (z_U spacelike; sigma is perpendicular to l because
    the segment's line passes through the pole z_U) apply to them verbatim, without the finite-area hypothesis.

### Theorem UG3 (PROVED in all cases; the A~2 jump is a method, not yet implemented)
For every rank-3 instance of the height-bounded numbers game (any symmetric GCM, any realisation, any integer
start), the SLP with macro-steps M1/M2/M3 reaches a T-position (or the dominant end) after at most
   U_3(B) <= 146 log2(B) + 173   macro-steps,  B = h(y)/min_i h(alpha_i)  (and 0 steps if B < 1),
each computable with O(log B) exact operations on numbers of polynomial bit size. Cases: reducible (1), finite (2),
A~2 (3): as in the case list above; Lorentzian: Prop. 7 or Prop. 8 for the crossings inside H^2 (<= 42 ceil(log2 B)
resp. <= 84 ceil(log_1.5 B) + 84) + Lemma 11 (<= 2 ceil(log2 B) + 1 outside, + 1 degenerate run).
[84 (1.7095 X + 1) + 84 + 2(X+1) + 1 + 1 <= 145.6 X + 172.]
