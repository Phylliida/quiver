# Moonshot "classes": transport between candidate orders, one descent, polynomial selection
Started 2026-11-11 (late). Folder: docs/moonshots/classes; code in code/.

## Plan
(a) transport formula in vertex coordinates; test the hypothesis "vertex x of class lambda <-> +-c^{k(x)} e_x".
(b) one descent for all classes (Prop descent at any lambda in Lambda(B) if some class is a seed order).
(c) selection as a constraint problem on Pretzel potentials.
(d) prototype onedesc.py vs Cor 7.4 (tools/cmp_cls.decide_tp).

## Derivations so far (thinking, to verify numerically)
- Vertex coords: chi_O(e_x,e_y) = delta - [x<_O y] b_xy depends only on the acyclic orientation O = class of lambda.
  Wiggles = identity in vertex coords.
- Rotation / source->sink flip at x (x a source of O, O' = flipped): T_x = I + e_x b_x (row x of B), i.e.
  T_x(v) = v + (e_x^T B v) e_x: symplectic transvection for B, independent of O. Claim: T_x^T chi_O T_x = chi_O'.
  FN Prop 4.4 (cyclic shift congruence G = c(I+B_1^T)) is exactly this in position coordinates.
- Composite along flip sequence x_1..x_r: T = T_{x1}...T_{xr} = s_{x1}...s_{xr} D, D = diag((-1)^{k(x)}), s = simple
  reflections of chi_O. Full round (topological order): T = -c_O. So c_O = -prod_x (I + e_x b_x) (top. order).
- Hypothesis T_k e_x = +-c^{k(x)} e_x: true for n=2, expected FALSE for n>=3 (1 rotation: s_1 e_n vs c e_n).
- In an obtuse chamber Gamma (any order!), every real root W.e is sign-coherent in Gamma coords (Kac-Moody), so
  Certify reduces to: StOk(O_mu, eps) where eps = signs of roots c^m T_mu e_x; StOk(O,eps) <=> O = O_G (cut form,
  G = {eps=+}).

## Results log
- [COMPUTED] code/test_transport.py: Lambda(B)/~ = Pretzel flip class of find_lambda(B) (BFS by source/sink flips)
  in all 115 tested quivers (n=3..6 random, Ex 7.7, triangle+tails); T^T X_O0 T = X_O; T = g D; c = -prod T_x.
  Helix hypothesis (basis (+-c^{i_x} e_x) with Gram X_O, |i|<=3, <=2 for n=6): for n>=5 only the base class;
  n=3: 42/90 classes, n=4: 31/140. => hypothesis FALSE in general (need rigorous small example for report).
- Next: onedesc.py prototype (descent+walk at one order, transported certificate tests for all classes with
  windows computed from od0's Gelfand constants for transported vectors).
- [COMPUTED] onedesc v1 (descent at lam0 only): selftest/disc/r4b2/r4b3: 0 disagreements; r4b2 1.6 s vs 6.2 s (Cor 7.4),
  r4b3 0.6 vs 1.5 s.  r5 (cases_r5): all agree; c9 (-2,1,0,-1,1,2,-1,2,1,1) -> NO in 0.07 s (Cor 7.4 version: timeout).
- [PROVED, see REPORT] eigenvector transport: kernel z of X_O + rho X_O^T (lam_+ = X_O^T z) satisfies z -> diag((-rho)^k) z
  under flips; lam_+^O(e_y) = z_y - sum_{x->_O y} b_xy z_x  (local!).  Same with rho^{-1} for lam_-.
- [PROVED] YES <=> (i) some class passes the sign test (SIGNPASS) and (ii) one descent ends obtuse+triangular+connected
  ("<=" unconditional via Lemma certexists + Thm A; "=>" needs Prop signstable, i.e. sketched Lemma tau-shift).
- [PROVED] NO rules valid at ANY class lambda in Lambda(B): (R1) obtuse descent + period walk certifies no class;
  (R2) >= n+1 of the 2n+1 grid values end stuck/zero.  (R2 does not need Theorem M.)
- [COMPUTED] phase_quick: every YES instance sampled has EXACTLY ONE lam_+-sign-passing class and exactly one lam_- class
  (up to 48 classes). Conjecture U (uniqueness). Phase-cut idea (sort by log|z|/log rho mod 1) FAILS - discard.
- onedesc v2 = dovetailed descents over classes with R1/R2: c9 NO in 0.02 s (R2 at first class), c4 NO in 0.19 s.
- Next: rerun compare with v2 on all sets + tails + rand5/6; run select_exp & phase_exp full (uniqueness stats);
  write REPORT.md.
- [COMPUTED] c9 and c4: R2 fires at the first class (6 stuck/zero of 11 grid values) -> NO in 0.02 s / 0.19 s.
- [COMPUTED] signpass.py on 3 quivers: unique lam_+ and lam_- passing class; sometimes the same class, sometimes not.
  Greedy descent on #violations: many local minima (FAILS).  Height-spread rules: FAIL.
- [COMPUTED, small sample] selectF.py: iteration O -> O_{G(eps(O))} (cut form of own sign vector), potentials by BFS
  (no enumeration): reaches the sign-passing class from EVERY class in <= 6 steps (Ex 7.7, tail5, ...).
- polydecide.py: lam0 -> selectF -> exact sign check -> descents at O* -> certify O* (Lemma certexists) / R2.
  Fallback v2.  tails 2..8 (n up to 11): YES in <= 0.25 s.
- Running: out/run_cmp2.sh (v2 vs Cor 7.4), then out/run_cmp3.sh (poly vs v2; tails, bigtails n<=13, rand5-7,
  selectF full stats).  Then write REPORT.md.
- Writing REPORT.md via the Write tool was BLOCKED by the harness ("subagents return findings as text"); the report
  text goes into the final message to the parent instead (parent can save it as REPORT.md).
- cmp2 (v2 vs Cor 7.4): selftest/disc/r4b2/r4b3/r5: 0 disagreements; r5 v2 sum 0.5 s, tp 2 timeouts (c4, c9).
  tails n=5..8: 0 disagreements; v2 max 6 s, tp up to 177 s at n=8.
- cmp2 final: tails 90 cases 0 disagreements (v2 sum 560 s, of which ~520 s are 3 Markov+tail 'unit' cases spent in
  finite_search - same in both; Cor 7.4 sum 2120 s, max 227 s); rand5 40: v2 0.8 s vs 9.3 s; rand6 30: 1.0 s vs 14.1 s.
- Coordinator: descent agent (docs/moonshots/descent/REPORT.md) also got c9 = NO, by rejecting each of the 5 classes
  separately (>= 6 stuck grid values per class, per-order rule via Lemma 5.3(c)). Our R2 needs ONE class only (transport
  theorem: all classes are seed orders up to isometry if any is). Use Lemma 5.3(c) (any n+1 distinct rational s^2)
  instead of Lemma 6.6 in the R2 proof. Window agent covers windows / NO-side caps: do not duplicate.
- Started out/run_cmp3.sh (polydecide vs v2 on selftest r4b2 r4b3 r5 tails rand5 rand6 rand7 bigtails; selectF stats).

## REPORT
(Report of the "classes" moonshot, 2026-11-11. Writing REPORT.md was blocked for this subagent; parent: save this
section as REPORT.md.)

Labels: PROVED (proof here), COMPUTED (script + numbers), CONJECTURED, FALSE (counterexample). Writeup numbers are
from writeup/acyclicity.aux: Lemma 2.1 coxeter, Thm 2.8 Dyer, Thm 4.1 soundness, Prop 5.1 seedorder, Lemma 5.3
transport, Lemma 5.12 nostuck, Prop 5.13 descent, Lemma 5.14 certexists, Lemma 5.15 tau-shift (sketched),
Prop 5.16 signstable, Thm 5.20 walk, Lemma 6.8 window, Lemma 6.14 caps, Thm 7.1 = Theorem P, Lemma 7.3 swap,
Cor 7.4. FN = arXiv:2406.03604; checked in the source: Prop 4.4 (cyclic shift), Prop 4.5 (wiggles), Thm 2.14
(wiggle class <=> winding numbers), Thm 2.16 (LP construction), parametrized companion tU - U^T (Sec. 6).
Code in code/, outputs in out/.

### Question
Can the classes of Lambda(B) be handled without one descent per class, and can a certifying class be chosen in
polynomial time? (a) explicit transport; (b) one descent for all classes; (c) selection as a constraint problem;
(d) prototype and timings.

### Findings
1. PROVED. Transport is a product of symplectic transvections. Use vertex coordinates. Then the companion X_O
   depends only on the acyclic orientation O of a class, and a source-to-sink flip at x is the isometry
   T_x = I + e_x b_x, where b_x is row x of B. Along a flip path, T = s_{x1}...s_{xr} diag((-1)^{k(x)}). Also
   c_O = -T_{v1}...T_{vn}. Lambda(B)/~ is a single flip class, and its classes correspond to Pretzel potentials k.
2. FALSE for n >= 3. The hypothesis "vertex x of class lambda corresponds to +-c^{k(x)} e_x" fails. It is true
   for n = 2.
3. PROVED. The helix picture is exact on the two Perron eigenlines. Under a flip at x, the kernel vector z of
   X_O + rho X_O^T changes by z_x -> -rho z_x. Hence lambda_+^O(e_y) = z_y - sum_{x->_O y} b_xy z_x, which is
   local. The same holds for lambda_- with rho^{-1}.
4. PROVED. One descent suffices. For mutation-acyclic B, the descent at ANY class ends obtuse at an axis chamber
   for generic s. Conversely, every obtuse end is such a chamber. One period walk with transported certificate
   tests for all classes is complete. Two NO rules hold at a single class:
   - (R1) an obtuse descent whose period walk certifies no class;
   - (R2) at least n+1 grid values end stuck or zero. R2 does not use Theorem M.
5. PROVED. In an obtuse chamber every real root is sign-coherent. Hence Certify at class mu holds iff O_mu equals
   the cut form O_G of the sign vector.
6. PROVED in direction "<=" and conditional in "=>". B is mutation-acyclic iff (i) some class passes the sign
   test (call this SIGNPASS), and (ii) one descent ends obtuse with triangular Gram matrix and connected Q_Gamma.
   The "=>" direction uses Lemma 5.15.
7. SIGNPASS is in NP. Its constraints have scope N[x] u N[y] and are not binary, so we found no reduction to
   2-SAT or difference constraints. For bounded treewidth and degree it is polynomial (PROVED, sketch).
   General complexity is open.
8. CONJECTURED (U), COMPUTED on 328 instances. For mutation-acyclic B, exactly one class passes the lambda_+ test
   and exactly one class passes the lambda_- test.
9. CONJECTURED (F), COMPUTED. The iteration O -> O_{G(sgn lambda^O)} reaches a sign-passing class, from the start
   class, within 9 steps on every instance tested.
10. COMPUTED. Both prototypes agree with Cor 7.4 and with all stored answers.
    - c9 = (-2,1,0,-1,1,2,-1,2,1,1) is NO, by R2 at the first class, in 0.02 s.
    - The SIGNPASS route decides triangle-plus-tail quivers with up to 3072 classes (n = 13) in at most 3.6 s.

### 1. Transport (part a)
Vertex coordinates. For a linear order with orientation O, put
- X_O[x][x] = 1;
- X_O[x][y] = -b_xy if x ->_O y, and 0 otherwise.

Write chi_O(u,v) = u^T X_O v and c_O = -X_O^{-1} X_O^T. This X_O is U(B,lambda) indexed by vertices, so swaps of
adjacent unjoined vertices act as the identity.

Theorem 1 (PROVED). Let x be a source of O, and let O' be O with every edge at x reversed. Then T_x = I + e_x b_x
satisfies T_x^T X_O T_x = X_O'. Equivalently, T_x v = v + (e_x^T B v) e_x.

Proof. We have T e_x = e_x and T e_u = e_u + b_xu e_x. Since x comes first in O, chi_O(e_x, e_v) = -b_xv and
chi_O(e_v, e_x) = 0.
- For u, v != x: chi_O(Te_u, Te_v) = X_O[u][v] - b_xu b_xv + b_xu b_xv = X_O[u][v].
- For v != x: chi_O(e_x, Te_v) = -b_xv + b_xv = 0 = X_O'[x][v], and chi_O(Te_v, e_x) = b_xv = X_O'[v][x]. QED.

In position coordinates this is FN Prop 4.4, G = c(I + B_1^T). The rotated basis is
(s_{w1}w2, ..., s_{w1}wn, w1), i.e. the braid move that carries w1 to the end by left mutations. It is not the
helix move (w2, ..., wn, S^{-1}w1).

Consequences (PROVED).
- (i) A rotation flips the first vertex, which is a source. A wiggle across the ends is two flips. By FN Thm 2.14,
  Lambda(B)/~ is exactly one class of acyclic orientations under source/sink flips. The classes correspond to
  potentials k : V -> Z with k(x) - k(y) in {0,1} on each edge x ->_{O0} y, modulo constants.
- (ii) Along a flip path x1..xr, T = T_{x1}...T_{xr} = s_{x1}...s_{xr} D, where the s_x are the simple
  reflections of chi_{O0} and D = diag((-1)^{k(x)}). The proof is induction using T s_x^O T^{-1} = s_{Te_x} and
  T_x = s_x^O D_x for both flip directions.
- (iii) Flipping every vertex once, in topological order, returns to O. So c_O = -T_{v1}...T_{vn} by Lemma 2.1(b).
- (iv) T depends only on k. Two paths with the same potential differ by commuting flips of non-adjacent vertices,
  and T_x T_y = T_y T_x when b_xy = 0.

COMPUTED (code/test_transport.py), on 115 quivers (random n = 3..6, Ex 7.7, triangles with tails):
- the flip class of find_lambda(B) equals the Lambda(B)/~ of tools/tp_classes;
- the identities in (ii) and (iii) hold exactly.

The helix hypothesis is FALSE. The question is whether, for each class O, some isometry L_O -> L_{O0} sends each
e_x to +-c^{i_x} e_x.
- Finite type, exhaustive (c has finite order; code/helix_finite.py). The number of classes admitting such a
  basis:

  | Quiver | Classes admitting it |
  |---|---|
  | A3 path 0->1->2 | 2 of 4 (fails e.g. for the class of (1,0,2)) |
  | A4 | 2 of 8 |
  | D4 | 2 of 8 |
  | A5 | 2 of 16 |
  | cyclic triangle | 1 of 3 |
  | oriented 4-cycle | 1 of 4 |

- Wild, searching |i_x| <= 3. Only the base class admits it, for every example with n >= 5:
  - Ex 7.7: 1 of 12 classes;
  - triangles with tails: 14 of 252.
- Reason: the helix basis (e2, ..., en, -c^{-1}e1) has Gram entries chi(c^{-2}e1, eb), but U(B, rotated) needs
  -chi(e1, eb).

Theorem 2 (PROVED). For a source x and any t,
  X_O' + t X_O'^T = D_x(-t) (X_O + t X_O^T) D_x(-1/t).
Here D_x(a) is the diagonal matrix with a at position x and 1 elsewhere. The proof compares row and column x.
Now lambda_+ = chi_O(z, -) with (X_O + rho X_O^T) z = 0. Therefore:
- z^(k) = diag((-rho)^k) z^(0);
- lambda_+^{O_k}(e_y) = z_y - sum_{x ->_{O_k} y} b_xy z_x.

At t = -1/rho this is FN's parametrized companion tU - U^T. So the helix picture is exact on the two Perron
eigenlines, and only there.

COMPUTED: the formula matches lambda_+ composed with T to 25 digits on 38 wild instances (code/phase_exp.py). It is
also used, and cross-checked by exact sign tests, in every SIGNPASS run below.

### 2. One descent for all classes (part b)
Theorem 3 (PROVED; same inputs as Thm 5.20). Let B be connected with n >= 3, mutation equivalent to a wild acyclic
quiver, and let lambda in Lambda(B) be arbitrary.
- (i) There is an isometry L : (Z^n, chi_lambda) -> (K_0(Q_1), chi_0) with L c_lambda L^{-1} = Phi,
  L e_a in Delta, and the reflections s_{L e_a} generating W.
- (ii) For generic s, Descent(U_lambda, s lambda_+ + s^{-1} lambda_-) ends obtuse, with
  L Gamma = +-Pi_{phi_{u(s)}}. Conversely, every obtuse end, for any s, is such an axis chamber.
- (iii) The period walk meets only slice chambers. In one of them, for the class mu of a seed order and some
  |m| <= window, the Gamma-coordinates of c^m T_{lambda<-mu} e^mu_a are sign-coherent and satisfy StOk(U_mu, +-eps).
- (iv) Every success in (iii) is a certificate at order mu, by Thm 4.1.

Hence rules R1 and R2 hold. Theorem D holds with (2n+1) descents at one class instead of (2n+1)|Lambda/~|. The caps
of Lemma 6.14 apply verbatim at lambda, since they use the transport only through (i).

Proof.
- (i) Take a seed t of the pattern of Q_1 (as in Thm 5.20) with B^t = B, and a seed order sigma. Then sigma is in
  Lambda(B) by Thm 7.1. By §1, lambda is reached from sigma by flips and swaps. This gives a basis (v_a) of L_sigma
  with Gram U_lambda, obtained from (e_a) by moves v -> s_{v_j} v. So v_a lies in W.(+-e) and <s_{v_a}> = W. Put
  L = L_sigma composed with (e_a -> v_a).
- (ii) Lemma 5.3(a,b) and Prop 5.13 use the transport only through (i).
  - s-scaling: lambda_+- composed with L^{-1} equals kappa_+- l^+-. The sign rule of Spectral is
    isometry-invariant and gives kappa_+ kappa_- < 0.
  - So the functional is eta phi_{u(s)} with u(s) = |kappa_-| / (|kappa_+| s^2). Only r = |kappa_- / kappa_+|
    depends on lambda.
  - By Lemma 5.3(c), at most n rational values of s^2 are non-generic.
  - Converse: let Gamma be an obtuse end. It is a basis of real roots generating W, and its Gram matrix is a
    symmetric generalized Cartan matrix. So every real root lies in +-N Gamma (Kac, Prop. 5.1). Since phi > 0 on
    Gamma, phi is nonzero on every root, so phi is generic. Then Gamma = Pi_phi by Thm 2.8.
- (iii) Argue as in Thm 5.20. The walk meets Gamma* = +-L^{-1}(simples of Q_1) up to a power c^k. In Gamma*, the
  coordinates of T_{lambda<-sigma} e^sigma_a are the c-vectors of t. Pass to the class representative by
  Lemma 7.3, and use Lemma 6.8 for the window.
- (iv) T^{-1} Gamma is obtained from e^mu by moves and has the same Gram matrix.
- R2: if B were mutation-acyclic, the at least n+1 generic values would end obtuse, never stuck (Lemma 5.12) and
  never zero. If B were Dynkin or affine, Spectral would return `unit` at every class, because c_lambda is
  conjugate to Phi. R2 uses Lemmas 2.7, 5.2(b), 5.3(c), 5.12, Thm 2.8 and (H5), but not Theorem M. QED.

The descent agent proved c9 = NO independently by rejecting each of its 5 classes separately. Theorem 3 explains why
the classes behave alike: one class is enough.

### 3. Selection (part c)
Lemma 4 (PROVED). Every root in W.e is sign-coherent in any obtuse chamber, by the proof of 3(ii). Moreover
StOk(U_mu, eps) holds iff O_mu = O_G, where G = {eps = +} and O_G is defined as follows: follow the arrows of B,
except reverse every arrow from V\G into G. The reason is that a joined pair can never have signs (-, +) in that
order. So the test at (mu, Gamma, m) is the fixed-point condition O_mu = O_{G(eps)}.

Theorem 5. Assume B is connected and non-acyclic, and Spectral returns `wild` at one class (hence at every class).
- (<=, PROVED) Suppose some class mu passes the sign test (this property is class-invariant), and some descent
  ends obtuse with triangular Gram matrix and connected Q_Gamma. Then B is mutation-acyclic, with certificates at
  mu for all large |m|. Proof: Lemma 5.14 applies verbatim to mu and T^{-1} Gamma; then apply Thm 4.1.
- (=>, needs Lemma 5.15) Theorem 3(ii) gives the descent, and Prop 5.16 gives a sign-passing class.

SIGNPASS as a constraint problem. By Theorem 2, for the class with potential k:
- eps_y = sgn(z_y - sum_{x->y} b_xy z_x), where z = diag((-rho)^k) z^(0);
- for every edge x ->_{O_k} y, the signs (eps_x, eps_y) are not (-, +), and eps_x = eps_y implies b_xy > 0
  (up to a global sign).

The quantity (-1)^{k_y} eps_y depends only on the in-neighbour set of y, and only through a weighted threshold
over that set. So each constraint has scope N[x] u N[y] and is not binary in k. This is the obstruction to a
difference-constraint or 2-SAT formulation.

What we can say:
- SIGNPASS is in NP: the entries of k are at most n, and a check needs O(n^2) signs in Q(rho).
- Dynamic programming over a tree decomposition of the cube of the graph solves it in n^{O(w)}. For a core with
  pendant paths this is linear in the tail length (PROVED, sketch).

Ideas that failed (COMPUTED):
- cuts of the phase cyclic order log|z_x| / log rho mod 1;
- choosing the class of minimal height spread;
- greedy local search on the number of violated edges, which has many local minima (code/phase_exp.py,
  code/signpass.py).

COMPUTED (code/selectF.py, out/selectF.out), on 328 wild mutation-acyclic instances with up to 192 classes:
- Uniqueness: every instance has exactly one lambda_+ passing class and exactly one lambda_- passing class. They
  are sometimes the same class.
- NO instances: 0 or 1 passing classes each, out of 56.
- Iteration F, keeping the cut form that lies in the flip class and computing potentials by BFS without
  enumerating classes:
  - from the start class it reaches a passing class (for lambda_+ or lambda_-) in all 328 instances, within at
    most 9 steps (the maximum 9 is for tails of length 5 and 6);
  - from every class it succeeds in 327 of the 328 instances.

### 4. Prototypes and experiments (part d)
The two prototypes, both in exact arithmetic, with every YES re-verified by verify_certificate:
- code/onedesc.py, decide_onedesc_v2: dovetailed descents over the classes with step caps 200·4^j, then R1 or R2.
  In every chamber all classes are tested, with windows computed from the Gelfand constants of the descent class
  (window_vecs).
- code/polydecide.py: lambda_0, then iteration F, then an exact sign check, then descents at O*, then a certificate
  at O* (Lemma 5.14). It falls back to v2 if no O* is found or O* stays undecided after cap 800.

Comparison scripts: code/compare.py (v2 against Cor 7.4, i.e. tools/cmp_cls.decide_tp) and code/compare3.py (poly
against v2). They ran with 8 processes and a 300 s timeout per case.

| Set | Cases | Disagreements | v2 / Cor 7.4: sum (max) s | poly / v2: sum (max) s |
|---|---|---|---|---|
| selftest | 49 | 0 | 0.2 (0.03) / 0.5 (0.31) | 0.3 / 0.2 |
| r4b2 | 266 | 0 | 1.4 (0.03) / 5.1 (0.28) | 2.1 / 1.7 |
| r4b3 | 100 | 0 | 0.4 (0.02) / 1.2 (0.08) | 0.7 / 0.5 |
| cases_r5 | 20 | 0 | 0.5 (0.19) / 1.7 (0.65), with 2 Cor 7.4 timeouts (c4, c9) | 2.1 (1.8) / 0.4 |
| tails, n = 5..8 | 90 | 0 | 560 (172) / 2120 (227) | — |
| tails, n = 4..8 | 75 | 0 | — | 2.4 (0.12) / 11.9 (1.8) |
| rand5 YES | 40 | 0 | 0.8 / 9.3 | 0.8 / 0.8 |
| rand6 YES | 30 | 0 | 1.0 / 14.1 | 1.1 / 0.9 |
| rand7 YES | 16 | 0 | — | 1.0 / 1.8 |

Notes on the table:
- In the first tails run, 520 of the 560 s for v2 are three Markov-plus-tail cases of `unit` type, spent in
  finite_search. Both methods spend this time.
- In compare3, 30 "disagreements" on tails were against a wrong reference label in my script: the triangle
  (2,3,3) is mutation-cyclic by BBH, since 4+9+9-18 <= 4. Poly and v2 agree on all 75 cases.

Scaling on triangle-plus-tail quivers (out/cmp3_bigtails.out, 6 cases per n):

| n | Classes | poly max (s) | v2 max (s) |
|---|---|---|---|
| 9 | 192 | 0.16 | 4.9 |
| 10 | 384 | 0.50 | 15 |
| 11 | 768 | 0.43 | 43 |
| 12 | 1536 | 1.19 | 118 |
| 13 | 3072 | 3.55 | ≥ 300 (one timeout) |

On the hard rank-5 cases:
- c9: R2 at the first class, in 0.02 s.
- c4: v2 decides it in 0.19 s. This NO instance does have a lambda_+ passing class, and its descents there are
  long, so poly falls back to v2 (1.8 s).

Rules used by v2 on NO instances, out of 228 NO cases in total:
- Lambda empty: 71;
- R1: 38;
- R2: 21;
- spectral type `unit` or `none`: the rest.

### 5. What is needed next
1. Prove Conjecture U and a polynomial bound for iteration F, or find a polynomial SIGNPASS algorithm for general
   graphs. Together with Lemma 5.15, this would replace the factor |Lambda/~| by a polynomial selection step.
2. Write out Lemma 5.15, which "=>" of Theorem 5 needs. Theorem 3 (walk-based) does not need it.
3. lambda_0 in polynomial time. Prescribe winding numbers on a cycle basis made of chordless cycles and use the LP
   of FN Thm 2.16. If B is mutation-acyclic, this class is the seed-order class, so the remaining chordless cycles
   need not be checked.
4. Bottlenecks 2 and 3 (descent length, window) are untouched; they belong to the descent and window agents.
   Theorem 3 means only one class needs a short descent, and R2 lets NO come from whichever class is stuck first.
5. Port decide_onedesc_v2 (R1, R2, transported tests) into mutation_acyclic.py.
