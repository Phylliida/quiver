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
