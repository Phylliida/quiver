# Termination of the adjacent (braid) descent — journal (agent, started 2026-11-20)

Task: prove or refute that the adjacent descent terminates for every U (strictly dominant real
eigenvalue of c) and generic beacon; write TERMINATION.md. Rules: journal before real tool calls;
only new files in docs/adjacent-descent/; no commits.

## Log
- Read journal.md, PROOF.md, paper §2 (coxeter, perron, tits, dyer), §5 (axis, transport, nostuck,
  descent), prop:lorentz, scripts adj_experiment.py / user_v2_sim.py / adj_term_hunt.py.
- Facts collected: Lemma transport(a) only uses chi_0(Lx,Ly)=chi_U(x,y) (any braid transport L);
  sign rule => <x',x'> < 0 always (prop:lorentz), so finiteness <=> A Lorentzian (rho>0).
  Generic psi + braid-equivalence to acyclic Q => Q connected (otherwise psi vanishes on the simples of
  the components without rho) => Q wild (rho>1).
- Plan: (1) Case A write-up; (2) particle/limit analysis of an infinite run (heights monotone per
  particle); (3) rank-1 triple model in adjacent setting (exact); (4) fast simulator + adversarial
  numerics (ranks 6-8, structured, many s, precision check); (5) look for a potential/obstruction.
- KEY OBSERVATION (pair mechanism): a contiguous block of positions evolves under its own moves
  exactly like the adjacent descent of the block (Gram = principal block, functional = psi restricted).
  For a pair (x,y) adjacent with alpha = G_xy >= 3: if psi(x) = mu psi(y) with mu^2 - alpha mu + 1 = 0
  (psi vanishes on an isotropic vector of span(x,y)), then sigma/sigma^{-1} at the same positions is
  self-similar: heights scale by mu_- each step => INFINITE admissible run. Impossible in Lorentzian /
  case A (finite windows), possible in bad signature for special real s*: s*^2 = -(l-_i + t l-_j)/(l+_i + t l+_j),
  t root of t^2 + U_ij t + 1 = 0. Under Sage normalization (l- = +-tau(l+), tau: rho -> 1/rho) rational
  s != 1 cannot hit s* when sqrt(alpha^2-4) not in Q(rho) (Galois argument) -- so robust (open-in-s)
  mechanisms are the real question for the user's code. Next: numerics for s* (pair_sstar.py).
- pair_sstar.py: hits are common in bad signature (rank 4 sig (2,2)): e.g. U=[[1,2,2,-4],[0,1,3,0],[0,0,1,-1],[0,0,0,1]],
  pair (1,2) (0-idx), s*~1.17469. pair_run.py: policy 'first' runs 49/98/193 steps at dps 40/80/160
  (precision-limited => infinite in exact arithmetic, as proved); GREEDY stalls after 2 steps there.
  => any-step semantics refuted for real s*. Launched pair_greedy_search.py (pg4.log, pg5.log) for a
  greedy infinite run. Next: rank-3 block descents with arbitrary functional (robust mechanisms for rational s).
- rank-3 blocks with random algebraic functionals (block3.py): 1200 runs, all terminate, precision-independent.
- GREEDY infinite runs found (pg4.log): e.g. U=[[1,0,-1,-3],[0,1,4,-2],[0,0,1,0],[0,0,0,1]], pair (1,2), sg=+1:
  greedy stalls at 39/74 steps at dps 40/80 (precision-limited). Next: inspect tails (admissible-move
  lists) to build an exact certificate for the greedy rule.
- CLEANEST GREEDY EXAMPLE: U1=[[1,-3,3,-1],[0,1,0,-4],[0,0,1,-4],[0,0,0,1]], f=x^4-47x^3+480x^2-47x+1, rho~32.0857,
  sig (2,2), pair (0,1), U_01=-3, psi(e0)/psi(e1) = -(3-sqrt5)/2, s*~0.6015461 (Sage normalization).
  Greedy: 2 steps at block (2,3) (alpha=4), then ONLY admissible move is sigma at (0,1) forever; blocking
  is purely combinatorial: g2_k=chi(w_k,z2) strictly decreasing <0, g3_k strictly increasing >0
  (recurrence g_{k+1}=3g_k-g_{k-1}, starts (-16,-41), (4,11)); (0,3) blocked by 1, (1,3) blocked by 2.
  Plan: exact certificate script cert_U1.py (sympy exact Q(rho), interval checks), then rank-3 special
  blocks (Markov, (2,b,b)) with DFS over move choices for robust (open-in-s) mechanisms.
- triple_model.py (isolated rank-1 triple, adjacent rules, DFS over choices): MANY branches reach depth 400
  for generic values (e.g. P=(40.345,42.494,34.515) all positive). The user's "(+,-,+) freezes" is right but
  (+,+,+)-type configurations seem to allow very long / infinite runs. Investigating whether infinite in
  exact arithmetic (robust, open-in-s mechanism -> would hit rational s too).
- TRIPLE ANALYSIS (proved by hand): in an all-positive rank-1 triple with u=P1-P2, v=P3-P2, K=P1-P2+P3:
  (1,2)-move: v -> v+|u| (decrease 2|u|), (2,3)-move: u -> u+|v| (decrease 2|v|), P2 -> K-u-v.
  If u,v<0 (middle largest), K>0, u/v irrational: always taking the SMALLER-decrease move = subtractive
  Euclid on (|u|,|v|) forever, heights -> K>0 (Z empty!). Open condition => robust in s (rational s ok).
  Greedy (larger decrease) overshoots -> terminates. Mixed-sign triples have a unique move (forced,
  greedy-compatible); DFS shows some mixed-sign starts reach depth 400 -> checking forced dynamics.
- triple_forced2.py: isolated triple greedy max 2074 steps (mean 6.6), never capped (1500 random);
  minstep capped 3% (the u,v<0, K>0 Euclid regime). So triple mechanism = any-step only.
- Galois lemma (Sage normalization): irreducible char poly, s in Q_{>0}\{1} => psi_s(beta) != 0 for all
  nonzero rational beta (tau: rho->1/rho automorphism, l- = eta tau(l+), s^2 z = -eta tau z => s^4=1 or z=0).
- Next: systematic rank-3 Gram survey (all (a,b,c) in [-4,4]^3, random functionals, greedy + DFS) to see
  which blocks allow infinite runs; then build robust rank-4 example with Markov block at rational s.
- Markov-block search: rank 4 always degenerate A (sig (2,1,1)), rank 5 char poly always reducible
  (odd degree reciprocal => factor x+-1). Handle via V0 = rational (+-1)-eigenline: Galois lemma gives
  psi_s(beta)=0 iff beta in V0 (rational s != 1). Candidate (rank 5, rho~4.39, sig (3,2), s-range
  [1.09,1.97] contains 1.12): U2=[[1,-2,2,0,3],[0,1,-2,-2,-2],[0,0,1,3,1],[0,0,0,1,-1],[0,0,0,0,1]].
  Next: degenerate rank-3 blocks under greedy with precision doubling; then certificates.
- Degenerate rank-3 blocks (74 types x 12 functionals x greedy/first/last, dps 30 vs 60): no precision
  dependence. U2 checked: charpoly (x+1)(x^4-7x^3+13x^2-7x+1), V0=Q(2,7,4,-4,2), A(v0,v0)=58 != 2;
  at s=1.12 block (0..2) is Markov (-2,2,-2) with signs (+,-,+) => normalized all +2; heights
  (0.2271,0.6954,0.5130): middle largest, K=0.0447>0. Greedy stalls (10 steps).
- Writing certify_counterexamples.py: exact sympy (charpoly, factorization, adjugate rows, nullspaces)
  + mpmath.iv (dps 100) for all sign decisions; interval replay of U1's greedy transient.
- certify_counterexamples.py: ALL CHECKS PASSED. Part A (U1, s*): rho dominant, f irreducible over Q and
  Q(sqrt5), eta=-1, s* in 0.6015461049963432850..., D != 0 => generic; greedy steps 0,1 at (2,3) decided;
  tail data (g2)=(-16,-41), (g3)=(4,11), G23=-4. Part B (U2 at s=28/25,137/100,161/100): Markov block
  normalized all +2, middle largest, K = 0.0448/0.341/0.588 > 0, V0=Q(2,7,4,-4,2), A(v0,v0)=58.
- Next: robustness survey of greedy on rank-4/5 blocks with arbitrary algebraic functionals
  (block3.py k=4,5), and greedy searches at rational s ranks 6-8 with planted structures.
- near_sstar.py: greedy on U1 at s = s* truncated to k digits: steps 5,8,13,18,23,27,32,37 for
  k=1,5,...,29, identical at dps 60/120/240 => finite for each rational s but UNBOUNDED as s -> s*
  (~1.2 steps/digit = 1/log10(mu_+^2)). Next: greedy_hunt.py ranks 6-8 at the user's rational s.
- Hunts (greedy, rational s in {1.12,.77,1.61,1.37,.613,2.91}, dps 60 vs 120): random ranks 6-8, planted
  Markov (triple regime) ranks 5-8, planted |U|>=3 pairs ranks 5-8: all stall/obtuse, max 100 steps; two
  suspects differ at dps 60 only (120 = 240). Investigating the divergence (tie artifact?).
- Lemma (rational s, any normalization with l+- in Q(rho)^n): pair mechanism needs mu in Q(rho), i.e.
  sqrt(alpha^2-4) in Q(rho) (psi_s(x),psi_s(y) in Q(rho), mu irrational over Q(rho) => both zero).
- Suspect markov_5 at s=291/100: dps60/120 diverge at step 0 because two moves have EXACTLY equal
  decrease (4.6468449737...); greedy tie-break is rounding-dependent; both runs finite. Not a counterexample.
- Next: s-grid scan (300 rationals) on U1, U2 and other bad-signature hits, greedy dps 60/120; then write
  TERMINATION.md.
- s-grid (300 rationals k/60, greedy, dps 60 vs 120): U1 max 5 steps, U2 max 163 (s=4/5), three other
  hits max 13; all stall, precision-independent. (One run errored in eigdata at dps 120; ignored.)
- Observation: B1 = U1^T - U1 is ACYCLIC (2 -> 0 -> 1 -> 3, 0 -> 3, 2 -> 3); identity is not a topological
  order. B2 = U2^T - U2 contains the Markov triangle 0->1->2->0 (weights 2).
- Writing TERMINATION.md now.
- TERMINATION.md drafted. Fixing: run counts from logs, U1-specific precision numbers, blk4 DIFF check,
  wording (summary table "any rule", Thm 5.1(e) alpha=2 case, H definition).
- U1 greedy at s*: 51/98/195 steps at dps 40/80/160 (precision-limited). First hunt totals: 186 random +
  28 markov + 54 pair greedy runs (ranks 5-8). Launched big batch (termination/big/*.log): ranks 6-8,
  random x4 seeds x150, markov x2 x800, pair x2 x150.
- blkdiff.py: blk4 DIFF = exact tie of two decreases (7.3163793294777510809622155914...) at step 0.
- Mixed-sign triple phase analysis: e=d-K, d'=a-K, e_new = e mod d', d''=(d'-e_new) mod (K+e_new) - K;
  for K=0 this is the Euclidean algorithm (forced moves => greedy-compatible), infinite; for K != 0 it
  should stop once gaps ~ K. K = psi(x+q1-q2+q3) (norm-2, NOT a real root: 4th class mod 2Lambda).
  Testing on the line model with K=0 (greedy, dps 30/60/120).
- K=0 mixed triple: phase map (d, a=P2 mod d) -> (d mod a, a mod (d mod a)) = Euclid; all moves forced
  (unique admissible) => greedy-compatible infinite block run at special s (|Z|=3). Numerics: total height
  decays geometrically until precision (line model lacks tie check afterwards, hence cap artifact).
  Adding as a block-level remark (Prop 2.5) in TERMINATION.md.
- Doc: added Prop 2.5 (forced K=0 triple, Euclid phase map, |Z|=3 at block level), fixed refs; softened
  K != 0 claim (no proof). Waiting for big batch to update §7 counts.
- Big batch: 38 suspects (step counts differ between dps), all small (<= 17 steps) and erratic
  (e.g. 2/3/2) => likely exact ties in greedy decisions. Checking with tie-robust greedy (first among
  moves within 10^(-dps/2) of the max) at dps 80 vs 160 (tiecheck.py).
- tiecheck.py: all 38 suspects AGREE at dps 80/160 under tie-robust greedy, each with >= 1 near-tie
  => precision dependence was entirely exact greedy ties. No precision-limited greedy run at rational s.
- (user: "continue") find815: U=[[1,0,0,1,-2,0],[0,1,1,2,2,2],[0,0,1,0,-2,2],[0,0,0,1,-1,2],[0,0,0,0,1,1],[0,0,0,0,0,1]],
  s=28/25: 815 steps at dps 60/120/240 (genuinely finite), rho~10.95, sig (4,2). Inspecting mechanism.
- 815-step run = affine pair (alpha=2) with tiny gap psi(delta)~0.0066 translating ~5.4/0.0066 times;
  finite (fixed gap). Another source of long-but-finite runs.

## Session 2 (new agent, 2026-11-20): review + first-found rule
- Read TERMINATION.md, this journal, certify_counterexamples.py, tt.py, user-impl/is_mutation_acyclic_adj.sage.
  Note: tt.py policy 'first' = user's descend_adjacent order (a<b lexicographic, sigma (moved=b) before
  sigma^-1), up to a relative tolerance 10^(-2dps/3) in the admissibility test.
- Observation for task 2(a): at Gamma_0 of U1 at s*, the pair (0,1) = (-e0, e1) has G01 = 3 and
  psi(-e0) = mu_- psi(e1); (0,1) is the FIRST pair the user's rule checks and sigma is tried first, and
  adjacent positions are always wiggle-adjacent => first-found takes sigma at (0,1) forever (Prop 2.2),
  infinite from step 0, no transient needed. To certify: replay with intervals.
- Plan: (1) re-run certify_counterexamples.py; (2) step-by-step proof check; (3) first-found port with
  exact-ish (interval) decisions; (4) pair mechanism at s^2 = 2^{1/(n+1)}: degree argument (worked out:
  e=1 impossible; e=2 forces 2d=n+1, d odd => f non-palindromic => 2d<=n contradiction; d even => norm
  argument -N(2^{1/d}) = 2 > 0... contradiction) + degenerate s-independent case x-mu y in ker l+ ∩ ker l-.
- Running certify_counterexamples.py now.
- certify_counterexamples.py re-run: ALL CHECKS PASSED (1.7 s). Proof review so far: Thm 1, Prop 1.1, 1.2,
  Cor 1.3, Lemma 2.1, Prop 2.2, 2.3, Lemma 2.4, Prop 2.5, §3.1 genericity argument, Tail Lemma, §4
  checks: OK. ERRORS FOUND: (i) Thm 5.1(e) "s^2 in S_exc" ignores the degenerate case
  lambda_+(x-mu y) = lambda_-(x-mu y) = 0 (s-independent); §6 inherits it. (ii) §4 "every generic s in
  [1.09,1.97]" imprecise (gap-ratio irrationality is not genericity). (iii) §7 MARKOVCOUNT placeholder:
  logs give 87 runs (7/38/33/9 for ranks 5-8), 1 DIFF. (iv) Summary says user runs greedy at rational s;
  actually first-found at algebraic s. Signatures of A for U1,U2 not checked by script -> checking now.
- Signatures verified exactly (charpoly of A, isolating intervals): U1 (2,2), U2 (3,2). OK.
- §7 tallies from logs: random 5364 runs (2478/1770/1116 for ranks 6/7/8), 37 DIFF; markov 87, 1 DIFF;
  pair 210. Matches the "38" of tiecheck.
- Writing termination/ff.py: faithful port of user's descend_adjacent (first-found), mpmath at given
  dps, default s = 2^{1/(2(n+1))}; then reproduce orchestrator numbers (U1: 1 step at alg s / 1.12,
  41 at 30-digit s*; U2: 11/7/12 at 1.12/1.37/alg).
- ff.py reproduces orchestrator: U1 stall 1 (alg, 28/25, 137/100); U2 stall 12/11/7 (alg/28/25/137/100),
  all precision-independent (60/120/240). Next: U1 at exact s* (computed at working precision) and at
  truncations; trace first moves.
- (a) DONE numerically: ff on U1 at s*: 53/99/195/388 steps at dps 40/80/160/320 (precision-limited), the
  first moves are all sigma at (0,1), alpha 3 (as predicted). Truncations of s* to k = 5/10/20/30/40 digits:
  10/16/28/41/53 steps, identical at dps 60/120/240 (finite, ~1.2 steps/digit). Proof: Gamma_0 already has
  the Prop 2.2 (mu_-) pair at positions (0,1), which the user's loop checks first => sigma at (0,1) forever.
- Rank 3 remark (to verify numerically): det A = -2(m-2) with m = rho + 1/rho => rho > 1 forces sig (2,1),
  rho < -1 forces (1,2): Prop 1.1 always applies => every rank-3 run terminates.
- Rational-s pair idea: quadratic palindromic f (L = Q(sqrt D)), start pair (0,1) with alpha=|U01|>=3,
  sqrt(alpha^2-4) in L. Then s^2 rational <=> Re(lambda_{+,1}) = U01/2, and then s^2 = -eta(k-2q)/(k+2q)
  (lambda_{+,1} = U01/2 + q sqrt D, k sqrt D = +-sqrt(alpha^2-4)). Plan: exact search rank 4/5.
- Writing termination/ff_hunt.py (first-found adversarial hunt, alg s + 6 rationals, dps 60 vs 120, 240 on
  suspects; bad signature only).
- ff_hunt.py works (rank 4 w3: few U pass the dominant-real + non-Lorentzian filter). Launching background
  batch -> termination/ffh/*.log: random ranks 4-7 (w 2,3,4), markov ranks 4-7, pair ranks 4-7,
  nearpair ranks 4-6.
- Writing termination/rat_pair_search.py: exact Q(sqrt D) search, rank 4, quadratic f containing rho,
  start pair (0,1) with |U01|>=3 and sqrt(alpha^2-4) in Q(sqrt D); report U with s^2 rational (and square).
- rat_pair_search.py B=4 (14 s): 64 hits with s^2 rational, 16 with s^2 a rational SQUARE. Up to sign
  changes of basis vectors: U_a = [[1,3,3,3],[0,1,2,3],[0,0,1,3],[0,0,0,1]] (f = x^2-7x+1, D=5, alpha=3) at
  s^2 = 4 (mu_+) and 1/4 (mu_-)  => candidate RATIONAL s = 2 and s = 1/2 counterexamples for first-found.
  Others: [[1,3,3,3],[0,1,2,4],[0,0,1,4],..] s^2 = 3/2, 2/3; [[1,4,4,4],[0,1,2,3],[0,0,1,3],..] s^2 = 11, 1/11;
  [[1,4,4,4],[0,1,2,4],[0,0,1,4],..] s^2 = 5, 1/5 (not squares). Checking U_a now (signature, V0, ff runs).
- U_a CHECK: chi_c = (x-1)^2 (x^2-7x+1), rho = (7+3sqrt5)/2 = phi^4 ~ 6.854, A degenerate (det 0, sig
  (1,2,1), rad A = Q(e1-e2)). ff at s=2: 72/144/288 steps at dps 60/120/240; s=1/2: 76/145/291
  => precision-limited (infinite). s = 28/25: stall 1. B_a = U_a^T - U_a is ACYCLIC (all arrows j->i, j>i).
  Next: V0 = ker (c-1)^2, check no real root in V0 (genericity), exact data, sign checks.
- U_a V0 = span(r=(0,-1,1,0), v=(3,-5,0,3)) (lattice basis), A|V0 = diag(0,-40): negative semidefinite,
  never 2 => no real root in V0 => psi_s generic at every rational s != 1 (Galois lemma). So U_a, s=2 (and
  s=1/2) is a RATIONAL-s counterexample for the first-found rule (pair hypothesis at start pair (0,1)).
  Next: trace at s=2, runs at alg s and near 2; then exact certificate (Part C).
- PROVED (by hand) isolated Markov block under first-found: (+++) state lasts one phase (first-found always
  marches the (1,2) pair until a crossing); afterwards forced mixed-sign phases. Key identity: after the
  crossing c_j (new outer value N_j, sign eps_j alternating), eps_j K = |N_j| + |M_j| - |N_{j-1}| and
  continuation needs |N_{j-1}| > |M_j|, so |N_j| > eps_j K; crossing decrease = 2|N_j|. Every other
  crossing decreases total height by > 2|K| => finitely many phases if K != 0. So the isolated first-found
  triple terminates unless K = 0 (and at alg s, K=0 needs a rational vector in V0).
- Checking rank-3 formula chi_c = (x+1)(x^2-mx+1), det A = -2(m-2) symbolically.
- Rank-3 formula verified: chi_c = (x+1)(x^2 - m x + 1), m = a^2+b^2+c^2-abc-2, det A = -2(m-2).
- ff hunt (partial): IMPORTANT SUSPECTS:
  (S1) U_m = [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]] (markov, rank 5): steps grow with
       dps at EVERY s incl. alg (alg: 326/2159/2951; 28/25: 286/1427/3339) => possible s-independent mechanism.
  (S2) U_t = [[1,1,4,3,-1],[0,1,4,0,0],[0,0,1,2,-2],[0,0,0,1,-1],[0,0,0,0,1]] at 28/25: timeout 4000 at 60/120/240.
  (S3) small erratic diffs (rank 5: [[1,0,-1,-3,-1],[0,1,-3,0,3],[0,0,1,0,0],...] 2/0/0; markov [[1,-2,1,-2,2],..]
       3/2/3; pair [[1,-3,0,0,0],...] 2/1/1): likely eigen-accuracy/tie artifacts; check.
  rat_pair_search B=5: 176 hits, 16 square (same as B=4?). Investigating S1 first.
- S1 trace (alg s, dps 60): ONLY block moves (0,1) sigma^-1 and (1,2) sigma (alternating phases), heights of
  positions 0..2 -> 0, positions 3,4 frozen: this is the forced K=0 triple of Prop 2.5 at the ALGEBRAIC s.
  chi_c = (x+1)(x^4-27x^3+88x^2-27x+1), sig (3,2). Hypothesis: V0 = ker(c+1) contains +-e0+-e1+-e2 (K = 0 for
  ALL s). Checking V0, A(beta,beta), and whether beta is a real root (mod-2 orbit test).
- S1: V0 = Q beta, beta = e0 - e1 + e2, A(beta,beta) = 2, beta mod 2 NOT in the mod-2 orbit of the simple
  roots => beta not a real root => psi generic at alg s (and rational s != 1, if f irreducible). K = psi(beta)
  = 0 for ALL s: the start block (0,1,2) (all U entries +2) is exactly Prop 2.5's configuration at every s.
  chi(beta, e3) = chi(beta, e4) = 0. Need: outside pairs (0,3),(0,4) never admissible / wiggle-adjacent.
- S1 = COUNTEREXAMPLE D (first-found, ALGEBRAIC s, also rational s): proof sketch: start block (e0,e1,-e2)
  is Prop 2.5's configuration for every s with this sign pattern (K = psi(beta) = 0, beta in V0); the
  (3,4) move is admissible from the start but first-found never reaches it (a block move is always found
  earlier); (0,2) blocked (G01,G12 != 0); (0,3),(0,4) blocked via 0<1<3 / 0<1<3<4 as long as
  (G13,G23) != (0,0); G_{a3} = chi(gamma_a,-e3) = phi3(gamma_a), phi3 = 2(x0 - x2) on span(e0,e1,e2), ker =
  span(beta, e1) => phi3(g1)=phi3(g2)=0 forces both heights in h(e1)*Z_{>0}; after step 0 only the e1
  particle has height >= h(e1) => never. G34 = 3 (positions 3,4 never move). The (3,4) move occurs only when
  precision runs out (step 325 at dps 60).
- K=0 sign patterns: P1 = P0 + P2 excludes frozen (+-+) patterns and forces the continuing orientation.
  Next: exact certificate (Part D) incl. irreducibility of f; then S2.
- S2 = finite: 7593 steps, an alpha=2 (affine) pair at (2,3) translating with gap ~2.65e-4 (like the 815 run).
  Not a counterexample (cap 4000 was too small). Next: S3 small diffs.
- S3 suspects = NON-GENERIC psi (psi(e_i) = 0 exactly for simple roots in V, e.g. chi_c = (x+1)(x^2-16x+1)
  (x^2-9x+1) with e0, e3 in V): zero heights, rounding-dependent; excluded (not counterexamples).
- CLEAN blocking argument for D: g0 - g1 + g2 (line-model alternating sum) is an INVARIANT VECTOR of every
  block move, = beta. phi3 = chi(., e3)|span(e0,e1,e2) = (-2,0,2) != 0 kills beta; if phi3(g1)=phi3(g2)=0 then
  beta in span(g1,g2), impossible. => (G13,G23) != (0,0) always => (0,3),(0,4) never wiggle-adjacent. Holds
  for every s and every sign pattern (K=0 patterns all continue). So D's first-found run is infinite for every
  s with psi_s generic and ker psi_s ∩ span(e0,e1,e2) = R beta: all but countably many s, incl. alg s and all
  rational s != 1 (if f irreducible). Verifying: f irreducible, s-grid, greedy on U_m.
- f irreducible. s-grid k/20 (k=1..40,50,60,80,100) on U_m, first-found dps 40 vs 80: all precision-dependent
  except s = 1 (stall 8 both; s=1 is the Galois-exceptional value). Greedy on U_m: erratic (alg: 326 / timeout
  20000 / 2954 at dps 60/120/240) -> tracing greedy.
- Greedy on U_m (28/25): one (3,4) sigma move at step 3 (gamma3 = 3e3+e4, gamma4 = -e3, heights 1.6, 0.177),
  then only block moves (K=0 Euclid) until precision is exhausted (dps 120 then cycles in noise -> timeout).
  So greedy likely infinite too. Checking whether any non-block move is ever admissible after step 3.
- Greedy on U_m at dps 200: non-block admissible moves only at steps 0-3 (28/25, alg, 1/2) or never (s=2);
  afterwards only the block's unique move => greedy also follows the K=0 Euclid forever (numerically, 600
  steps). Not proven for greedy (an outside sigma at (a,j) needs G_aj h_a < 2 h_j; products G*h ~ 1/partial
  quotient could get small). Report as strong numerical evidence only.
- Hunt status: ranks 5-7 done; rank-4 random/markov still running. nearpair_4 "suspects" are at absurd s
  ~6e30 (s* with tiny denominator) -> lambda_- part below working precision: artifacts.
- Proof of Theorem D written out (journal-level): line model with invariant vector beta = g0-g1+g2, K=0 sign
  patterns, (+++) first phase, outside pairs blocked by beta-argument + G34 != 0. Lemma FF (front pair).
- Writing termination/certify_firstfound.py: Part A' (U1, s*, front pair), Part C (U_a, s=2, 1/2, exact
  Q(sqrt5)), Part D (U_m, every generic s; exact spectral/V0/mod-2 data + interval replay at alg s, 28/25).
- certify_firstfound.py: ALL FIRST-FOUND CHECKS PASSED (Part A' U1 s*; Part C U_a s=2, 1/2 exact in Q(sqrt5);
  Part D U_m: V0 = Q beta, A(beta,beta)=2, beta mod 2 not in 13-class orbit, phi3 = (-2,0,2), U34 = -3;
  interval replay 40 block moves at s = 2^(1/12), 28/25, 2, 1/2).
- Next: dtype_search.py: how common is the D mechanism (front Markov block, beta in V), ranks 4-7.
- dtype_5 first hit: [[1,2,2,-1,3],[0,1,2,2,3],[0,0,1,3,0],[0,0,0,1,3],[0,0,0,0,1]] beta non-root, ff alg timeout
  3000 at dps 60 and 120 -> inspecting.
- dtype_5 hit = same mechanism D with a huge Euclid partial quotient (one phase > 2900 steps, gap 4.6e-21 vs
  values 1e-17): consistent, not precision-limited within 3000 steps.
- random_4_w4 done: 1522 U, 10654 runs, all stall/obtuse, no DIFF.
- NOW REWRITING TERMINATION.md (summary, Prop 1.4 rank<=3, Lemma 2.4(c), Prop 2.5 remark, §3.3 ff at s*,
  §4 wording, Thm 5.1(e) degenerate case, §6, §7 count 87, §8, new §9 first-found).
- TERMINATION.md edited: summary (4 counterexamples), §0 first-found reading, Prop 1.4 (rank<=3), Lemma 2.4(c)
  (degree lemma, V s-independent, odd rank V != 0), Prop 2.3/2.5 remarks, §3.3 A', §4 wording + ff counts,
  Thm 5.1(e) degenerate case + proof line, §6 rewritten (Q1 first-found V=0, Q2 greedy), §7 87, §8.
  Next: write §9; collect hunt totals.
- dtype_search: rank-6 D-type hit [[1,2,2,0,-3,3],[0,1,2,-2,-2,3],[0,0,1,-2,1,0],[0,0,0,1,2,-3],[0,0,0,0,1,1],
  [0,0,0,0,0,1]] (even rank!) ff alg 410/2843 steps at dps 60/120 (precision-limited). Rank-5 hit with stall 1
  is non-generic (psi(e0) = 0, chi_c = (x-1)^2(x+1)(x^2-7x+1)). Writing §9 now.
- §9 written (9.0 rule/port, 9.1 Lemma 9.1 + A' + C, 9.2 Prop 9.2 isolated block, 9.3 Thm 9.3 = D, 9.4,
  9.5 Prop 9.5 pair at alg s, 9.6 numerics (FFTABLE placeholder), 9.7 answers); Reproduction moved to §8.
  Waiting for rank-4 hunts to fill FFTABLE. Meanwhile: re-read whole doc for consistency.
- Doc consistency edits (§0 normalization note, §4 heading "at rational s", §7 qualifier). Now testing
  Prop 9.2 numerically on the line model (ff_triple_line.py): random K != 0 must stop, precision-indep.
- ff_triple_line.py: 3000 random K != 0 triples under first-found: all stop, precision-independent (dps
  30/60/120), max 1061 steps; K = 0 triples precision-limited. Consistent with Prop 9.2.
- !!! rank-4 suspect at the ALGEBRAIC s: U4t = [[1,3,-3,2],[0,1,1,-3],[0,0,1,-2],[0,0,0,1]] timeout 4000 at
  dps 60/120/240. Investigating (affine translation or new mechanism?).
- U4t: finite, 5588 steps, all (2,3) sigma^-1 with alpha = 2: affine pair translating by gap 5.5e-4 (chi_c
  irreducible, sig (2,2)). Not a counterexample.
- Prop 9.5 proof expanded (operators T_+-, palindromic/non-palindromic identity, renamed field F, degree M,
  norm Nm to avoid clashes with K and N). Q1 wording V. Waiting on rank-4 random w2 / markov 4 hunts.
- COORDINATOR LEAD (kerB mechanism): Markov triangle on 0,1,2 with v = e0+e1+e2 in ker B = ker(c+1); example
  n=5 B = [[0,2,-2,-4,2],[-2,0,2,0,-5],[2,-2,0,4,3],[4,0,-4,0,-4],[-2,5,-3,4,0]] at s_alg. This is the SAME
  mechanism as my counterexample D (U_m is sign-equivalent in structure: block (2,2,2) with beta = e0-e1+e2 in
  ker(c+1); theirs block (-2,2,-2), delta = (1,-1,1), beta = e0+e1+e2). Plan: generalize Part D of
  certify_firstfound.py into a reusable certificate front_markov(U) with a general chain condition for the
  (0,k) pairs; certify U_m, the coordinator's U_c, and the rank-6 dtype instance; add D' to TERMINATION.md.
- Generalized certificate front_markov(U): PASSES for U_m (D) and the coordinator's U_c (D'):
  U_c = [[1,-2,2,4,-2],[0,1,-2,0,5],[0,0,1,-4,-3],[0,0,0,1,4],[0,0,0,0,1]], chi_c = (x+1)(x^4-96x^3+590x^2-96x+1),
  rho ~ 89.41, V = Q(1,1,1,0,0), mod-2 orbit 8 classes, phi3 = (4,0,-4), phi4 = (-2,5,-3), J = [3,4];
  interval replay of 40 block moves at 2^(1/12), 28/25, 2, 1/2. U_6 fails "V = Q beta": chi_c has (x+1)^2,
  dim V = 2 -> extend certificate: V ∩ span(e0,e1,e2) = Q beta and no norm-2 real root in V.
- certify_firstfound.py Part D generalized (dim V arbitrary: V ∩ block span = Q beta; norm-2 vectors of V
  enumerated when A|V pos. def., mod-2 tested): ALL FIRST-FOUND CHECKS PASSED for U_m (D), U_c (D'), U_6 (D'',
  chi_c = (x+1)^2 f, dim V = 2, norm-2 vectors only +-beta, J = [3,4,5]).
- Observation: ker(c+1) = ker B (cv = -v iff U^T v = U v), so V ⊇ ker B always; phi_j(beta) = (B beta)_j = 0
  automatically, J = outside vertices adjacent to the triangle. Mechanism D in quiver terms: Markov triangle
  (0,1,2) whose alternating vector is in ker B + chain condition.
- Launching background ff.py check of U_c at dps 60/120 (orchestrator: 41016/41364). Updating §9.3.
- tt.eigdata returns None for U_c (left_eigvec(c, 1/rho) fails its rank/tolerance test) -> such U were
  silently skipped ('noeig') by the hunts. For the U_c numerical check use mpmath eig instead (uc_check.py).
- uc_check: U_c first-found at default s: 41016 (dps 60) / 41366 (dps 120) steps, block-only until the end
  (then a (3,4) move in noise) -> matches orchestrator (41016/41364). Doc §9.3 rewritten as general Theorem
  9.3 (hypotheses (V), (chain); identity ker(c+1) = ker B) with instances D, D', D''; dtype remark corrected
  (4 rank-5 hits violate (V), certificate rejects them); §8 caveat on tt.eigdata skipping U.
- Killed (by PID) the unfinished background jobs: ff_hunt random rank 4 w2, markov rank 4 (no output: not
  counted), dtype_search ranks 4 (0 hits) and 5 (14 HIT lines so far). Both certificates re-run: ALL PASSED.
- Final doc edits: dtype counts (rank 5: 14 hits, 8 D-like, 6 quadratic-rho rejected by (V)); Lemma 2.4 title.
  DONE. Summary for report: A greedy+first-found at s*, B any-step rational, C first-found s=2 (rank 4,
  A degenerate), D/D'/D'' first-found at alg s and every rational s != 1 (front K=0 Markov block via ker B).

## Session 2b: SELECT-order adversarial search (coordinator request)
- Task: first-found adjacent runs at SELECT's order (totally proper order, Perron rule, lambda_+ sign test;
  selected_order() in selected_search.py), only NO inputs passing SELECT matter. Reading selected_search.py,
  adj_selected.py.
- Read selected_search.py (selected_order(B) -> order or reason), adj_selected.py, kerB_test.py; mutation_acyclic
  has decide(B), bbh_mutation_cyclic, vortex_filter, subquiver_filter, combinatorial_yes. Plan: sel_hunt.py with
  families: random; planted mutation-cyclic triangle (a,b,c) with a,b,c>=2, a^2+b^2+c^2-abc<=4 (whole quiver is
  then NO automatically); decide()-verified NO that are vortex-free / subquiver-filter-free; ranks 4-8; s = alg,
  1.12, 0.77 + near-bad s (rationals near pair-special s* of start pairs). First: SELECT pass rates.
- Found: Fomin-Neville pair Q = from_upper((1,2,-2,0,-2,2)) (NO), Q' = from_upper((-1,2,0,0,-2,-2)) (YES)
  (mutation_acyclic_float selftest); forkless 4-vertex pair B1, B2 in src/e13_forkless.py (complete,
  vortex-free, totally proper). vortex_filter / subquiver_filter in mutation_acyclic. SELECT probe: planted
  BBH triangles pass SELECT in ~5% (n=4), ~1-2% (n=5,6); fast (0.1 s / 60). Testing decide() speed next.
- decide() is instant at n<=5. FN Q passes SELECT (order (3,0,1,2)), is NO via a BBH triangle; FN Q' YES;
  forkless B1/B2 NO but SELECT 'type none'. Random n=5 passing SELECT: 137 YES, 22 hard NO, 14 filtered NO.
- Writing termination/sel_hunt.py (families rand / mcyc / fnwalk / plant (hard-NO core inside larger
  random quiver, n 6-8)); robust eigen data via mpmath eig; s = alg, 1.12, 0.77 + near-bad s.
- sel_hunt.py works (mcyc n=5 test: 5 NO inputs pass SELECT out of 300, all stall <= 12). Launching batch ->
  termination/ffh/sel_*.log: rand n4-8, mcyc n4-8, fnwalk n4-5, plant n6-8.
- sel_hunt first batch: StopIteration crashes in eigen() (eigenvector entries all below tolerance) and small
  erratic DIFF suspects (5 vs 6 steps etc.) -> likely non-generic psi (roots in V). Fix: try/except in eigen;
  for suspects compute exact V and classify (generic / non-generic / unknown). Killing and relaunching.
- MISTAKE: my kill loop grepped "[s]el_hunt" and also matched my own shell (its command line contained the
  word) -> killed my shell before the edit ran. Hunts did stop. From now on: store launch PIDs in a file.
- Relaunched SELECT batch (26 jobs, PIDs in ffh/sel_pids.txt). fnwalk n=4 test (300): 180 NO inputs at SELECT's
  order (112 hard NO), 542 runs, all stall, max 23 steps; earlier erratic suspects disappeared after making the
  eigenvector normalization threshold relative (they were an artifact of my eigen routine).
- Added family kerB (Markov triangle on 3 random vertices, other vertices with zero row-sum on the triangle, so
  e_i+e_j+e_k in ker B) at SELECT's order; launched n = 5..8.
- SELECT on known examples: U1 YES -> (2,0,1,3) (topological); U_a YES -> (3,2,1,0); U2 NO 'type none';
  U_m NO -> SELECT PASSES with order (1,0,3,2,4)!; U_c, U_6 'type none'. Running first-found on B_m at (1,0,3,2,4).
- B_m (D's quiver, NO) at SELECT's order (1,0,3,2,4): first-found stalls after 2-21 steps at alg/28/25/77/100/
  2/1/2/1.37/1.61, identical at dps 60/120/240 (the triangle is not contiguous at the front there). So SELECT's
  order rescues D: the user's program returns NO (correct) on B_m at SELECT's order.
- !!! SELECT batch: kerB family at SELECT's order (n=6,7,8) gives MANY precision-dependent first-found runs at
  alg s, 1.12, 0.77 with genericity 'generic' (dim V = 1 or 2, no root in V) -> likely D-type infinite runs at
  SELECT's order for NO inputs. Also mcyc n=6 w3 B=[[0,2,0,-3,-2,3],[-2,0,-3,-3,-1,0],[0,3,0,0,-3,2],[3,3,0,0,3,-3],
  [2,1,3,-3,0,-2],[-3,0,-2,3,2,0]] order [3,4,0,2,1,5] at alg s: timeout 6000 at dps 60/120/240, V = 0 (!).
  Investigating the V=0 one first.
- mcyc V=0 timeout = alpha=2 affine translation at (2,3), gap ~2e-5 per step (finite, ~10^5 steps). Not a
  counterexample. Now the kerB SELECT suspects.
- Lemma for SELECT examples: if the front block (positions 0-2) is Markov with alternating vector beta' in ker B,
  then chi(beta', gamma_j) = chi(gamma_j, beta') = 0 for all later j (beta' in ker B makes chi symmetric against
  it; upper-triangularity kills chi(gamma_j, beta')). So Thm 9.3's proof applies from any such state t0 (with (V)
  and chain for the current outside vectors). Tracing kerB SELECT suspect #1 (order [4,0,1,2,5,3]).

## Session 2c (resumed after usage-limit pause)
- State: kerB SELECT suspect #1 B=[[0,2,1,-1,-1,0],[-2,0,0,0,-2,0],[-1,0,0,-2,0,2],[1,0,2,0,2,-2],[1,2,0,-2,0,2],
  [0,0,-2,2,-2,0]], SELECT order [4,0,1,2,5,3], U = [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],
  [0,0,0,0,1,-2],[0,0,0,0,0,1]]: K=0 Markov block at the BACK (positions 3-5, beta = e3+e4+e5 in ker B), prefix
  0-2 never moves (311/572/1448 steps at dps 60/120/240). Danger: prefix-block pairs, e.g. (1,3) is always
  wiggle-adjacent (2 does not precede the block since U_2j = 0), admissible sigma^-1 iff G13>0 and
  G13*h3 < 2 h1. Measuring margins numerically. Checking background jobs first.
- SELECT batch results (27 of 30 jobs done): only the kerB family produces precision-dependent runs at SELECT's
  order (n=6: 71 NO inputs passed SELECT, 131 DIFF runs; n=7: 22 inputs, 50 DIFF; n=8: 4 inputs, 8 DIFF; n=5: 0
  passed). rand/mcyc/plant/fnwalk: ~30000 NO inputs at SELECT's order, ~95000 runs, all stall/obtuse
  precision-independently (except finite alpha=2 translations and 3 fnwalk artifacts with ~10^8 entries).
- Next: scan kerB suspects for ones whose K=0 Markov block sits at positions 0-2 of SELECT's order and satisfies
  (V)+(chain) -> Theorem 9.3 certifies directly.
- sel_scan: 72 distinct kerB suspects at SELECT's order; K=0 Markov block (alternating vector in ker B) sits at
  positions 3-5 (28), 2-4 (10), 4-6 (4), 1-3 not in ker B + 2-4 (1); 29 have NO contiguous Markov block at the
  start. NONE at the front -> Thm 9.3 not directly applicable. Prefix-block pairs: phi_a(beta) = 0 automatically
  (beta in ker B), but sigma^-1 moving a prefix vector is admissible iff G_ab h_b < 2 h_a (G_ab > 0, wiggle-adj).
  Measuring the margins min G_ab h_b / (2 h_a) over candidate prefix-block pairs along long runs (dps 400).
- sel_margin on suspect #1 (dps 400, 2500 block moves): NO pair examined before the chosen move is ever a
  candidate (G>0 and wiggle-adjacent). Structure: phi_2 = 0 on the block; everything else is blocked iff
  G13 != 0, and (1,3) itself is a non-candidate iff G13 < 0. Proving G13 < 0 forever needs sign control of
  phi_1(g)psi(g) along the Euclid run (not obvious). Looking instead for a suspect whose prefix is chi-orthogonal
  to the block (U_ab = 0 for all prefix a, block b): then prefix-block pairs are never candidates and the rest is
  a finite check + Thm 9.3's chain argument.
- KEY STRUCTURE (proved by hand): in the continuing K=0 Euclid pattern, write w_i = (P_i, Q_i) with P = psi(g_i),
  Q = phi_a(g_i) for a prefix functional phi_a (phi_a(beta)=0 automatically). Then w_M = w_L + w_R, sgn P_L and
  sgn P_R are constant (opposite), and each step is w_L <- w_L + w_R or w_R <- w_L + w_R (the far point is always an
  outer slot). So integer Q_L, Q_R that are once same-signed and nonzero stay so forever, |Q| nondecreasing. Then
  G_{a,L} = eps_a sgn(P_L) Q_L has constant sign. Certificate plan for suspect #1: interval replay until
  Q^{(1)}_L, Q^{(1)}_R are same-signed with G13 < 0; then G13 < 0 forever => (1,3) never a candidate and 1 < 3
  blocks (0,3),(0,4),(0,5),(1,4),(1,5); phi_2 = 0; prefix pairs fixed and inadmissible.
- selm (margins at dps 300, 1500 steps, alg s) over all 72 kerB SELECT suspects: ~60 reach the 1500-step cap with
  heights down to 1e-20..1e-135 (precision-limited) and NO candidate pair is ever examined before the chosen block
  move ("candidates-before {}"), except S68 (candidates (2,3),(3,4) with ratios 2.07/1.61 > 1, inadmissible) and a
  few short runs (S20, S41, S43, S44, S49, S53, S55: 7-16 steps).
- Writing certificate tail_block(): interval replay of the transient until (iii) every prefix functional phi_a
  has Q_L, Q_R same-signed nonzero (or phi_a = 0 on the block), (iv) every wiggle-adjacent prefix-block pair has
  G <= 0 forever (G_aL = sigma Q_L, G_aR = -sigma Q_R fixed signs; G_aM alternating so (a,M) must be blocked),
  (v) prefix pairs inadmissible; then induction gives an infinite run. Target: suspect #1 = S65 (block at the back).
- CERTIFIED (certify_select.py, ALL SELECT CHECKS PASSED): B1 = [[0,2,1,-1,-1,0],[-2,0,0,0,-2,0],[-1,0,0,-2,0,2],
  [1,0,2,0,2,-2],[1,2,0,-2,0,2],[0,0,-2,2,-2,0]] is NO (BBH Markov triangle on (2,3,5); decide NO), SELECT passes
  with order [4,0,1,2,5,3]; at s = 2^(1/14) and 28/25 the first-found run has a 4-step transient, then the tail
  K=0 Markov block (beta = e3+e4+e5 in ker B, V ∩ block = Q beta, dim V = 2, no root in V) runs forever; prefix
  data Q = {0:(2,2), 1:(-3,-2), 2:(0,0)}, sigma = 1: G_13 < 0 forever, other prefix-block pairs blocked via 1<3.
  Next: try tail_block on the other back-block suspects to show it is not a one-off.
- certify_select_batch.py: 13 of the 72 kerB SELECT suspects CERTIFIED at s_alg by Thm 10.1 (all rank 6);
  the rest fail certificate limitations (24 block not at end / V∩span not a line at the end slot, 20 complex
  spectrum (spectral() needs real roots), 8 A|V indefinite, 7 transient includes a non-tail move). Log:
  termination/ffh/certify_select_batch.log. Now tallying sel_hunt coverage for §10.
- SELECT coverage (finished jobs): 32520 NO inputs passing SELECT, 100444 runs; precision-dependent runs ONLY in
  the kerB family (n=6: 71 inputs/131 DIFF; n=7: 22/50; n=8: 4/8; n=5: none passed SELECT). Killed (from PID
  file) the 3 unfinished jobs: rand n5 w2, fnwalk n4 (mutation walks reached entries ~10^8: 3 artifact suspects
  with 'A|V indefinite'), plant n8. Writing TERMINATION.md §10.
- TERMINATION.md §10 written (search table, Lemma 10.0, Theorem 10.1 tail block, counterexample E, 13 certified
  instances, structural observations, repair idea); summary + §6 + §8 updated. All three certificate scripts
  re-run: ALL PASSED. DONE with the SELECT task.
