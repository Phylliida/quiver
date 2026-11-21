# Evasion search journal

2026-11-20. Task: find a non-terminating first-found run (user's descend_adjacent, algebraic s) that the
rank-1-triple detector (Gram entries ±2, product +8 among three current vectors), optionally + R1, does
NOT catch; or gather structured evidence that none exists. Output: EVASION.md. Scripts: evasion/.

## Log

- [start] Read is_mutation_acyclic_adj.sage, TERMINATION-PROOF.md (all), TERMINATION.md §0-2, §9-10,
  robust_beacon.py, ff.py, sel_hunt.py head. Next: read termination-journal tail, tt.py, user_v2_sim
  companion, certify_select.py, dtype_search.py to reuse infrastructure.
- Env: 64 cores, numpy broken, no sage, mpmath (python backend), sympy 1.14. Plan: fast simulator on
  (S = A-Gram of current state, h = heights) using EXACT integers with a fixed-point beacon
  psi~ = round(psi*10^D) (D = 60/120/240): moves are linear, so S and h update exactly; ties treated as
  inadmissible below relative 10^(-2D/3) (as ff.py). Detector recorded (first firing step) but run NOT
  stopped, so we can classify loops as caught/evading. Also flag zero heights (non-generic) and R1.
- Theory notes (mine): semidefinite Z-lattice with heights -> 0 needs psi(M) dense, and psi kills
  (1-c_M)M (rank r = rk A|M) => corank(A|M) >= 2. r = 1 is the Markov/rank-1 case (detector). r >= 2:
  M/R a pos-def root lattice; A1+A1 splits into two chi-orthogonal Kronecker pairs (dead: ties). First
  real target: A2-type corank-2 block (k=4, r=2), tubular (2,2,2,2) (k=6, r=4) etc. ker-B planting at the
  front needs (1-c_M)M in ker B_M = ker(c_M+1) => c_M^2 = 1 (Coxeter of block an involution).
  Next: write evasion/core.py and validate on D, E.
- Wrote evasion/core.py; validating on U_m (D), U1, U2, E's U.
- core.py validated: U1 stall/1, U2 stall/12 (alg) & 11 (28/25) as in T§9; U_m and E precision-dependent with triple at step 0. Next: enumerate semidefinite corank-2 unitriangular blocks G (k=4,5,6) with r>=2, and check c_G^2=1 (needed for ker-B planting).
- sdblocks k=4: 20 sign-classes of PSD corank-2 rank-2 unitriangular G (entries |.|<=2); the only c_G
  involutions are Markov + isolated vertex (contain a rank-1 triple). So pure ker-B planting of an A2-type
  block is impossible. KEY OBSERVATION (proved): P = Im(1-c_G) is always c_G-invariant, and if every
  outside column X[:,j] = U[0:k, j] (j >= k) is standard-orthogonal to P (equivalently X[:,j] = G^T delta_j
  with delta_j in rad A_G), then c p = c_G p for p in P, so P is c-invariant with root-of-unity
  eigenvalues => P subset V for every U of this shape. (ker-B is the special case c_G = -1 on P.)
  So ANY semidefinite block can be planted. Next: isolated-block experiments (first-found on the block
  alone, psi vanishing on P, generic otherwise) for the k=4 classes.
- k=4 classes: 20 (A1+A1 Kronecker-pair type: 3; A2-type with initial triple: 8; A2-type triple-free: 9). Note: annihilator of P is {chi(delta,.) : delta in rad}. Running isolated-block first-found with psi = chi(delta,.), delta = d1 + t d2, t random irrational, ladder 60/120/240.
- iso_block k=4 (11 classes x 40 random delta): A2-type blocks STALL (33-40/40 per class) on exact ties:
  pairs with A = 2 and equal heights, i.e. x - y in P cap R. Long runs only where a rank-1 triple formed
  (detector fires at step 1-3) and/or a zero-height root appeared (root in P => in V, non-generic).
  Diagnosis: c_G has a unipotent Jordan block at 1 (affine-like), so P cap R != 0 => ties. Good blocks need
  c_G PERIODIC (semisimple), like Markov (c^2 = 1) or tubular types. Next: enumerate k=5,6 blocks via
  root-lattice tuples (A_ij = (v_i,v_j), v_i roots of L, rank L = r, corank k-r >= 2), keep c_G periodic,
  no e_i in P, no initial triple.
- sdenum: k=4 A2: 3 periodic (c^3=1) triple-free classes = exactly the iso_block "long-run" classes, but
  their runs produce exact zero heights (P contains block real roots -> non-generic in a planted U) and
  rank-1 triples. k=5: only L = A3 gives good classes (39, all c^4 = 1, PR = 0); A2+A1, A1^3, A2: none.
  Next: filter good classes by "P contains no real root" (norm-2 vectors of P, mod-2 orbit test), then
  iso_block on survivors.
- proot on k=5 A3 good classes: P cap Z^5 is an A3 lattice whose 6 roots all pass the mod-2 root test
  (likely real roots => planted U non-generic). Markov is special: all A entries even => mod-2 orbit is
  {e_i}, W = (1,1,1) mod 2 not a root. Even blocks in general = A1^r classes => Kronecker pairs (dead)
  or rank-1 triples. Launching k=6 enumeration (L = D4, A4, A3+A1, A2+A2, A2+A1+A1, A1^4; and r=3 corank 3:
  A3, A2+A1) in background, logs evasion/sdenum_6_*.log.
- k=6 enumeration (partial): good (periodic, triple-free, no e_i in P) classes only for irreducible L with
  k = r+2: A4 (period 5 = h(A4)), D4 (period 6 = h(D4), maybe 2); reducible L: none. Pattern: c acts on
  M/R as a Coxeter element of L ("L^(1,1)" elliptic). Next: proot on A4/D4 classes when done. Meanwhile
  write evasion/hunt.py: broad random hunt (families rand/sig/walk) recording detector status for every
  long run, V-dimension class; launch in background.
- Launched 24 hunt.py jobs (families rand/sig/walk/even/lor3, n=4..8), logs evasion/logs/hunt_*.log, PIDs in evasion/logs/pids.txt.
- k=6 D4: 539 good classes (per 2: 40, per 4: 61, per 6: 438); A4: 404 (per 5). proot on D4 per-2 (tubular (2,2,2,2) type): P cap Z^6 has NO norm-2 vectors (box-3 search) => no real root in P. Running iso_block on the 40 per-2 classes (20 random delta each, cap 3000).
- !!! iso_block on all 40 D4 period-2 (tubular (2,2,2,2)-type) classes: 800/800 runs precision-dependent (DIFF) or CAP, and NO rank-1 triple ever ('notri'). Inspecting details (zero flags, R1, move pattern).
- Details: e.g. squid class [-2,-1,-1,-1,-1,1,1,1,1,0,...] (Kronecker pair + 4 arms = tubular (2,2,2,2)
  canonical shape): stall/1067 (D60), stall/2173 (D120), cap (D240); zero flag at ~60% of the run =>
  heights -> 0 geometrically, Z = whole block, NO triple, R1 never. Mechanism candidate "T": tubular
  K=0 block. For period 2, c = -1 on P => P subset ker B (ker-B plantable!). rank B <= n-4.
  Next: plant_sd.py: U = [[G, X],[0, Y]], X[:,j] = G^T delta_j (delta_j in rad), random Y; check rho,
  V cap M = P, run user's first-found at alg s on full U.
- plant_sd first try (squid, n=8, W=2, 12 trials): 10 eigen ties/complex, 1 run left the block and formed
  a triple. Outside entries G_aj = chi(delta_j, gamma_a) are radical functionals => grow unboundedly
  along the run; outside sigma moves (moving e_j, pivot gamma_a) admissible iff G_aj h_a < 2 h_j, product
  O(1) => real danger. Adding particle tracking to core.run (last step an outside particle moved), then
  mass planting over all 40 per-2 classes, n=8..10.
- Launched plant_sd over 40 per-2 classes x n=8,9,10 (150 trials each, W=2), logs evasion/logs/plant/.
- !!! plant_sd early results: many full-U runs at alg s precision-dependent; several with NO triple at any
  precision ('notri'), and outside particles moving only at the very end of the D60/D120 runs (precision
  exhaustion), none within 3000 steps at D240. E.g. n=9 U with block = reversed squid (arms 0,1,2,5,
  Kronecker (3,4)). Fixing vdata (polyroots fails on (x+1)^4 factors -> use eig), adding first_out.
- CANDIDATE U9 (n=9): U9 = [[1,0,0,-1,-1,0,0,-2,-1],[0,1,0,-1,-1,0,0,-2,-1],[0,0,1,-1,-1,0,0,-2,-1],
  [0,0,0,1,2,-1,1,4,2],[0,0,0,0,1,-1,1,0,0],[0,0,0,0,0,1,0,2,1],[0,0,0,0,0,0,1,2,-2],[0,0,0,0,0,0,0,1,1],
  [0,0,0,0,0,0,0,0,1]]. chi_c = (x+1)^5 (x^4-13x^3+36x^2-13x+1), rho ~ 9.26 real dominant, dim V = dim ker B
  = 5, A|V pos def. alg s: 1148/2296/5292 steps at D60/120/240, first outside move at 1141/2287/5283 (after
  heights hit precision), no triple, no R1, at any precision. Next: D480, other s, SELECT, decide().
- U9 at s = 28/25, 77/100, 137/100, 2, 1/2: all precision-limited the same way (outside moves only in the
  last ~10 steps), no triple. B9 = U9^T - U9 is NO (vortex filter, decide NO) but SELECT says 'Lambda
  empty' (pipeline would not run the descent). Observation: P = ker B_II (period 2), so the B-level
  condition is: outside rows restricted to I lie in rowspace(B_II) (rank 2). Next: trace U9's run to
  understand the block dynamics (for a proof), then SELECT-oriented planting search.
- U9 trace: arms (positions 0,1,2,5) have identical heights (arm differences lie in P); dynamics = long
  alpha=2 Kronecker translations interleaved with arm moves incl. wiggled pairs (0,4),(0,3),(1,5),(2,4):
  a 2D Euclid-type algorithm on r(gamma) = (chi(d1,gamma), chi(d2,gamma)) in Z^2.
- PROOF IDEAS: (1) In a PSD block with psi killing exactly P (P cap R = 0), every positive
  wiggle-adjacent pair has an admissible move (alpha=1: one of h_a<2h_b, h_b<2h_a holds; alpha=2: tie
  would need gamma_a - gamma_b in R cap P = 0). So the block stalls iff it reaches a state with no positive
  wiggle-adjacent pair. (2) chi(v,w) = chi(v_P,w_P) + chi(v_R,w_R) and chi on R is skew, so the 2x2 minors
  det[r_a, r_b] are determined by the labels (classes mod R) + order => the state mod GL(r(M)) ranges over
  a FINITE set of label configurations => renormalization (Gauss-map) certificate is possible: finite graph
  of (config, slope cell) with GL2(Z) Mobius transitions; check no stall cell contains irrationals.
  Next: measure outside-pair candidacy/margins along U9's run; count distinct configurations.
- outside_margin on U9 (D240, 3000 steps): NO block-outside pair is ever a candidate (G>0 & wiggle-adjacent) before the chosen move. Next: count distinct block configurations (block Gram + r-minors) along long runs (feasibility of a renormalization BFS certificate).
- configs.py on U9 (D240, 4500 steps): only 31 distinct block configurations (block Gram + r-minors), all
  seen by step 218, then cycled. Confirms the finite-renormalization picture => certificate plan:
  (a) BFS over configs x slope-cells (exact rational arithmetic) proving the isolated block never stalls
  and never contains 3 vectors in one class (= rank-1 triple) for ANY irrational slope; (b) exact V cap M
  = P (=> slope irrational at alg s); (c) block-outside non-interference: |G_aj| <= 2 only on a finite
  set F_j of r-values with height >= m_j > 0, so after heights < m (interval replay) no outside triple;
  candidacy of (a,j) needs sign control (investigating). Looking at sign patterns of G_aj in U9.
- U9 sign data: positive wiggle-adjacent block-outside pairs DO occur ((5,6) most of the time, also
  (2..5,6),(2..5,7)), but the block always has an admissible move with smaller first index, so first-found
  never reaches them. Protection is by lexicographic order. Design for provability: a SINGLE outside
  vertex j0 attached to the block (other outside columns zero on the block => G_aj = 0 forever, never
  candidates). Trying the minimal case n = 7: U = [[G, G^T delta],[0,1]] for all 40 per-2 classes.
- n7scan: all n=7 single-attachment plantings are non-generic (zero heights at step 0: V cap M > P forced). Next: n=8,9 with ONE attaching vertex j0=6 and pendant vertices attached only to j0 / each other.
- n8scan (single attachment j0 + pendants): all runs non-generic (exact zero heights early): with all
  attachments through ONE radical direction delta_0, psi|M is proportional to chi(delta_0,.) (rational)
  => V cap M > P. So >= 2 independent attaching radical directions are REQUIRED (as in U9). Then
  psi|M = x phi_6 + y phi_7 (irrational x/y): block heights are an irrational combination of the two
  outside Gram entries; positive outside entries are forced, so protection must come from lexicographic
  order (first block candidate precedes). Next: which quivers B_G underlie the 40 per-2 classes
  (acyclic? isomorphism types), for the SELECT question.
- The 40 per-2 classes come from ~34 distinct 6-vertex quivers B_G, ALL mutation-acyclic (decide YES; the
  squid is acyclic). The tubular PSD form arises only for non-topological orders. P = ker B_II is
  order-independent, so B-level planting (outside rows on I in rowspace(B_II)) makes P subset ker B at
  EVERY order. Writing select_plant.py: B-level planting + random relabel, keep NO + SELECT-passing,
  run first-found at SELECT's order at alg s.
- Launched 12 select_plant.py jobs (n=8,9,10; W=2,3; C=1,2), logs evasion/logs/selplant_*.log.
- THEORY (proved, for the certificate): chi = A/2 on P (c = -1 there, chi(y,cx) = -chi(x,y)), chi skew (=: omega)
  on R, cross terms 0. Hence omega(gamma_a^R, gamma_b^R) = S_ab/2 (a<b): the 2x6 matrix R of r-vectors has
  Pluecker coordinates prop. to (S_ab)_{a<b}, columns generate the fixed lattice r(M) => (S,R) is determined
  by S up to SL(r(M)). In the isolated block with irrational slope: every candidate pair has an admissible
  move (alpha=1: one of h_a<2h_b, h_b<2h_a; alpha=2: tie needs gamma_a-gamma_b in R cap P = 0), so the
  first-found move is at the FIRST candidate pair, kind decided by sign<psi^, 2r_b - al r_a>. => BFS over
  S-configurations with all feasible sign branches (superset) certifies: no stall, no triple, for every
  irrational slope. Writing evasion/bfs_block.py.
- bfs_block on squid class: DONE, 58 configs reachable over ALL slopes/initial signs, 0 problems (no
  stall, no triple, no zero vector, admissible move in every branch).
- KEY THEOREM (tau-line model, proved by hand): write r_a = t_a w + h_a n (psi^.w = 0, psi^.n = 1),
  tau_a = t_a/h_a. Since S_ab = 2 det[r_a,r_b]/omega12 (a<b): S_ab = K h_a h_b (tau_a - tau_b), K != 0
  const. => S_ab = 0 iff tau_a = tau_b; a < b precede iff tau not constant on [a,b]; candidates = pairs
  across a single descent of the tau-sequence; NO candidate => tau monotone => block obtuse; obtuse is
  impossible (PSD Tits form => Dynkin/affine components => null roots satisfy chi(r,delta)=0 for r in R
  => R subset P_Q, contradicting P cap R = 0). OUTSIDE PROTECTION: G_aj = h_a (c_j.w)(tau_a - theta_j);
  if a < a_B (first block candidate index, in a strictly earlier tau-run), then a < e (last position of
  the descending run) with a prec e (tau_a < tau_e) and e prec j (tau_e != tau_{e+1}, so one of
  G_ej, G_{e+1,j} != 0) => (a,j) not wiggle-adjacent. Hence first-found ALWAYS takes a block move: the
  full-U run is infinite. Remaining for certification: exact algebra, BFS for block triples, R1 via
  K-linear "ratio line" check, outside triples via finite F_j + replay. Next: find the cleanest example
  (n=8, two attaching vertices).
- CANDIDATE U8 (n=8, squid block + 2 attaching vertices): [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],[0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]]
- U8: chi_c = (x+1)^4 (x^4-15x^3+32x^2-15x+1) (same quartic as E), rho ~ 12.54, V = ker B = P exactly
  (dim 4, supported on the block), A|V pos def; B8 NO (decide), SELECT 'type none'. Runs: alg/28/25/2/1/2
  precision-limited (e.g. 28/25: 2040/3446/7661 at D60/120/240, no outside move at all), no triple.
  Next: certification script (reuse certify_select.py spectral/interval machinery).
- Sanity-checking the tau-line identity S_ab = K h_a h_b (tau_a - tau_b) numerically along U8's run.
- tau identity verified numerically on U8 (K = -1, omega12 = 2; residual at working precision).
- (Orchestrator: do not read conversation logs/transcripts; complying - only project files.)
- Writing evasion/certify_tubular.py: Part 1 exact block structure (PSD corank 2, c_G^2 = I, P cap R = 0,
  omega12 != 0, Fincke-Pohst: no norm-2 vector in P), Part 2 planting/spectral/V (V cap block = P,
  outside e_j not in V), Part 3 BFS (no block triple), Part 4 interval replay (block-only moves, no triple,
  R1 decided-false) until all block heights < m (m from the finite sets F_j), Part 5 exact R1 exclusion
  (ratio line nu_j in K^2 has Q-independent coordinates).
- !!! certify_tubular.py on U8: ALL TUBULAR CHECKS PASSED. Part1 block hyps exact (R = <(-1,-1,0,0,0,0),
  (1,-1,1,1,1,1)>, P cap Z^6 Gram has no norm<=2 vectors); Part2 P in ker B, rho ~ 12.5438, V cap block = P,
  e_6, e_7 not in V; Part3 BFS 58 configs, 0 problems; Part4 interval replay 28 steps (alg s) / 21 steps
  (28/25) until all block heights < m (F_6: 19 pts, F_7: 22 pts); Part5 nu_6, nu_7 Q-independent, (e6,e7)
  R1 excluded. => U8 is a CERTIFIED detector-evading (triple + R1) infinite first-found run at the user's
  s = 2^(1/18) (Theorem T + checks). R3 would catch it. Next: check select_plant + hunt logs.
- select_plant: ~6000 NO inputs passed SELECT; flags = 37 short DIFF/notri runs (2-23 steps) + 14 DIFF/tri
  + 3 CAP/notri. CAP ones: finite alpha=2 translations (3118 / 5704 steps; one with gap 1.2e-4 ~ 31700+
  steps) - halt. DIFF/notri: the BEACON differs between precisions (w.x sign flips: 30.4 at dps 100/280,
  -112.9 at dps 160) => robust_beacon's absolute "first nonzero entry" threshold 10^(-dps/2) picks a noise
  entry when an eigenvector entry is exactly 0. Patching core.psi_float with a relative threshold and
  rechecking all flagged SELECT runs.
- recheck (fixed beacon) of all SELECT-order flags: 50 halt, 2 CAP = the known finite alpha=2 translations
  at s=28/25. => tubular planting at SELECT's order: no infinite run in ~6000 NO SELECT-passing inputs.
  Next: what block form does SELECT's order induce (PSD? tubular?) - structural reason.
- sel_blockform (4000 samples, n=8): at SELECT's order the induced form on the block is ALWAYS Lorentzian
  (5,1,0), never PSD (2191 SELECT-passing). SELECT orders the (mutation-acyclic) block quiver in its seed
  class => the tubular mechanism cannot appear for period-2 blocks planted this way. A SELECT-surviving
  variant would need a PSD/periodic block whose quiver is NOT mutation-acyclic. Checking the other
  periodic classes (D4 per 4/6, A4 per 5): decide() on B_G and real roots in P.
- Hunts mostly finished. Flags: mostly DIFF/tri/zero (non-generic), some CAP / DIFF without triple. Rechecking ALL hunt flags with the fixed beacon (recheck.py) -> logs/recheck_hunt.log.
- classq: D4 period-4 classes: 47 YES + 14 NO quivers, but ALL have norm-2 vectors in P passing the mod-2
  root test (=> planted U non-generic: a real root in V). (d4p6, a4p5 still running.)
- Next: s-scan spike analysis for V = 0 inputs (n = 4, 6, 8): grid of s, find step-count spikes, refine,
  classify the mechanism at the spike (|Z|, A-signature on Z, triple/pair) -> evasion/sscan.py.
- Launched sscan (V=0 spike analysis): n=4 (W=2,3,4), n=6 (W=2,3), n=8 (W=2); logs evasion/logs/sscan_*.log.
- classq done: d4p4 (47 YES/14 NO), d4p6 (345 YES/93 NO), a4p5 (380 YES/24 NO): ALL have norm-2 vectors in P
  passing the mod-2 root test. Only D4 period-2 blocks are clean, and their quivers are all YES.
  Next: iso_block on the 131 NO-quiver classes (period 4/5/6) to see whether they loop without triple
  and without zero heights (mod-2 test is only necessary for being a root).
- recheck_hunt done: 216 earlier flags are w.x=0 / tie inputs (user's code would assert), triple-caught 121, short non-generic DIFF/notri (zero heights, 5-10 steps) 4, CAP/notri 17 (precision-independent). Analyzing the 17 CAP/notri with a large cap and tail pattern.
- All 17 CAP/notri hunt survivors TERMINATE (stall, identical at D60/D120) after alpha=2 translations of 4549..27962 steps. => broad hunts: no detector-evading loop.
- isoNO (131 NO-quiver periodic classes, period 4/5/6, x6 deltas): triple-free precision-differing runs are
  all SHORT (6-19 steps) with exact zero heights at steps 1-4 (real roots in P are produced) - terminate;
  long runs all have triples. => no clean NO-quiver periodic k=6 block.
- Next: confirm with the detector that the prior kerB SELECT-order loops are all caught (sel_kerb.py,
  kerB generator from sel_hunt.py, n=6,7, fixed beacon).
- Sample of 40 plant_sd DIFF/CAP notri 'outmoved' runs re-run with first_out: 38/38 (2 now noeig) have outside moves only AFTER block heights fall below 10^(-D/3) (precision exhaustion); no triple. Writing EVASION.md draft.
- U8 at alg s: 1221/2652/5909/10071 steps at D60/120/240/480, outside never moves, no triple. EVASION.md draft written; updating numbers as jobs finish.
- certify_tubular on U9 (n=9): ALL TUBULAR CHECKS PASSED (second certified example).
- sel_kerb: 123 SELECT-passing kerB inputs (n=6,7), 181 non-halting runs, ALL contain a rank-1 triple. spike_post n=4: 84 spikes, all precision-independent alpha=2 translations.
- Testing larger tubular squids (3,3,3) k=8, (2,4,4) k=9, (2,3,6) k=10: PSD corank 2? period? P clean? isolated runs (squid_test.py).
- squid_test: tubular squids (3,3,3) k=8 period 3, (2,4,4) k=9 period 4, (2,3,6) k=10 period 6 (and (2,2,2,2)): all PSD corank 2, P has NO norm<=2 vectors (Fincke-Pohst), isolated runs 5/5 precision-dependent with no triple. => size-bounded R3 needs subsets up to >= 10.
- spike_post launched on snapshots of sscan n6/n8 logs (n4: 84/84 alpha2 translations). sscan n6_w3/n8_w2 slow.
- EVASION.md numbers updated (select_plant: 8944 NO SELECT-passing inputs, 17612 runs; plant_sd: 1587 notri precision-limited).
- Status before wrap-up: CERTIFIED evasion U8 (and U9) at the user's algebraic s for triple + R1;
  mechanism = tubular K=0 block (Theorem T, proved); R3 catches it; larger squids (k=8,9,10) loop
  numerically. SELECT order: no evasion (tubular family killed: induced block form Lorentzian; kerB
  loops all triple-caught). V=0: no evasion (4.1e5 generated hunts; s-scan spikes all finite alpha=2
  translations). Waiting for spike_post on n6/n8 snapshots, then final numbers + stop background jobs.
- Planting the (3,3,3) squid (k=8) into full U (n=10, two attachments) at alg s (squid_plant.py).
- U10 (n=10, (3,3,3) squid k=8 + 2 attachments): chi_c = (x^2+x+1)^3 (x^4-27x^3+88x^2-27x+1); V = P (dim 6)
  with ker B = 0 (!): the period-3 block's P lies in V via the Phi_3 factor, not via ker B. Steps
  1573/3327/6756 at D60/120/240, outside never moves, no triple. B10 NO (BBH Markov triangle subquiver).
- Stopped sscan jobs (PIDs 63880-63882) after: V=0 inputs scanned 3714 (n=4: 2750, n=6: 801, n=8: 163); spikes 540; post-processed so far 84+151+135+(n8 running): all precision-independent alpha=2 translations.
- spike_post totals: 84+151+135+115 = 485 spikes, all precision-independent alpha=2 translations. EVASION.md updated.
- DONE. EVASION.md final. Deliverables: certified evasion U8 (+ certified U9, numerical U10 with ker B = 0),
  Theorem T (tubular K=0 block, proof in EVASION.md §2), certificate evasion/certify_tubular.py, coverage
  tables (hunts 4.1e5 generated; sscan 3714 V=0 inputs; SELECT plantings 8944 NO inputs; kerB SELECT 123
  inputs all triple-caught). All background jobs finished or stopped.
