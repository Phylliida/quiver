# Forks moonshot — NOTES (running journal)

## 2026-11-11 start
Task: (a) literature on Warkentin forks / Ervin pre-forks / Fomin-Neville long cycles;
(b) unforking via point of return decreases weight; (c) forkless part of mutation-acyclic classes;
(d) assess "unfork then decide" algorithm.
Plan: read tools/README, journal (fork/Warkentin/Ervin), qm.py fork tests; fetch arXiv sources.

## 2026-11-12 resume (second start)
Read: descent/REPORT.md (Thm H' depth potential, Thm L lower bound (2,k,k+2), acc. descent), classes/REPORT.md
(one descent suffices, R1/R2 NO rules, SIGNPASS, iteration F), window/NOTES.md (G(sigma) exact certifying set).
Journal: fork def in qm.fork_points (abundant, r not source/sink, b_ji > b_ir, b_rj for i->r->j, Q^-(r), Q^+(r) acyclic);
fork lemma verified on 1889 random forks; HUMP example for h = sum|b| (E4, journal l.105-120);
non-fork census (E6-E8): large non-forks = small core (entries<=2) + large rows; Markov+1 has infinite forkless part.
Ervin: no upper bound on pre-forkless part for n=4 (journal l.335).
Plan:
 1. Literature: fetch arXiv sources into lit/<id>/ (Ervin papers, FN long cycles 2304.11505, Warkentin thesis PDF).
 2. Code: code/fk.py (mutation, fork test, unfork descent, forkless BFS with caps), using qm conventions.
 3. (b) prove/test unforking: weight decrease at point of return.
 4. (c) forkless parts of mutation-acyclic classes: rank 3 exact (BBH/Markov), rank 4,5 families.
 5. (d) algorithm assessment + comparison with Rust binary.

## (a) Literature — pinned statements (sources in lit/; thesis text lit/warkentin/thesis.txt from d-nb.info/1214302807/34)
Warkentin, "Exchange Graphs via Quiver Mutation", Diss. TU Chemnitz, 8 Jan 2014 (checked in the PDF):
- Def 2.1 fork: abundant, not acyclic, vertex r with (F1) q_ji > q_ir, q_rj for i in Q^-(r), j in Q^+(r); (F2) Q^-(r), Q^+(r) acyclic.
- Lemma 2.3: (a) Q-{r} acyclic; (b) Q-Q^-(r), Q-Q^+(r) acyclic; (c) every 3-cycle is i->r->j->i with q_ji > q_ir,q_rj;
  (d) every vertex has in- and out-neighbours; (e) por unique.  Lemma 2.4: full subquivers are abundant acyclic or forks with same r.
- Lemma 2.5: Q fork & k != r, or Q abundant acyclic & k not source/sink => mu_k Q is a fork with por k and more arrows.
  The PROOF shows more: |q_ij| does not decrease for ANY pair (entrywise monotone).  [used below]
- Lemma 2.7 (mu_k Q not iso mu_k' Q), Lemma 2.8 Tree Lemma (component of Gamma - {Q, mu_r Q} containing Q is the complete (n-1)-ary tree).
- Thm 3.2: connected quiver mutation-infinite <=> mutation-equivalent to a fork. Prop 3.4 (|q_ij|>2 & Q-{k} connected => k^-mutation-eq to fork),
  Def 3.7 pre-fork, Lemmas 3.5-3.9, Cor 3.10: such a fork is found with <= n^3/3 mutations.
- Cor 4.3 (bridge), Cor 4.4: fork with q_ir q_rj - q_ji > q_ir, q_rj for all i,j => exchange graph is an n-regular tree.
- Cor 4.5: forkless part is convex (any reduced path between non-forks stays in it) and determines Gamma.
- Thm 5.1: distance to a fork <= D(n) (~ n^3/3 + const); Prop 5.2 (random walk leaves forkless part a.s.); Prop 5.4 (ratio non-forks/forks -> 0).
- Thm 9.4: exchange graph of an abundant acyclic quiver is an n-regular tree (forkless part = the line of canonical transjectives).
- Thm 10.1 (mutation-cyclic rank 3: tree), Thm 10.3 (mutation-acyclic rank 3: ten graphs; forkless part = periodic strip, Figs 10.1-10.5).
Ervin, "New hereditary and mutation-invariant properties arising from forks", arXiv 2306.07502 (EJC 31(1) P1.16, 2024):
- Lemma 2.? (lem-abundant-acyclic-count): labelled mutation class of an abundant acyclic quiver has exactly n non-forks (source-mutation n-cycle).
- Thm 1.1/3.? (thm-forkless-quiver): finite forkless part is hereditary; #non-forks of Q' <= max(M, m).  Cor: disconnected full subquiver of
  finite-forkless Q is mutation-finite.  Thm (pre-forkless analogue) bound max(M, 10m-20).
- Text after Cor disconnected: no upper bound on finite forkless parts for n=4 (14-element example from FN), and the mutation-acyclic quiver
  i =2=> j =2=> k =2=> l has an INFINITE forkless part.  (3,4,5)-cycle: 0 non-forks (Warkentin Cor 4.4).
Ervin-Neville, "Mutation cycles from reddening sequences", arXiv 2504.06573: Def forks (equivalent form: Q-{r} acyclic), Lemma
  (lem:reddening forkless part): reduced reddening sequences of a non-fork never pass through forks; Thm (finiteKeys) = Ervin [MR4695532] Cor 5.3.
Fomin-Neville, "Long mutation cycles", arXiv 2304.11505: large weights (= abundant), descents of 3-vertex quivers (Lemma 3VertexUniqueDescents),
  vortex, global descent; Lemma StrictAscents / Cor weak-propagates / Prop weak-is-exit = loose counterparts of Warkentin 2.5, 2.8, 3.5
  (their remark). Lemma 3VertexAcyclicAscents-1: rank-3 large-weight acyclic class = 3 binary trees on a 3-cycle of acyclic quivers.
Ervin-Jackson-Lee-Nguyen arXiv 2410.08510: c-vectors along fork-preserving sequences (quadratic equations, admissible GIMs).
Nothing found bounding the size of finite forkless parts (Ervin: no upper bound for n = 4) or bounding distance from a non-fork to acyclic.

## Progress 2026-11-12 (b) and first (c) experiments
- code/fk.py (library: mutate, fork test = Warkentin Def 2.1, unfork chain, forkless BFS), code/t1_unfork.py.
- (b) PROVED (from Warkentin Lemma 2.5 proof + Tree Lemma): unforking chain is entrywise monotone except the LAST step, each
  fork->fork step drops W by >= 2|Q^-(k)||Q^+(k)| >= 2(n-2); length t <= 1 + (W(F)-n(n-1))/(2(n-2)). FALSE in general that mu_r
  decreases W: (3,4,5)-cycle (center: (3,-5,4) -> (-3,7,-4), W 12 -> 14) and last step into forkless part: q=(-3,3,10,-8,-11,2)
  (fork, por 0, W=37) -> (3,-3,-10,1,19,2) non-fork, W=38.
- T1 COMPUTED (t1_unfork.py 3000 1): 12000 random forks n=3..6: 0 violations of entrywise monotonicity / drop bound / length bound.
- E1 COMPUTED rank 3 (out/e1_n3_R6.jsonl, 294 connected acyclic seeds, entries <= 6, cap 180): all forkless parts finite, sizes
  in {3,4,10,12,14,36}, every non-fork within distance 1 of an acyclic quiver.
- E1 rank 4 entries<=2 (out/e1_n4_R2.jsonl): 389/401 classes exceed cap 20 with ~linear growth of #non-forks in cap => infinite
  forkless parts typical; finite ones: sizes 4, 50, 54, 120, 144.
- E2 (code/e2_humps.py, out/e2_n4_R2.jsonl, cap 30): humps for W in 153/401 classes (max excess 3), for lex-sorted 102/401,
  for M = max|b|: NO humps (pass = M(X) whenever exact), although plateau local minima are common.
  => CONJECTURE "no M-humps in forkless parts of mutation-acyclic classes" -- testing next at R=3 and rank 5.
- PROVED (triangle lemma): cyclic triangle i->r->j->i, weights a=b_ir, b=b_rj, c=b_ji >= 2 with c > max(a,b) and C = a^2+b^2+c^2-abc > 4
  => |ab - c| < c (and ab - c < max(a,b) when c <= ab). Proof: roots c_pm = (ab +- sqrt((a^2-4)(b^2-4)))/2 of C=4, c_- <= max(a,b) <= ab/2 <= c_+.
  => in a mutation-acyclic class (all triangles mutation-acyclic by BMR/Warkentin heredity + BBH) EVERY unforking step, incl. the last,
  is entrywise non-increasing.  Brute force check a,b<150, c<400: 0 failures.  The two W-increase examples above are NO instances (Rust).
- R=3 rank 4 (out/e2_n4_R3.jsonl, 2666 classes, cap 30): W-humps in 558 classes (excess <= 3), M-humps: 0.
- code/fdecide.py: "unfork + BFS in forkless sublevel {M <= M(root)}" decider; YES certified by path, NO proved for bad triangle /
  center, else NO* (conditional on Conjecture MH).  cmp_tests.py: agrees with all stored answers: selftest 49, r4b2 266, r4b3 100,
  cases_r5 20 (Rust truth in data/cases_r5_truth.jsonl; Rust needs up to 45 s on these, comb < 10 ms).  NO answers: 72 proved, 139 NO*.
- E3 (e3_mh.py): 540 random-walk YES inputs (n=4..6) + 405 forkless-walk YES inputs: 0 NO* (no MH counterexample).
- E4 (e4_families.py): affine translation families K2+1, K2+2, A2t+1, A2t+1b, A3t+1, K3+1, K3+2 for k<=64: all YES, BFS visits
  2..35k quivers (roughly linear in M for parabolic families; tiny for K3 families with M ~ 1e26).
