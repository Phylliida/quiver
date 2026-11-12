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

## 2026-11-12 third start (resume)
State: (a) mostly pinned (Ervin/FN numbers still marked '?'); (b) PROVED incl. triangle lemma; (c) MH tested rank 4 R<=3,
rank 5 R=1 (e2b_n5_R1: 21.4M nodes with exact pass, 0 M-humps; W-humps in 134/267 classes, excess <= 2); (d) fdecide prototype.
e5_macro.py / e6_compare.py written but never run.
Plan now:
 1. background: e5 (unfork macro-steps), e6 (comb vs Rust on rand/walk sets n=4..6), MH stress (n=6,7; rank 4 R=4), size scaling.
 2. pin Ervin / FN theorem numbers (compile or count in tex).
 3. proofs: rank-3 MH (PROVED sketch: non-fork cyclic triangle in mut-acyclic class has an edge of weight 1, mutate opposite max edge),
    abundant-acyclic classes (forkless part = n acyclic quivers => unfork alone decides), complexity under MH.
 4. report.

### Literature numbers re-checked in the arXiv PDFs (2026-11-12, text via pymupdf; PDFs in scratchpad only)
Ervin 2306.07502 (arXiv v of EJC paper): Lemma 2.6/2.7/2.8 = Warkentin Lemmas 2.4/2.5/2.8; Thm 2.9 = Warkentin Thm 3.2;
  Lemma 2.15 (abundant acyclic: exactly n non-forks, source-mutation n-cycle); Def 3.1 forkless part; Remark 3.2 (convex, unique);
  Cor 3.3; Thm 3.5 = Thm 1.1 (finite forkless part hereditary, #non-forks of Q' <= max{M,m}); Cor 3.6; Cor 3.7 (disconnected full
  subquiver of finite-forkless Q is mutation-finite); text after Cor 3.7: no upper bound for n=4 (14-element example j,l,i,k with
  10,1366,138,2,2,2), (3,4,5)-cycle has 0 forkless part, i=2=>j=2=>k=2=>l has INFINITE forkless part (alternate k,l).
  Pre-forks: Def 4.1 key; Cor 5.3 (key: pre-forkless part 4(n-2) if q_kk'=0, 10(n-2) if |q_kk'|=1); Thm 5.4 = Thm 1.2 (max{M,10m-20}).
FN 2304.11505: Def 2.18 large weights; Def 3.3 ascent/descent; Lemma 3.6 (cyclic large-weight triangle: <=1 descent, opposite the max;
  descent at r <=> 2c > ab); Lemma 3.7/3.8 (rank-3 acyclic classes); Def 6.2 vortex; Def 6.3 global descent; Remark 6.4 (large weights +
  vortex-free => global descent does not increase any weight); Lemma 6.5-6.8, Cor 6.9 (propagation + entrywise monotone), Def 6.10 exit,
  Lemma 6.11 (beyond an exit: complete (n-1)-ary tree), Prop 6.13, Lemma 6.14, Cor 6.15; Remark 6.1 (= loose counterparts of Warkentin
  Lemmas 2.5, 2.8, 3.5).
Ervin-Neville 2504.06573: Def 2.31 abundant, Def 2.32 fork (Q-{r} acyclic form), Def 2.33 pre-fork, Def 2.34 key, Remark 2.35;
  Lemma 3.8 (reduced reddening sequences of a non-fork avoid forks); Prop 3.9; Lemma 3.11.
Warkentin thesis: Remark 2.2 (mutation-acyclic => (F2) at every vertex; uses [BMR08, Cor 5.3] heredity); Lemma 2.3, 2.4, 2.5, 2.7,
  2.8 (Tree Lemma); Thm 3.2; Cor 3.10 (n^3/3); Cor 4.4, 4.5 (convexity); Thm 5.1; Thm 9.4; Thm 10.1, 10.3 (rank 3: ten graphs).

### New theory 2026-11-12 (to go in report)
- Triangle lemma <=> in a mutation-acyclic class every fork has FN global descent at its por (and is vortex-free), so (b) is FN
  Remark 6.4 + this observation.  Exact fork->fork drop: every pair i in In(r), j in Out(r) changes by >= 2 (Lemma 2.5 proof).
- Rank 3 PROVED complete: unfork; root acyclic -> YES; root abundant cyclic -> max not strict -> C <= 4 -> NO (BBH);
  root cyclic with a weight 1, weights (1,b,c), b<=c -> mutate at the vertex opposite c -> acyclic (1,b,c-b). => MH holds in rank 3.
- Prop C (PROVED from Warkentin Cor 4.5): if the whole forkless component of the root is finite and acyclic-free -> NO unconditionally.
- e5 (macro-steps of unforking): unfork steps <= 132, macro-steps <= 0.68 log2 M over 540 forks (n=4,5,6, M up to 1e160).

## Progress 2026-11-12 (third start), experiments
- fdecide.py: added Prop C (uncapped forkless closure, limit 20000): exhausted & acyclic-free => NO (unconditional).
- e3_c (n=6,7, R=2,3, random walks, 180 inputs): all YES, visited median 49-308, max 28010; 0 MH violations.
- e3_d (FORKLESS=1 walks biased upward in W, n=4,5,6, R=1,2, L=10..40, 360 inputs): all YES; 0 MH violations.
- e7_box.py (exhaustive box, canonical under S_n x reversal; NO* checked by Rust --batch):
    n=4 R=2: 381 quivers: YES 304, NO(filters) 61, NO* 16 (Rust: all NO).
    n=4 R=3: 2650: YES 1828, NO 621, NO* 201 (Rust: all NO).
    n=4 R=4: 11590: YES 7184, NO 3329, NO* 1077 (Rust: all NO).  => MH holds for every rank-4 quiver with |b|<=4.
- e8_nocert.py (NO* of n=4 R=3): uncapped forkless BFS with proved filters certifies 60/201 (bad triangle 38, cyclic In/Out 22;
  median 7 nodes, Mcert <= 11); 141 stay uncertified within 20000 non-forks (infinite forkless parts with exploding entries).
  Prop C upgrades only 1/201.
- e10_sizes.py: families abund/kron: forkless part = n acyclic quivers (Ervin 2.15). key0/key1/far0/far1/two0/path0 (one or two
  entries 0/1, rest w): forkless part INFINITE (>50000) for all w=2..8, n=4,5, but the sublevel set {non-forks, M<=w} = exactly the
  acyclic quivers (5..10 of them), {M<=8w} has <= 94 elements.
- e11_sink.py: Ervin's 'sink attached to a deep fork' examples: forkless part finite of size 2*depth+4 with NO acyclic quiver;
  they are trivially NO (In(sink) = 3-cycle, Warkentin Rem 2.2); Ervin's 14-element example = depth 5. Rust agrees (NO).
- e12_finite_yes.py (YES quivers of n=4 box R<=3): 1773/1828 have infinite (>3000) forkless parts; finite ones: 19 abundant-acyclic
  classes (size 4) + 4 mutation-finite classes (sizes 50, 54, 120, 144).  CONJECTURE FL4: a mutation-infinite mutation-acyclic rank-4
  class has a finite forkless part iff it contains an abundant acyclic quiver.
- AHJL 2411.04209 Thm 2.9: rank 4, weights <= 2: NO iff some quiver of the class has a rank-3 non-mutation-acyclic subquiver, or the
  class is the dreaded torus (computer-assisted).  (Relevant prior work for rank-4 small weights.)
- e6 (comb vs Rust): walk5 120 YES: comb median 2.2 ms (max 36 ms), Rust median 62 ms (max 24 s). rand4 300: agree on all 281
  decided by comb (202 YES, 79 NO), 19 NO*. rand5 (295 so far): no disagreement, Rust timeouts (40 s) on 8 that comb proves NO.
- e7 n=4 R=5: 38025 quivers: YES 21725, NO(filters) 12886, NO* 3414 (Rust: all NO) => MH holds for all rank-4 quivers |b|<=5.
- e9 (rank 5, |b|<=2 uniform random, 4880 so far): YES 2132, NO 2320, NO* 428 (Rust NO 413, TIMEOUT(60 s) 15+1; all 16 timeouts
  certified NO by e8 (cyclic In/Out or bad triangle beyond the sublevel set, M<=10)).  0 MH counterexamples.
- fdecide.py now has beyond(): uncapped forkless search for a filter failure (non-forks + fork neighbours) or exhaustion (Prop C).
  Upgrades NO* -> NO: rank-4 box R<=4: 365/1077; rank-5 sample: 340/354.  Stored test sets with the final decider:
  selftest 49 (33 YES, 16 NO), r4b2 266 (133 YES, 114 NO, 19 NO*), r4b3 100 (30 YES, 59 NO, 11 NO*), disc 4, cases_r5 20 (12 YES, 8 NO,
  all in < 10 ms total; Rust up to 45 s).  0 disagreements.  The 19 r4b2 NO*: no filter failure in the full depth-10 ball (incl. forks).
- e14_greedy.py: traps (non-acyclic YES quivers without a strictly smaller neighbour) in rank-4 box R<=4 (1329 tested): W 43, M 765,
  sum b^2 19, (M,W) 29, sorted-desc 19, (cyc3,W) 84, (W,cyc3) 43, (M,cyc3,W) 51.  Minimal trap: oriented unit 4-cycle (type D4).
- e13/e13b plateau cost (M<=1,2,3 classes, random walks length 4n): BFS visits grow exponentially in n (A~_n: 66k median at n=11,
  339k at n=12); best-first (cyc_score) 5-15x fewer but still exponential (A~_14: 125k median); YES paths short (<= 22).


### CORRECTION 2026-11-12 (late): proper-order filter
fdecide's old NO filter 'no proper cyclic order' used the NAIVE test (one cyclic order making all vertices proper). FN COQ
(def:wiggle class proper) only asks each vertex to be proper in SOME wiggle-equivalent order, so the naive test is stronger and
'no naive order' does NOT imply 'not totally proper'.  The naive and FN tests agree on the whole rank-4 box |b|<=5, but differ on
11/5304 rank-5 and 11/1500 rank-6 samples.  No wrong answer resulted (all affected inputs are Rust NO).  The filter now fires only if
BOTH tests fail (has_fn_proper_order, FN definition; sound by Neville ATP Thm 1.1).  All validations re-run with the fixed decider:
stored sets unchanged; rand5 300: 130 YES, 167 NO, 3 NO* (all 15 Rust timeouts proved NO), 2.6 s total; rand4 300: 202/84/14;
e9 5304: YES 2303, NO 2977, NO* 24 (the 2 new NO* are Rust NO). e8 certificates used only bad triangle / cyclic In/Out.


## REPORT
(Forks moonshot, 2026-11-12. Labels: PROVED, COMPUTED, CONJECTURED, FALSE. Code in `code/`, outputs in `out/`.
Throughout, W(Q) = Σ_{i<j}|b_ij| and M(Q) = max|b_ij|.)

### Question
Can Warkentin's forks give a combinatorial decision procedure for mutation-acyclicity, as follows?
1. Unfork by mutating at points of return.
2. Decide inside the forkless part.

Four sub-questions:
- (a) exact literature statements;
- (b) does unforking decrease the weight, within about n²β steps?
- (c) the structure of forkless parts of mutation-acyclic classes, short paths, greedy rules, humps;
- (d) is the resulting algorithm poly(n, β) or provably faster, and how does it compare with the spectral solver?

### (a) Literature (numbers checked in the PDFs)
**Warkentin, thesis (TU Chemnitz 2014).**
- Def 2.1: fork, point of return (por).
- Rem 2.2: every vertex of a mutation-acyclic quiver satisfies (F2). The proof uses [BMR08, Cor 5.3]: full subquivers of mutation-acyclic quivers are mutation-acyclic.
- Lemma 2.3: (a) Q−{r} is acyclic; (c) every 3-cycle is i→r→j→i with q_ji > q_ir, q_rj; (d) every vertex has both in- and out-neighbours; (e) the por is unique.
- Lemma 2.4: heredity of forks.
- Lemma 2.5: for k ≠ r, μ_k(fork) is a fork with por k and more arrows. The proof shows that no |q_ij| decreases.
- Lemma 2.8 (Tree Lemma); Thm 3.2 (mutation-infinite ⟺ mutation-equivalent to a fork); Cor 3.10 (a fork is reached within n³/3 mutations).
- Cor 4.4: if q_ir q_rj − q_ji > q_ir, q_rj for all i, j, the exchange graph is a tree.
- Cor 4.5: the forkless part is convex and determines Γ.
- Thm 5.1: distance to a fork is at most D(n). Thm 9.4: abundant acyclic. Thms 10.1 and 10.3: rank 3.

**Ervin, arXiv:2306.07502.**
- Lemma 2.15: an abundant acyclic class contains exactly n non-forks, forming the source-mutation n-cycle.
- Thm 3.5 (= Thm 1.1): a finite forkless part is hereditary, with bound max{M, m}. Cors 3.6 and 3.7.
- Text after Cor 3.7: no upper bound on the size of a finite forkless part for n = 4 (a 14-element example); the path i=2⇒j=2⇒k=2⇒l is mutation-acyclic with an infinite forkless part.
- Pre-forks: Def 4.5 (pre-fork, = Warkentin Def 3.7), Def 4.14 (wing); Lemma 4.23 and Cor 4.25 (pre-fork tree structure); Cor 5.3 (keys: pre-forkless part has 4(n−2) or 10(n−2) elements); Thm 5.4 (bound max{M, 10m−20}).

**Fomin–Neville, arXiv:2304.11505.**
- Lemma 3.6: a large-weight cyclic triangle has at most one descent, opposite the maximum weight; descent ⟺ 2c > ab.
- Defs 6.2 (vortex) and 6.3 (global descent).
- Rem 6.4: with large weights and vortex-free, a global descent increases no weight.
- Lemma 6.8, Cor 6.9, Def 6.10 (exit), Lemma 6.11 (complete (n−1)-ary tree), Prop 6.13.
- Rem 6.1: these are loose counterparts of Warkentin's Lemmas 2.5, 2.8 and 3.5.

**Ervin–Neville, arXiv:2504.06573.** Def 2.32 (fork); Lemma 3.8 (reduced reddening sequences of non-forks avoid forks).

**Armstrong-Williams–Hirst–Jackson–Lee, arXiv:2411.04209, Thm 2.9.** Rank 4 with weights ≤ 2 is decidable (computer-assisted).

**Gap.** I found nothing in these sources that bounds the size of finite forkless parts (Ervin: no such bound exists for n = 4), and nothing that bounds the distance from a non-fork to an acyclic quiver.

### (b) Unforking

**Prop U.** Let F be a fork with por r and F′ = μ_r F.

- **(U1) PROVED (Warkentin 2.5, 2.8).** Exactly one of the following holds:
  - F′ is a non-fork;
  - F′ is a fork with por r′ ≠ r;
  - F′ is a fork with por r ("center"). Then the Tree Lemma, applied on both sides, shows that every quiver in the class is a fork, so the answer is NO.
- **(U2) PROVED.** In the case r′ ≠ r:
  - |b_ij(F′)| ≤ |b_ij(F)| for all i, j;
  - every pair in In_{F′}(r)×Out_{F′}(r) drops by at least 2;
  - hence W(F) − W(F′) ≥ 2(n−2).

  *Proof.* Apply Lemma 2.5 to (F′, k = r); we compare F′ with F = μ_r F′, so "grows" below means from F′ to F. Take a pair i→r→j in F′ with a = b_ir and b = b_rj.
  - If the triangle is acyclic, the pair grows by ab ≥ 4.
  - If the triangle is cyclic, then by Lemma 2.3(c) r′ ∈ {i, j}, and the edge opposite r′ is the strict maximum, say a > b, c. The pair goes from c to ab − c, a change of ab − 2c ≥ 2(a − c) ≥ 2.
  - Finally |In|·|Out| ≥ n−2 by Lemma 2.3(d). ∎
- **(U3) PROVED.** Unless a center occurs, the chain reaches a non-fork after t ≤ 1 + (W(F) − n(n−1))/(2(n−2)) ≤ 1 + n(n−1)(β−2)/(4(n−2)) steps. The proof uses that the last fork is abundant, so its W is at least n(n−1).
- **(U4) Triangle lemma (PROVED).** Let a, b ≥ 2, c > max(a, b), and C = a²+b²+c²−abc > 4. Then ab < 2c, so |c − ab| < c.

  *Proof.* Let f(x) = x² − abx + a² + b² − 4, and take a ≤ b. Then f(b) = (2−a)(b²−a−2) ≤ 0 < f(c) and c > b. So c lies beyond the larger root, which is at least ab/2. ∎

  *Consequence (PROVED).* If F has no cyclic triangle with C ≤ 4, every step, including the last, is entrywise non-increasing and strictly lowers W. This holds in every mutation-acyclic class, by BMR08 Cor 5.3 and BBH. Equivalently, such forks have FN global descent at r and are vortex-free, so this is FN Rem 6.4 plus that observation.
- **(U5) PROVED.** If an unforking step increases any entry, F contains a mutation-cyclic triangle, so the answer is NO.

**FALSE as stated:** "μ_r always decreases W".
- The (3,4,5)-cycle is a center.
- q = (−3,3,10,−8,−11,2) is a fork with W = 37. Its μ_r is a non-fork with W = 38. Both are NO instances (Rust).

**Tightness (PROVED by hand).** The cyclic triangle (2, k, k+2) unforks in exactly k/2 = (β−2)/2 steps, through (2, k+2−2j, k−2j), and k/2 is its distance to an acyclic quiver (descent report). So a plain path certificate needs Ω(β) mutations, and (U3) is within a factor of 2 for this family.

**COMPUTED.**
- `t1_unfork.py`: 12,000 random forks (n = 3..6), 0 violations of (U2) or (U3).
- `e5_macro.py`: 540 forks in mutation-acyclic classes, with n = 4, 5, 6 and M up to 10^160.
  - Unforking takes at most 132 steps.
  - Counting each run k,l,k,l,… with |b_kl| = 2 as one macro-step, there are at most 0.68·log₂M macro-steps.
- CONJECTURED: compressed unforking takes O(poly(n)·log β) macro-steps.

### (c) Forkless parts of mutation-acyclic classes

**PROVED.**
- **Abundant acyclic classes.** The forkless part is exactly the n acyclic quivers (Ervin 2.15). So unforking alone decides the class, with an entrywise non-increasing path.
- **Rank 3, complete.** Unfork (by U1–U5, this is monotone or ends in NO). Then look at the root X:
  - X acyclic: YES.
  - X cyclic and abundant: a non-fork has a repeated maximum, and then C − 4 = (a−2)(a+2−b²) ≤ 0. So NO by BBH.
  - X cyclic with weights (1, b, c), b ≤ c: mutate at the vertex opposite c. This gives the acyclic quiver (1, b, c−b).

  Hence every rank-3 non-fork in a mutation-acyclic class is within distance 1 of an acyclic quiver. Also, Conjecture MH below holds in rank 3, with an entrywise non-increasing path. This is equivalent to BBH; no novelty is claimed.
- **Prop C (from Warkentin Cor 4.5).** The forkless part is connected and convex. So if the forkless component of the root is finite and contains no acyclic quiver, the answer is NO.

**COMPUTED (sizes).**
- Rank 3 (`e1`, 294 seeds with entries ≤ 6): finite forkless parts, of sizes in {3, 4, 10, 12, 14, 36}.
- Rank 4 box |b| ≤ 3 (`e12`): 1773 of 1828 YES quivers have an infinite forkless part (more than 3000 non-forks). The finite parts are of two kinds:
  - abundant acyclic, size 4;
  - mutation-finite, sizes 50, 54, 120, 144.
- CONJECTURED (FL4): a mutation-infinite, mutation-acyclic rank-4 class has a finite forkless part iff it contains an abundant acyclic quiver.
- `e10`, families with one or two entries equal to 0 or 1 (key0/1, far0/1, two0, path0; n = 4, 5; w = 2..8): the forkless part is always infinite. But {non-forks with M ≤ w} is exactly the set of acyclic quivers (5–10 of them), and {M ≤ 8w} has at most 94 elements.
- `e11`, Ervin's large finite forkless parts (a sink attached to a deep fork) have size 2·depth+4 and contain no acyclic quiver. They are trivially NO, since In(sink) is a 3-cycle (Warkentin Rem 2.2).

**Greedy rules.**
- **FALSE (PROVED):** greedy descent in W, Σb², (M, W), or any potential that is strictly monotone in the sorted |b_ij|.
  - Counterexample: the oriented unit 4-cycle, which is mutation-acyclic (type D₄). All four neighbours have magnitudes {1,1,1,1,1,0}, against {1,1,1,1,0,0}.
  - So it is a W-hump: every path to an acyclic quiver first raises W from 4 to 5.
- **COMPUTED** (`e14`, the 1329 non-acyclic YES quivers in the rank-4 box |b| ≤ 4): traps for every potential tried.

  | Potential | Traps |
  |---|---|
  | W | 43 |
  | M (plateaus) | 765 |
  | Σb² | 19 |
  | (M, W) | 29 |
  | sorted magnitudes | 19 |
  | (cyc3, W) | 84 |
  | (M, cyc3, W) | 51 |

**Humps.**
- W-humps are common, with excess ≤ 3: rank 4, R = 3: 558 of 2666 classes; rank 5, R = 1: 134 of 267 classes, excess ≤ 2.
- M-humps: none found.

**CONJECTURE MH.** Every quiver X in a mutation-acyclic class reaches an acyclic quiver through quivers Y with M(Y) ≤ M(X). By the Tree Lemma, the path can be taken through non-forks. Evidence, all COMPUTED with 0 counterexamples:
- `e7_box.py`, exhaustive rank-4 boxes |b| ≤ 2, 3, 4, 5 (381 / 2650 / 11590 / 38025 quivers up to S₄ and reversal): every input left unresolved by the search ("NO*") was checked by Rust, and all are NO. So MH holds for every rank-4 quiver with |b| ≤ 5.
- `e2b`, rank 5: every class of an acyclic seed with entries ≤ 1, 21.4 M nodes with an exact minimax pass. Also rank 4 with seeds ≤ 3.
- `e9`, rank 5 with |b| ≤ 2 (5304 random quivers; run stopped): of the 479 NO* from the search, 459 are Rust NO, and the 20 Rust timeouts (60 s) were all proved NO by `e8`.
- `e3` (a–d): 1485 random-walk and forkless-walk YES inputs, n = 4..7.
- Affine families (`e4`).

### (d) The algorithm `code/fdecide.py`
**Steps:**
1. Proved NO filters:
   - bad triangle (BBH, with BMR08 Cor 5.3);
   - cyclic In/Out (Warkentin Rem 2.2);
   - no proper cyclic order in the sense of FN COQ (def. "wiggle class proper"). This is necessary by Neville ATP Thm 1.1. An earlier, stronger "naive" version was unsound in principle; see the correction above. No answer changed.
2. Unfork (U1–U5).
3. Best-first or breadth-first search in the plateau {non-forks Y : M(Y) ≤ M(root)}.
4. `beyond()`: an uncapped forkless search for a filter failure (at non-forks and their fork neighbours), or for exhaustion (Prop C).

**Status of the answers:**
- YES always carries a mutation path, re-checked.
- NO is proved.
- NO* is NO conditional on MH.

**Bounds:**
- Unforking: (U3).
- The plateau has at most (2β+1)^{n(n−1)/2} elements.
- **Under MH (CONJECTURED):** a complete algorithm in time poly(n)·(2β+1)^{n(n−1)/2}, which is far below the spectral bound (n(1+β))^{8n⁵}. It is not proved.

**Not poly(n, β) (COMPUTED, `e13`/`e13b`).** Plateau search is exponential in n, even inside M ≤ 1 classes, although YES paths stay short (at most 22 mutations):
- breadth-first: median 66k nodes for Ã₁₁ and 339k for Ã₁₂;
- best-first: about 5–15× fewer nodes, but still 125k for Ã₁₄.

Along affine directions the cost is also linear in β (`e4`). Since a path certificate needs Ω(β) steps, getting poly(n, log β) would need compressed paths.

**Comparison with the Rust spectral solver (COMPUTED; 0 disagreements anywhere):**

| Set | comb answers | comb time | Rust time |
|---|---|---|---|
| walk5 (120 YES) | all YES | median 2.2 ms, max 36 ms | median 62 ms, max 24 s |
| rand5 (300) | 130 YES, 167 NO, 3 NO* | total 2.6 s | total 1644 s; 15 timeouts at 40 s |
| cases_r5 (20) | 12 YES, 8 NO, all proved | under 10 ms in total | up to 45 s |

- In rand5, all 15 of Rust's timeouts are proved NO by comb.
- rand4 (300): 202 YES, 84 NO, 14 NO*.
- rank-5 sample `e9` (5304 quivers): 2303 YES, 2977 NO, 24 NO*. Every NO* is NO by Rust or by a certificate.
- Unconditional coverage of NO answers with `beyond()`:

  | Set | NO answers proved | Left as NO* |
  |---|---|---|
  | rank-4 box \|b\| ≤ 4 | 3694 of 4406 | 712 |
  | rank-5 sample | 455 of 477 former NO* upgraded | 22 |
  | r4b2 | 114 of 133 | 19 |
  | r4b3 | 59 of 70 | 11 |

- The 19 r4b2 NO* have no filter failure in the full depth-10 mutation ball, forks included.

**Verdict.** "Unfork, then decide in the forkless part" works as a fast, certifying YES procedure. Its NO side is complete only under MH.
- Unforking is provably polynomial in β, and monotone in mutation-acyclic classes.
- The forkless part is the wrong finite object: it is usually infinite for YES classes. The right object is the plateau {M ≤ m}, and its search is exponential in n.

### What is needed next
1. **Prove MH, or any explicit bound on the minimax pass.** The rank-4 journal data on sublevel connectivity, P₄(R) ≈ 2R², concern a stronger property. MH would make the algorithm complete, with a much better bound than the spectral one.
2. **A plateau rule** to replace search, for example via the "fat vertex / Kronecker fibre" structure from the journal, or via c-vectors.
3. **Pre-fork pruning** (Ervin Lemma 4.23 / Cor 4.25) as a second-level Prop C. Key classes have finite pre-forkless parts. A proof of entrywise monotonicity along pre-fork trees would be needed.
4. **A proof of compressed unforking** in O(poly(n)·log β) macro-steps. Rank 3 looks routine.
5. **Combination with the window moonshot's Markov-invariant candidates** (Neville) as a NO filter for the residual NO* inputs.
