# Quiver mutation equivalence — research journal

Goal (user = Scott Neville, 2026-11-10): decide whether two quivers (skew-symmetric integer
matrices) are mutation equivalent; find an efficient algorithm for the general case, or get as
far as possible. Work in main session (no subagents), keep tool output small.

## Current state
- (2026-11-10) Project started. Nothing computed yet.

## Standing facts / conventions
- B skew-symmetric n x n, b_ij > 0 = b_ij arrows i -> j.
- mu_k: b'_ij = -b_ij if k in {i,j}; else b_ij + [b_ik]_+[b_kj]_+ - [-b_ik]_+[-b_kj]_+.
- B_t = C_t^T B_0 C_t (C-matrix, sign-coherent columns).
- Unlabeled problem is GI-hard: bipartite sink/source-oriented graphs are acyclic quivers;
  by Caldero–Keller two such are mutation equivalent iff underlying graphs isomorphic.
  So "efficient" for unlabeled can at best mean GI-time; labelled version is the clean target.
- Fork (Warkentin): abundant (all |b_ij|>=2), point of return r, for i->r->j: b_ji > b_ir, b_ji > b_rj,
  Q^-(r), Q^+(r) acyclic (and r not source/sink — to verify). mu_k (k != r) of fork = fork with
  p.o.r. k and strictly more arrows. Hence Gamma (mutation graph) = forkless part + pendant trees.

## Ideas so far (before any computation)
1. Gamma = E / (cluster modular group), E = exchange graph of seeds. Trees hang off a "core"
   (union of cycles). Fork-less part can be infinite while core is finite (e.g. Markov + 1 vertex:
   S-orbit = Farey tree / parabolic = one loop + trees).
2. Core can be infinite: rank 4, b_12>=2, vertex 3 attached to 1,2, vertex 4 attached only to 3:
   mu_4 commutes with mu_1, mu_2 => ladder (line x K_2).
3. Height h = sum |b_ij|. Sublevel sets {h <= c} are finite. "No mountain pass" (sublevel sets
   connected) is FALSE: D_4, oriented 4-cycle (h=4) is strict local min; tree has h=3; pass h=5.
   Pentagon example (A_2 subquiver + 2 outside rows v=(1,-1-t), w=(-st,s)): two valleys
   h ~ st separated by passes ~2st, ~3st. Ratio bounded (~2) in examples.
4. "Bounded pass" conjecture: equivalent quivers of height <= h are joined by a path of height
   <= F(h) (F linear? quadratic?). Would give decidability by finite search. Measure empirically.
5. Mutation-acyclic case: C-matrices = signed exceptional sequences (Speyer–Thomas); class sits in
   braid-group orbit of Euler matrix U_0 (Fomin–Neville COQ / unipotent companions).
6. Efficiency in bit-length needs acceleration of parabolic "Kronecker rotations" (like Euclid).

## Plan
- P0: environment check, mutation code, canonical forms, BFS within height bound.
- P1: experiments rank 4/5: forkless part vs core, merge tree of sublevel sets (pass ratios).
- P2: formulate + test a decision procedure; P3: proofs where possible.

## Log
- 2026-11-10: created journal; next: check tools (python3, g++), write core code.
- Env: python3.12 (numpy broken, sympy+networkx ok), g++, rustc, 64 cores, ~1TB RAM.
  Found user's ~/math/testquiver.py (2026-11-09): BFS for "vortex" (apex source/sink over a cyclic
  triangle) in Markov+1 quivers M(a1,a2,a3). Same mutation convention as mine.
- Next: src/qm.py (mutate, canon under S_n, fork test, minimax-pass Dijkstra). Experiment E1:
  for rank-4 seeds, pass(X) = min over paths from root of max height; excess = pass(X)-h(X).
- qm.py written. Fork lemma verified on 1889 random forks (n=3,4,5): def = abundant, r not
  source/sink, b_ji > b_ir, b_rj for i->r->j, Q^-(r), Q^+(r) acyclic; p.o.r. unique in all tests.
- (User's "." messages are just resume points; ignore.)
- Next: E1 script src/e1_pass.py — rank 4, seeds entries in [-2,2], minimax from min-height root,
  report max pass ratio p(X)/h(X) per class.
- E1 (n=4, entries [-2,2], cap 40): 147 classes; 101 have NO pass excess; worst ratio 1.29 and in
  the listed worst cases additive excess p(X)-h(X) is only 1 or 2 (even at h=22). Suggests
  additive-bounded passes rather than multiplicative. Next: test my pentagon family
  (v=(1,-1-t), w=(-st,s)) directly — maybe another route avoids the big pass; and tabulate
  additive excess with bigger caps/seeds.
- Pentagon family (rank 4, a=(1,-1,st,1+t,-s,0), b=(1,1,-(st+s),-t,s,0)): labelled pass ~2st
  (ratio->2); unlabeled pass excess up to (t-1)s (s=3,t=10: h=48, pass 75). So no additive bound;
  multiplicative constant >= ~2.
- IDEA "cell-convexity": passes come from finite-type cells (generalized associahedra in the
  cluster complex: mutations inside a subset I with Q|_I finite type; the I-orbit of Q is finite).
  Gamma' = quivers, adjacent if in a common finite-type cell. Conjecture: sublevel sets of
  h = sum|b_ij| are connected in Gamma'. (D_4 4-cycle and pentagon examples are consistent.)
  If true: decision procedure = explore the Gamma'-sublevel component (finite).
  Next: src/e2_cells.py to test (n=4,5): Gamma'-minimax excess should be 0 everywhere.
- E2 (n=4, R=2, cap 40, 145 mutation-infinite classes, 12826 quivers): 103 plain-excess quivers;
  with finite-type-cell adjacency ALL resolved except ONE class: root (-2,-2,2,-1,1,-2) (h=10) vs
  (-2,-1,1,-2,2,-2) (h=10), pass 11 via mu_1,mu_2,mu_3 — inside an AFFINE A~_2 flat on {1,2,3}
  (acyclic single-edge triangle) with vertex 0 outside. So finite-type cells are not enough;
  tame (mutation-finite) flats also create (small) passes.
- Next: quick literature check (Fomin–Neville long cycles; Ervin pre-forks; rank-4 status) so I
  build on the known structure; then think about structure theorem "Gamma is tree-graded with
  mutation-finite flats as pieces".
- Lit: Fomin–Neville long cycles (2304.11505): arbitrarily long cycles, any n>=4, C(n,2) params,
  not paved by short cycles; uniqueness conj proved n=4. Li–Zhu 2609.23018 (Sep 2026): every
  "nucleus-extension quiver" has a UNIQUE simple cycle in its labelled mutation graph (all n>=4).
  => Gamma = core (cycles) + pendant trees is the experts' picture too. Burcroff–Neville
  2605.12865 eventual sign coherence. Ervin: finite (pre-)forkless part is hereditary.
  No source found for decidability in rank 4.
- Next: E3 = 2-core (union of cycles) of truncated unlabeled mutation graph for rank-4 classes at
  growing caps, to see which classes have infinite cores and what they look like.
- E3 (n=4,R=2, caps 30/60/120): 132/145 classes have 2-core growing ~linearly with cap (e.g.
  149 -> 337 -> 691). So rank-4 small-weight classes typically have INFINITE cores of linear
  growth (1-parameter families: Kronecker lines x squares/pentagons, affine strips).
- Found: quadratic passes inside pentagon: rows v=(L,-2L), w=(-L,L), b_vw=0 (A_2 on {1,2}, 1->2):
  positions 0 and 2 have h=5L, position 1 has h=L^2+4L, positions 3,4 ~2L^2. So any global pass
  bound F must be >= ~h^2/25 unless routes through mu_v, mu_w exist.
- Framework thoughts: (a) non-equivalence certificate = finite set K + symbolic regions closed
  under mutation; (b) recursion on rank: passes should come from proper sub-orbits (S-orbits,
  S subset of vertices, rest frozen) — "TopConv_n" conjecture; (c) framed problem P(n,m) =
  P(n,0) + orbit problem of monodromy pi_1(Gamma(S)) on frozen data; (d) rank-2 lines exactly
  solvable (PL dynamics, convex heights, acceleration).
- Next: look at an explicit infinite core in rank 4 (print core quivers by height) to see families.
- E3b reading of an infinite core (class of acyclic triangle+pendant, seed (-1,-1,-1,-1,0,0)):
  the linear families are (i) affine A~_2 flat on 3 vertices (acyclic triangle 1,1,1 or cyclic
  (2,1,1)) with the 4th vertex attached by a row growing linearly under the affine twist,
  (ii) ladders = Kronecker line x commuting square. So infinite cores here = tame flats with a
  frozen row. Picture: Gamma "relatively hyperbolic", peripheral pieces = orbits of
  mutation-finite subquivers (finite cells, Kronecker lines, A~_2 strips, Markov trees).
- IDEA (Whitehead-style peak reduction): rewriting Q -> mu_k Q when potential drops; class
  decided if peaks (two descents k,l from Q) can always be lowered. Critical pairs: b_kl=0
  (square), |b_kl|=1 (pentagon), |b_kl|>=2 (infinite line: would need "valley" lemma L2).
- L2 (h unimodal on rank-2 lines) is FALSE for h=sum|b|: HUMP example (hand computation, to
  verify): k->l (m), v->k (1), k->w (B), w->v (c), v->l (B), l->w (1), B>m, c huge. Then
  Delta_k = Delta_l = m-B < 0; mu_k Q and mu_l Q are strict local minima (c large), Q=Q^op-symm.
  Along the line |b_vw| = c - B|t| - ... keeps dropping: h has several local minima on one line.
  => h is a bad potential (scale-blind). Candidates: M = max|b_ij|, or sorted-lex of |entries|.
  But hump line also has two symmetric M-minima at t = +-t* separated by peak c at t=0, unless
  joined elsewhere. TEST NOW: profile along line, and minimax pass between the two minima
  under h and under M (labelled + unlabeled), q=(2,-1,3,-3,1,-c) with (k,l,v,w)=(0,1,2,3).
- Analogy to keep in mind: Gauss reduction of indefinite binary forms (cycles of reduced forms =
  our cores; no known poly-time equivalence test there) -> possible hardness source.
- E4 hump (B=3,m=2,c=30): line profile h: ...56,42,39,40,39,42,56...; M: 22,22,27,30,27,22,22
  (z freezes at -22 after |t|=2; forks from |t|>=3). BUT pass between t=+2 and t=-2 is 42 (h)
  and 22 (M): there is another route around the peak. Next: print that route (path with
  parents) and the pass between t=+1 and t=-1.
- E4b: route around the hump at constant M=22: t=1 ->mu_1 t=2 ->mu_3 (source/sink flip) ->mu_1
  (h=36, lower than both "minima") ->mu_0 ->mu_2 -> t=-2 -> t=-1. So h-local minima 39 are
  spurious; under M = max|b_ij| no pass here. NEW CONJECTURE to test (M-convexity): for every
  c the set {Q' in class : max|b'_ij| <= c} is connected under single mutations (maybe needs
  finite cells). Next: src/e5_maxconv.py — rank 4, seeds [-2,2], box cap 24, report M-excess.
- E5 (n=4, R=2, box cap 16, unlabeled, plain mutations): only 2 of 147 classes have M-excess:
  root (-2,-2,2,-1,1,-2) vs (-2,-1,1,-2,2,-2) (M=2, pass 4; the A~_2-flat case from E2) and
  root (-2,-1,2,-1,-2,-1) vs (-2,-1,2,1,-2,-1) (M=2, pass 3). Next: scale (R=3, cap 40).
- E5 R=3 cap 40: 1181 classes, 80 with M-excess; worst root (-3,-2,3,-2,1,-3) vs
  (-3,-1,2,-3,2,-3) (both M=3) pass 12. So plain M-convexity FAILS; next: print routes for
  the worst cases to see which cells/flats (if any) explain them (src/route.py, unlabeled).
- KEY OBSERVATION (route for worst E5 case, M: 3 -> 12 -> 3, 29 steps): path = travel along
  Kronecker lines on pair {2,3} (b_23=+-2), with switches mu_0 / mu_1 exactly at the "bottom"
  (turning point) of row 0 / row 1 of that line. Rows are arithmetic progressions with
  differences d_0, d_1 (= intersection number with the core curve of the annulus). A switch at
  the bottom of row 0 changes d_1 -> |d_1 -+ z d_0| (z=b_01): fibers (lines) are arranged along
  a rank-2 line of type z for the "fat vertex" kappa={2,3}: 2-level structure
  "line of lines" = rank-3 quiver (0,1,kappa) with weights (z,d_0,d_1), kappa unmutable.
  Ports on a fiber are only at row bottoms (elsewhere mu_v creates b_23 = 2 +- |xy| -> forks).
  Port distance on next fiber ~ (row size at port)/d'. => genuine passes NOT explained by
  mutation-finite flats (Gamma'' convexity fails too). Probably = Fomin–Neville long cycles.
  So: no convexity for h or M even modulo tame flats. Need hierarchical ("fat vertex")
  picture. Next: measure scaling of M-pass (R=4 seeds) to see if pass/M is bounded.
- THEORY NOTE (port sizes): Pfaffian Pf = b01 b23 - b02 b13 + b03 b12 is mutation invariant (up
  to sign). At a port of a Kronecker fiber {2,3} (row a at bottom, d_a), the other row has size
  X ~ |Pf -+ 2z|/d_a. So passes via fibers are bounded by ~|Pf|+2|z| <= O(M^2): quadratic.
  Pentagon passes are quadratic too. CONJECTURE (polynomial pass): equivalent quivers with
  max entry <= c are joined inside the box max entry <= F_n(c), F_4 ~ C c^2 (levels of the
  fat-vertex hierarchy might square again in higher rank). Would give decidability by search.
- Possible connection: braid action on unipotent U (mutation-acyclic case) = MCG-type action on
  character-variety-like spaces (Dubrovin, Bondal, Chekhov–Mazzocco); "nonlinear descent"
  (Whang) proves finiteness of orbits of integral points there. Keep in mind.
- E5 R=4 (cap 80, seeds with M=4): 5458 classes, 732 with M-excess; worst: root
  (-4,-4,4,-3,2,-4) vs (-4,-3,4,4,-4,-2), pass 28 at M=4. Worst pass by R: 2->4, 3->12, 4->28
  (fits 4R^2-12R+12 and 2^(R+1)-4 equally!). Need R=5 (52 vs 60) + mechanism of the R=4 route.
- R=4 worst route (pass 28): root -> mu_1 mu_3 mu_1 (Kronecker pair {1,3}, row of 0 has d=8=2R,
  row of 2 has d=1 and bottom 3 steps away) -> mu_2 at port (row (1,0)) -> back down the new
  fiber. Pass ~ slope(2R) x port distance(~R) ~ 2R^2: quadratic mechanism (conjugate w mu w^-1).
- GENERAL PRINCIPLE (to use): for I subset of vertices, row r_v of outside v is a tropical point
  of the cluster variety of Q|_I; v is a source/sink relative to I at an I-seed iff r_v lies in
  that seed's chamber of the g-fan. Only there mu_v keeps Q|_I ("port"); then r_w -> r_w + z r_v.
  => 2-level structure: fibers = I-orbits, switches at ports.
- Next: E6 = mine shapes of large non-forks (entries >8 -> 'L') over R=2 classes to see whether
  rank-4 forkless parts consist of a handful of asymptotic families (classification feasible?).
- E6 (R=2 classes, cap 100, non-forks with M>=50, T=8): dominant large non-forks are
  (1) Markov triangle (2,2,2 cyclic) + 4th vertex with large row [quadratic count],
  (2) A~_2 triangle + 4th vertex with large row [linear],
  (3) Kronecker pair + two outside vertices with PARALLEL rows and z in {0,+-1} (whole line is
  non-fork). Rerun with T=2 for coarse shapes, then R=3.
- E6b (T=2): 127 coarse shapes. Top: Markov+1 (2x24577, 15 classes); Kronecker pair + parallel
  rows with z=-1 (4938, 77 classes) or z=0 (2692, 48 classes); "one small edge (0,+-1), rest
  large" (~2800 total, ~100 classes; = mu-neighbours of the parallel-row lines, e.g.
  (-58,-10,10,6,-6,0) -mu_3-> Kronecker pair {0,1}); A~_2+row; Markov with one small row entry.
  Printing the full list next.
- E6b full list: large non-forks always carry a small subquiver (edges |b|<=2): one small edge
  (0/+-1/2), two, or a small triangle (Markov, A~_2, ...) with the rest large. A full rank-4
  classification = web of flats of mutation-finite rank-2/3 subquivers with frozen rows:
  long case analysis. Postpone; first settle the SCALING of M-passes (quadratic vs worse).
- Pfaffian law bounds z and the other row at a (1,0)-port by O(R^2) => single fiber travel
  gives at most quadratic pass. "Towers" (iterated levels) would be needed for worse.
- Next: fast C++ engine src/flood4.cpp (rank 4, unlabeled, flood by increasing M-level, OpenMP)
  to get worst pass P(R) for all seeds with M=R, R=2..7, cap ~ 8R^2.
- flood4 (C++) built; R=3 cap 60 reproduces worst pass 12 (0.06 s). Histogram R=3: 3:1309 4:22 5:16
  6:10 7:10 8:3 9:1 10:3 12:1. Running R=4 (cap 100), R=5 (cap 160), R=6 (cap 220) next -> out_flood_R*.txt
- flood4 R=4 cap 100: worst 28, then 24, 22, 21, 21, 20 (0.2 s; classes are tiny: ~100-800 nodes at cap 100).
  Running R=5..8 with caps 200, 300, 400, 520.
- flood4 worst M-pass P_4(R): R=2:4, 3:12, 4:28, 5:45, 6:66, 7:79, 8:101  (caps 16..520; ratios P/R^2:
  1, 1.33, 1.75, 1.8, 1.83, 1.61, 1.58). => QUADRATIC, not exponential (subject to cap check: passes
  above the cap would be invisible; must compare #classes at cap C vs 4C).
- Useful identity: if b_23 = 2 (Kronecker pair I={2,3}) then Pf = 2z - det[r_0; r_1], so
  z = b_01 = (Pf + r_0 ^ r_1)/2 is DETERMINED by the two rows. A Kronecker flat is a "strip":
  fibers = lines (t in Z), each fiber has <= 2 ports (bottom of row 0, bottom of row 1), so the
  fibers form a line; fiber sequence alternates switches at 0 and 1.
- Idea (hierarchical descent): potential should be lexicographic: fiber invariants (d_0,d_1) first,
  position on fiber second. Web of flats may still have cycles -> need structure of exits.
- Grunewald-Segal remark: integral congruence of unipotent companions U,U' is decidable (arithmetic
  group orbit problem); gap to mutation equivalence = thinness of the C-matrix/braid image.
- Plan now: (1) flood.cpp for general n (compile -DN=5) + deterministic class count for cap check;
  (2) rank-5 pass data P_5(R), R=1,2,(3); (3) strip experiments (fiber sequences, z at ports).
- Cap robustness (rank 4): #distinct classes of seeds with M=R is the same for caps 60/240/1000 (R=3: 1117),
  100/400/2000 (R=4: 5458; 41 truncated at cap 2000), 200/800 (R=5: 18748). So P_4(3)=12, P_4(4)=28,
  P_4(5)=45 are true values at least up to those caps. flood.cpp (general N) works.
- Now rank 5: ./flood_n5 R cap, R=1,2.
- rank 5, R=1: 68 classes, pass 1 for all (caps 12/40/120). Running R=2 caps 30, 80.
- rank 5, R=2, cap 30: 16131 classes; pass hist 2:15058 3:688 4:335 5:16 6:16 7:7 8:6 9:1 10:2 13:1 14:1 (worst 14 vs 4 in rank 4). Running caps 80, 200.
- rank 5: P_5(2) = 14 (class count 16131 stable for caps 30 and 80). Launching R=3 cap 60 in background -> out_flood5_R3_c60.txt
- looking at the rank-5 R=2 pass-14 route (src/route.py generalised to n via len of tuple)
- rank-5 pass-14 route (R=2): w mu_0 w^-1, w = mu4 mu1 mu3 mu4 mu3 along Kronecker pair {3,4}; vertex 2
  never mutated. Same first-level mechanism (fiber travel + port).
- Observation: the R=4 pass-28 route mutates only at {1,2,3} (vertex 0 frozen) => passes already occur in
  "rank 3 + one frozen row" (cover of Gamma(rank 3) by row monodromy).
- CORRECTION of "strip" picture: a row's bottom is a plateau of up to 3 quivers (e.g. rows (-1,-3),(-1,3),(1,3))
  with TWO ports (v sink rel I, v source rel I). So each Kronecker fiber has up to 2 a-rungs + 2 b-rungs:
  the I-flat is a TREE of fibers (generated by Coxeter translations tau_a of Q|{a,2,3}, tau_b of Q|{b,2,3}),
  not a line. Rung height ~ |z| at the port, other row at port X = |Pf -+ 2z|/d_a.
- Lemma (single fiber, heuristic proof): if a fiber contains a quiver with M <= R then all its ports have
  M = O(R^2) (port of b is within R/d_b+1 steps; r_a grows by d_a <= 2R per step; z = (Pf + r_a^r_b)/2).
  Passes > quadratic would need a "hump at the fat level": route through intermediate fibers w/o low quivers.
- Structural conjecture (rank 4): Core(Gamma) (= Gamma minus pendant trees) = finite K + finitely many
  ladder ends (affine rank-3 flats: A~_2 or Kronecker x A1 with linearly growing row); pendant trees are
  fork trees, Markov flats (Farey trees), trees of Kronecker fibers. Decision needs: low quivers in pendant
  trees are reachable at level O(R^2).
- Next: exhaustive P_4(R) for R = 10, 12 (cap 3R^2) to check the ratio P/R^2 stays < 2.
- P_4(10) = 167, P_4(12) = 249. Worst family for R=8,10,12: seed (-R,-R,R-1,-2,R-2,-R) <-> (-R,-(R-2),2,-(R-1),R,-R),
  pass = 2R^2 - 3R - 3 exactly (101,167,249). So P_4(R) >= 2R^2 - 3R - 3; data R<=12 consistent with P_4(R) <= 2R^2.
- Fork-tree descent with a frozen row: row can GROW while principal part descends (R=4 route: A sits 2 steps
  up a fork tree of Q|{1,2,3}; row of 0 grows 4 -> 20 on the way down to the acyclic belt, 28 after belt move).
  Heuristic: depth ~ loglog R for generic forks (entries square), growth <= product of entries ~ R^2;
  Kronecker chains: depth <= R/d, linear growth => R^2 again.
- Printing route of the worst family at R=8.
- R=8 worst route (pass 101, 37 steps), Kronecker pair {1,2}, outside rows 0 and 3:
  F_0 (d_0,d_3)=(16,2), A at 0's plateau, z=7 in between-region; inner port of 3 after 3 steps (M=56);
  switch -> F_1 (d_0,d_3)=(2,2), arrive at OUTER port of 3, z_out=-7; next step z jumps to z_btw=101 and
  stays for 27 steps (between the two plateaus); z back to -7 at 0's outer port; switch -> F_2 (2,16); B.
- KEY FORMULAS (b_23=+-2): Pf = 2z - eps*(r_0 ^ r_1). Each fiber has z_out (outside both plateaus, both
  sides) and z_btw (between plateaus) with |z_btw -+ z_out| ~ d_0 d_1 Delta (Delta = plateau offset) and
  z_out + z_btw ~ +-Pf (up to O(d_0 d_1)). A rung (port switch) carries z -> -z and swaps inner<->outer.
  => traversing the between-region of a fiber with small z_out costs ~ |Pf| + |z_out| - d_0 d_1.
  Worst family: Pf = 2R^2-4R+2, z_out = R-1, d_0 d_1 = 4: 2R^2-3R-3 EXACTLY the observed pass. 
  A low quiver containing a Kronecker pair has |Pf| <= 2R^2 + 2R => explains coefficient 2.
- To do: exact formulas for fibers (plateaus, ports, z), tree of fibers; theorem attempt: pass inside a
  Kronecker flat <= |Pf| + O(R). Check rank-5 R=3 background job.
- rank 5 R=3 cap 60: 694001 classes, worst pass 45 (twice), 42, 40, 35 (P_4(3)=12). Need cap 150 rerun for robustness.
- launched rank-5 R=3 cap 160 in background -> out_flood5_R3_c160.txt (cap 60 took 2.5 min)
- printing rank-5 R=3 pass-45 route
- rank-5 pass-45 route (200 steps): long periodic stretch [mu4 mu3 mu2 mu0 mu3 mu2]^k: the rank-4 subquiver on
  {0,2,3,4} (Kronecker pair {2,3}, rows 0 and 4 with adjacent plateaus) returns to itself after 6 steps
  (a 6-cycle in rank-4 Gamma = cluster modular loop), row of vertex 1 grows LINEARLY (+2 per period) to 45.
  => rank-5 mechanism = unwrapping cycles of rank-4 cores by a frozen row. Suggests P_n(R) ~ R^(n-2)
  (P_5: 14, >=45 ~ 1.7 R^3).
- Memory note saved (quiver-mutation-project.md).
- Idea: CERTIFIED decision per instance: explore to cap C, then certify every boundary edge by proven
  "no-return lemmas" (fork lemma, Kronecker outward ray, ...). Unconditional NO-answers when all boundary
  edges are covered. Need: catalogue of boundary types in rank 4. Test first: do all large non-forks have an
  entry |b| <= 2 (Lemma B)? and are m=3 fibers between plateaus forks?
- E7: R=3 classes, cap 120: ALL non-forks with M>=60 have an entry |b|<=2 (hist of min|entry|: 0:23290 1:48584 2:100120). Next: largest M of a non-fork with all |b|>=3, per R.
- E7b: in classes of seeds with M=R (R=3 all; R=4 sample), every non-fork with all |b|>=3 has M=R exactly
  (R=3: just 4 quivers, all-3 entries). Conjecture (Lemma A'): "3-abundant non-forks sit at the bottom".
  Testing a hand-made candidate counterexample: i->k 3, k->j' 3, j'->i 7, k->j 3, i->j 3, j-j' 3.
- Result of candidate test: (3,3,-7,3,3,+-3) is a 3-abundant NON-fork with M=7, but its class minimum M is 7
  (it IS a bottom). Its neighbours mu_1, mu_2 are non-forks with a 2 and M=12. So Lemma A' survives:
  "a 3-abundant non-fork is an M-minimum of its class (bottom)"; all other non-forks contain a small pair.
- PLAN (2026-11-10, after compaction):
  (1) read rank-5 R=3 cap-160 result; (2) test sharper conjecture pass <= |Pf| + O(R) in rank 4
  (print all classes with pass>R + Pf); (3) census of local types of large non-forks (sign pattern, which
  entries small, non-fork degree) toward a finite list of "generalized fork" families whose closure lemmas
  can be proven (by hand / SMT) => structure theorem => decidability in rank 4.
  Whitehead-style view: need "peak reduction above level f(invariants)"; true peaks exist below ~|Pf|.
- RANK 5, R=3, cap 160 (11.7 min): distinct classes 694000 (one merge vs cap 60), worst pass **70**
  (seed (-3,-2,-1,2,-3,-2,2,-2,-2,-3) <-> (-3,-2,2,2,-3,-2,2,-2,1,-3)), then 45,45,42,40,35,32,30.
  So P_5 = 1, 14, >=70 for R=1,2,3: ratio 5 from R=2 to 3 -- cubic (3.4x) or quartic (5.06x)? Unknown.
  Next: look at the pass-70 route to find the mechanism and build a family in R.
- Pass-70 route (rank 5, R=3) has 412 steps: several long periodic stages (period-12 words like
  (mu1 mu3)^3 mu2 (mu1 mu3)^3 mu4 shifting b_01 by -10 per period, b_12 by -+6), i.e. NESTED unwinding:
  a row grown linearly in one stage sets the number of periods of the next stage. Exponent in rank 5 is
  unknown (R^3 or R^4). Efficient algorithm must accelerate periodic affine stages (Euclid-style jumps).
- Now: census of large non-forks in rank 4 (src/e8_census.py): signature = small-pair graph + non-fork degree,
  and signature transitions along non-fork edges at large M.
- E8 census (R=3, cap 100, non-forks with M>=40: 242k non-forks total): MANY small-pair patterns occur:
  most common = Markov triangle (2,2,2 cyclic) + large row (68k; Farey-tree flats), then (1 & 2 disjoint),
  single 1, (0 & 2 disjoint), single 2, single 0, ... So large non-fork = SMALL CORE I (rank 2 or 3, entries <=2)
  + LARGE ROWS of outside vertices. Structure near such Q = mutation class of core with frozen rows + port moves.
  => hierarchy: rank-n infinity looks like lower rank cores with frozen rows.
- IDEAS recorded:
  * Peak lemma: pass <= T iff (roughly) no flat component above T with >=2 descending exits that is not
    reducible; true peaks exist at all scales (Kronecker traversal, z_btw ~ |Pf|) so bounds must be relative.
  * Fat-vertex contraction: Kronecker pair I -> single vertex; (d_a, d_b, z) behaves like a rank-3 quiver under
    port moves (d = x+y = #arrows between a and I at a port; |p+q| = d off-plateau). In the R=8 route
    d-heights are F_0:(16,2) -> F_1:(2,2) -> F_2:(2,16): F_1 is a VALLEY in d-potential although its M is high
    (offset Delta large). So fibre tree is rooted by d-potential (Euclid/Markov-like), and pass = traversal cost
    of root fibres ~ |Pf| + |z_out| - d_a d_b. Suggests sharp law: pass <= |Pf| + O(R).
  * Frozen-row equivalence contains orbit problems of cluster modular groups on tropical points; general-rank
    decidability may be genuinely hard (cf. Mikhailova: membership in subgroups of F2xF2 undecidable) -- speculative.
- Next: test pass vs |Pf| law on flood data (print pass-|Pf| stats).

## STOP POINT 2026-11-10 (usage limit reached)
State: nothing running in background; no code half-edited (flood.cpp untouched since last build).
Done this segment: E7b journaled; rank-5 R=3 cap-160 result (worst pass 70, 694000 classes);
pass-70 route inspected (412 steps, nested periodic unwinding); E8 census of large non-forks (src/e8_census.py).
NOT done / next steps, in order:
 1. Pass vs |Pf| test in rank 4: add a dump of all classes with pass > R to src/flood.cpp (after line 87:
    print pass + seed for every distinct rep), compute Pf = b01*b23 - b02*b13 + b03*b12 in Python, look at
    max and histogram of pass - |Pf| per R (conjecture: pass <= |Pf| + O(R); Pf=0 classes => linear pass?).
 2. Exact theory of Kronecker fibres: (d_a, d_b, z_out, z_btw, Delta); check that the fibre tree is rooted by
    the d-potential (unique descending port per non-root fibre) on flood data.
 3. Rank 5: extract the family behind the pass-70 class and measure growth in R (cubic vs quartic).
 4. Final honest report (proven / computed / conjectured).

## Resumed 2026-11-10 (later)
- Doing step 1: patch flood.cpp with env FLOOD_DUMP=1 -> print "D pass seed wit" for every distinct class with
  pass > R; then Pf statistics in Python (src/e9_pf.py).
- E9 (pass vs Pf, R=3..6): conjecture "pass <= |Pf| + O(R)" is FALSE. R=6: worst pass 66 has |Pf|=6; a Pf=0
  class has pass 51. R=5: worst 45 has Pf=5. So for R<=7 the worst classes use a DIFFERENT mechanism (small Pf),
  quadratic too (coefficient ~1.8); the Kronecker/Pf family 2R^2-3R-3 only wins from R=8.
  Next: look at the R=6 pass-66 route and the Pf=0 pass-51 route to identify the second mechanism.
- R=6 pass-66 route (12 steps): Kronecker pair {1,3}; A=(-6,-6,5,-6,-2,-6) -> 5 steps along the fibre to the
  port of vertex 0 (row slope d_0=1: (-6,5)->(4,-5)->...->(0,-1)), mu_0 at the port (peak M=66), mirror back to
  -A = A^op. Row of vertex 2 has slope d_2=12=2R: 6,6,18,30,42,54,66. So pass = 2R^2-R for R=4,5,6 (28,45,66 OK).
  This is the SINGLE-FIBRE PORT height (port at distance ~R/d_0, other row slope 2R). Question: why does the
  family A_R=(-R,-R,R-1,-R,-2,-R) not give 2R^2-R=91 at R=7 (flood max 79)? Checking A_R -> -A_R passes.
- A_R -> -A_R only works for R=3 (pass 3) and R=6 (pass 66) in the family (-R,-R,R-1,-R,-2,-R); the 2R^2-R port
  mechanism needs arithmetic coincidences; R=4,5 worst seeds are other arrangements. Both mechanisms cap at 2R^2.
- CORRECTION to "Lemma A'": 3-abundant non-forks are NOT always M-minimal in general: e.g. triangle (2000,501,10^6+5)
  (rank-3 fork) + 4th vertex attached acyclically with weights 3 is a 3-abundant non-fork far above anything.
  Phi contains chains where a rank-3 sub-triangle descends Euclid-style while the 4th vertex's row grows
  ("core large, row small" as well as "core small, row large"). The hierarchy is: Q_I moves in its own
  rank-|I| graph, rows follow. Experiments with R<=4 seeds did not see this (it needs unbalanced classes).
- NOTE (rigour): flood over the finite sublevel set {M<=L} is a PROOF for fixed pairs: pass(A,B) exact. So the
  listed P_4(R) values are rigorous LOWER bounds (computer-assisted); equality is conjectural (cap).
- Goal (P1): theorem "pass >= 2R^2-3R-3 for the family A_R=(-R,-R,R-1,-2,R-2,-R), B_R=(-R,-(R-2),2,-(R-1),R,-R)"
  for all R>=7: first check single-class floods for R=7..24, and size of the sublevel component.
- E10: pass(A_R,B_R) = 2R^2-3R-3 EXACTLY for every R=7..16 (rigorous per R by sublevel flood). Component of A_R
  in {M<L}: 29..135 quivers (unlabeled), only 7-14 NON-forks (even R: 7,8,9,10,11 for R=8..16; odd: 10..14).
  => symbolic proof for all R>=7 feasible: list the ~R/2+c non-forks below L as polynomial families in (R,t),
  check each neighbour is in the list, a fork, or has M>=L. Would give THEOREM: P_4(R) >= 2R^2-3R-3 (R>=7).
- Before investing: quick literature check (Ervin pre-forks/keys; any rank-4 algorithm known?).
- Literature check (web): rank-4 mutation equivalence is open; Ervin: no upper bound on pre-forkless part for n=4;
  Armstrong-Williams–Hirst–Jackson–Lee (2411.04209): mutation-acyclicity decidable for n=4 with weights <=2
  (computer-assisted) and "no practical algorithms for n>3"; Soukup (2306.03232) NP-hardness for some variants.
- **NEW DIRECTION (arithmetic / frames)**, written down before any computation:
  (a) For acyclic B_0: B_t = C_t^T B_0 C_t; c-vectors (Speyer–Thomas) = signed real Schur roots forming an
      exceptional sequence (+ Hom-orthogonality/sign conditions). So in the Euler lattice L=(Z^n, U_0) (U_0 unitriangular,
      B_0 = antisymmetrisation) a seed with quiver B' gives a basis whose Gram matrix is the unitriangular U'(B',pi)
      (entries -b' in the exceptional order pi). All bases with a given Gram matrix form a TORSOR under Aut(L)
      = integral isometries of the non-symmetric form, which commute with the Coxeter transformation
      c = -U^{-1}U^T => Aut(L) is tiny (units u of Z[c] with u*ubar=1; virtually <c> when c has eigenvalues
      lambda, 1/lambda, e^{+-i theta}, e.g. rank 4 Lorentzian). c = tau preserves quivers.
      => B' in Mut(B_0) iff one of FINITELY many (mod c) isometries has columns = real roots with S–T sign
      conditions (Igusa–Schiffler: unitriangular basis of real roots <=> exceptional sequence). Decidable
      (Grunewald–Segal for the isometry problem / lattice-point enumeration in a fundamental domain of c).
      Candidate acyclic B_0 for a mutation-acyclicity test: finitely many by the Alexander/Markov-type invariant.
  (b) For totally proper classes (Fomin–Neville COQs): mutation of a proper COQ at v = braid-type move in a FIXED
      bilinear lattice L=(Z^n,U): cut cyclic order at v: (v, B.., A..) [out-nbrs B before in-nbrs A];
      e_b' = e_b - chi(e_v,e_b) e_v, new order (B', v, A). Rotation (last -> first) = left mutation through e_n.
      So seeds <-> unitriangular bases ("frames") of L; seeds with quiver B' sit inside a torsor of Aut(L).
      => cluster modular group embeds in Aut(L) x finite (virtually abelian, small rank).
  (c) ANCHORED DESCENT idea: the arithmetic gives finitely many candidate target frames g (mod c); then decide
      realisability of g by descending the size of the relative frame g_t^{-1} g (Euclid-like, anchored — unlike
      M(B_t) it does not suffer from humps). Conjecture D': for seeds t != t' some mutation at t decreases
      |g_t^{-1} g_t'| (true for surfaces (Mosher), rank 2). If true: efficient algorithm (poly in log entries
      with acceleration on linear stages).
  Plan: E11 = implement proper cyclic orders, U, Alexander polynomial; check total properness and invariance on
  R=3 flood classes; count collisions of invariants between distinct classes. E12 = frames + descent test.
- E11 result (R=2 cap 30; R=3 cap 40), with MY naive properness test (every 2-path a->v->b clockwise):
  R=3: 1117 classes; 238 contain a quiver with no proper order; 582 mutation-acyclic (none of those has a non-proper quiver: consistent
  with Neville's theorem); BUT 93 quivers have several "proper" orders with different Alexander polys and 116 fully-proper classes
  have >1 Alexander value => my definition is too weak or "has a proper order" != "totally proper" (order must be transported by mutation).
  Among classes with one Alexander value: 763 classes, 412 distinct polys (collisions up to size 10; Q vs Q^op is one source).
- User says arXiv .tex sources can be downloaded. PLAN: fetch 2406.03604 (COQ), 2409.17832 (totally proper), 1203.0277 (Speyer–Thomas)
  into scratchpad dirs; read exact definitions (proper vertex, wiggle, COQ mutation, what is conjectured about congruence of U).
- THEORY NOTES (thinking, unverified):
  * product of reflections in a basis with unitriangular Gram U' is automatically c = -U^{-1}U^T (in right convention), so
    g in X(U') = {g: g^T U_0 g = U'} has columns forming an exceptional sequence iff columns are real roots (Igusa–Schiffler, Hubery–Krause).
  * tau acts on windows by c => realisable set is c-stable; cluster automorphism group of wild acyclic = tau^Z x Aut(Q) (ASS)
    => realisable g = finitely many c-orbits.
  * If the symmetrised form is LORENTZIAN (signature (n-1,1)): c is loxodromic, centraliser in the discrete group O(L) is virtually <c>
    => X(U')/<c> FINITE and effectively enumerable (normalise g y'^+ = a y^+ with 1<=|a|<lambda; rest compact).
    ==> membership in Mut(B_0) decidable for acyclic B_0 with Lorentzian Tits form (any rank), and mutation-acyclicity decidable when the
    form of U' is Lorentzian (candidate acyclic B_0 have bounded entries: n - tr(U^{-1}U^T) = sum P_ij A_ij >= sum a_ij^2).
    Non-Lorentzian (e.g. path with weights >=4 in rank 4: signature (2,2)): Aut(U_0) can have rank 2; need extra finiteness argument.
  * Complexity: finding g = similarity of integer matrices + relative norm equation (principal ideal problem flavour) -> decidable, not efficient.
    Efficient route would be "anchored descent" (size of relative frame decreases) once the frame is known.
  * TESTS to run (E12): BFS seeds of acyclic B_0 with C-matrices; check C^T U_0 C unitriangular for the proper order; for seeds with equal
    labelled quiver check C_t' C_t^{-1} in <c> x Aut; test descent: every non-initial seed has a neighbour with smaller |C|_1 (or |G|_1).
- Read COQ paper source (2406.03604, scratchpad/ax_coq/COQ-9.tex). Facts:
  * proper COQ = every vertex proper in SOME wiggle-equivalent ordering (not one ordering for all) -> my proper_orders is right only
    for complete quivers; totally proper = whole proper-mutation class proper (ordering transported), unique if it exists.
  * They state: "not aware of algorithms for detecting integral congruence"; OPEN Problem: is the integral congruence class of the
    unipotent companion a complete invariant for totally proper COQs?  OPEN Problem: can a signed-braid orbit contain >1 mutation
    class of totally proper quivers?  n=3: braid orbit <=> mutation equivalence (their Thm).
  * Their rank-4 "collision": Q1 = [0,-2,-18,21; 2,0,-13,-9; 18,13,0,-6; -21,9,6,0], Q2 = [0,-2,-9,23; 2,0,-15,-10; 9,15,0,-6; -23,10,6,0]
    mutation-inequivalent, both totally proper, cosquares U^{-T}U conjugate in GL_4(Z) (Magma; conjugator has thousands of digits).
    Whether U_Q1 ~ U_Q2 (integral congruence) is not decided there.
- IDEA (E13): decide integral congruence for that pair by number theory:
  K = Q[x]/(charpoly of cosquare C), sigma: x -> 1/x, F = fixed field. Z^4 with C_i  <->  fractional ideal I_i; form chi_i(a,b) = Tr(kappa_i sigma(a) b).
  U_1 ~ U_2 over Z  <=>  exists alpha: alpha I_2 = I_1 and alpha sigma(alpha) = kappa_2/kappa_1.
  Given one alpha_0 (conjugacy), need s = kappa_2/(kappa_1 N(alpha_0)) in N_{K/F}(units of multiplier ring).  Finite test in unit groups
  (PARI/GP: bnfinit, bnfisprincipal, units; logs for huge elements).  If congruent -> counterexample to their Problem; if not -> the
  first rigorous non-congruence + a practical congruence algorithm (regular semisimple case).
  Next: get PARI via nix; verify cosquare convention against their displayed matrices.
- E13 first run (PARI 2.17.3 via nix: /nix/store/qxdqx3jxxnq687hcs9x7kxfhhshhg7jx-pari-2.17.3/bin/gp; script src/e13_congruence.gp):
  cosquares reproduce the paper's matrices (convention U = I + strict upper of displayed B).
  f = x^4 - 3701x^3 + 186329x^2 - 3701x + 1 irreducible, K TOTALLY REAL (signature (4,0)) => unit rank 3 (my script assumed 2: lattice
  test was malformed), class group [2,2], index [O_K:Z[x]] = 423 but both lattices are O_K-ideals; I1/I2 principal; alpha_0 has ~450 digits;
  s = kappa_2/(kappa_1 N(alpha_0)) has unit exponents [0,2,0,0] = those of N(fu2) => s = N(fu2) => CONGRUENT (if script right).
  !! Potential answer (negative) to the Fomin–Neville Problem "is integral congruence class of U a complete invariant for totally proper COQs".
  MUST VERIFY by explicit certificate: g = alpha(C1) Kr1 Kr2^{-1} with alpha = alpha_0 * fu2; check g integral, det ±1, g^T U1 g = U2
  (independently in Python big ints). Also re-verify Q1 !~ Q2 (finite forkless parts) and total properness with my own code.
- E13 RESULT (2026-11-10): fixed script (general unit rank, explicit certificate). For the Fomin–Neville 4-vertex pair:
  unit rank 3, s = N(fu_2); alpha = alpha_0*fu_2; g = alpha(C1) Kr1 Kr2^{-1} is INTEGRAL, det 1, g^T U1 g = U2 (checked in gp);
  entries up to 433 digits. Certificate saved: out_e13_FN_certificate.txt.
  => U1, U2 integrally congruent although Q1 !~ Q2 (paper) and both totally proper (paper) => NEGATIVE answer to their Problem
  (rem:conj-class-for-tp-determines-mut-class), modulo independent verification.
  PLAN now: (1) independent Python big-int check of the certificate; (2) own-code check Q1 !~ Q2 (forkless part finite; tree argument)
  and total properness on the forkless part (transport proper order, all vertices proper); (3) search for a SMALL counterexample among
  mutation-acyclic classes (acyclic quivers up to reflections; Euler forms isometric but not reflection-equivalent);
  (4) braid-orbit question for the pair; (5) final report + memory update.
- certificate independently verified in Python (src/e13_verify.py): det g = 1, g^T U1 g == U2 True. Next: re-read paper lines 6945-7030 for exact claims; own-code inequivalence check.
- plan: grep paper for the fork/vortex-free total properness statements; then write src/e13_forkless.py (non-fork BFS for Q1,Q2; canonical comparison; transport proper orders).
- writing src/e13_forkless.py: labelled non-fork BFS from Q1 and Q2 (fork test = qm.fork_points), check complete + vortex-free + proper order + transport of order under proper mutation; compare canonical forms.
- OWN-CODE CHECK (src/e13_forkless.py): Q1 and Q2 each have a 4-element forkless part (path of 4 non-forks, 10 fork neighbours each whose
  point of return = mutated vertex), all complete, abundant, vortex-free, unique proper cyclic order, proper mutation transports the order;
  forkless parts disjoint (also up to opposite) => Q1 !~ Q2 (Warkentin tree argument), totally proper by FN Thm th:completeVF.
  ==> VERIFIED: U_{Q1} ~ U_{Q2} integrally congruent, Q1, Q2 totally proper and mutation-inequivalent. Negative answer to FN Problem
  rem:conj-class-for-tp-determines-mut-class.
- NOTE: explicit g cannot be small: Aut(U1) = norm-one units, rank 2, regulator of K ~1.4e8 => logs of generators in the thousands.
  (could minimise over the coset by a 2-dim CVP in log space; to do if cheap.)
- NEXT (E14): second FN Problem (problem:braid-orbit-totally-proper): is U2 in the B_4^± orbit of U1? Flood the braid orbit of U1 by
  max-entry level (C++; state = 6 upper entries mod 8 sign patterns; moves sigma_i^{±1}); targets = companions of the 4 non-forks of Q2's
  class with all 4 cuts. Braid move: (e_i,e_{i+1}) -> (e_{i+1} - u e_i, e_i), u = U_{i,i+1}; inverse (e_{i+1}, e_i - u e_{i+1}).
  Path, if any, must be long (frame entries ~10^400): flood by level does not care about length, only about the cap.
- THEN (E15): census of acyclic rank-4 quivers up to reflections with equal Coxeter polynomial -> congruence tests -> small counterexample?
- braidflood sanity: orbit of U1 under cap 300 has only 162 nodes (sparse!) -> rewrite with priority queue + int64/__int128 so caps up to 1e15 are possible.
- braidflood v2 sanity OK (all 16 companions of Q1's class reached by level 123; orbit size ~0.84*L). Now run U1 -> targets of Q2 class, cap 1e7 then higher.
- E14 result so far: braid orbit of U1 flooded to cap 1e7 (8.3M nodes, count ~0.83*L): NO companion of Q2's class found.
  Evidence that U2 is congruent to U1 but NOT in its B_4^± orbit (so this pair does not settle FN's second Problem; braid orbit strictly
  finer than congruence here).
- IDEA (E14b, rigorous non-membership test): frames mod m. Orbit of I under B_4^± acting on X_m = {g in GL_4(Z/m): g^T U1 g unitriangular}
  (g -> g*E_i(u), u = (g^T U1 g)_{i,i+1}; sign flips) is finite (|X_m| ~ m^6). If U2 in orbit over Z then some frame a*g0, a in Aut(U1),
  lies in the orbit, hence its reduction is in Orb_m. Aut(U1) = <-1, C1, A3 = fu_3(C1)> (norm-one units: N(fu_1)=N(fu_3)=1, fu_1 = x^-1).
  If Orb_m ∩ (Aut(U1) g0 mod m) is empty for some m => PROOF that U2 is not in the braid orbit. Export C1, A3, g0 from gp; BFS in Python.
- gp export done (out_e14_aut.txt): Aut(U1) = <-1, C1, A3>, A3 = fu_3(C1) has entries with up to 9995 digits (!), C1 4 digits.
  Now src/e14b_modm.py: BFS orbit of I mod m (states = frames mod column signs), compare with coset {C1^k A3^l g0}.
- E14b result: mod m = 2,3,4,5,7,8,9: mod-m braid orbit of the standard frame CONTAINS the whole coset Aut(U1) g0 -> no congruence
  obstruction; non-membership of U2 in the braid orbit of U1 stays "computational evidence up to cap 1e7" only.
- THEORY NOTES (thinking, 2026-11-10):
  * C-matrix realisability = 2-term simple-minded collection: columns = -[Y_j] (first, in exceptional order) then +[X_i]; conditions:
    real Schur roots, unitriangular Gram (=> product of reflections = c => exceptional by Hubery–Krause/Igusa–Schiffler),
    U' entries within the Y-block and within the X-block <= 0 (Hom-orthogonality), signs of columns. Along a c-orbit a transjective column
    changes sign exactly once, a regular one never => realisable k form an interval.
  * Lorentzian case: Aut(U_0) = centraliser-type group, virtually <c> (c loxodromic, discrete group) => finitely many c-orbits to test.
  * (2,2) case: Aut(U_0) has rank 2; positivity of columns confines a = c^k b^l to the two sectors where the Perron eigenvectors y^± dominate
    (other eigenvectors of c have mixed signs since killed by the positive left eigenvector) but those sectors are infinite: need the
    real-root condition to cut down -> no effective bound yet.  Recursion idea: after a tau-shift a cluster-tilting object with a
    transjective summand contains P_i[1] => reduces to rank n-1 with one frozen vertex; purely regular tilting objects (Baer) remain.
  * NEW QUESTION (cheap, maybe striking): Q^op has Euler matrix U^T. For acyclic Q not reflection-equivalent to Q^op (rank 3 with
    distinct weights!) is U integrally congruent to U^T? If yes: a RANK-3 (tiny) counterexample to the FN Problem. Over fields A ~ A^T always.
    Test by brute force (E15a) before the rank-4 census (E15).
- E15a result (brute force, box 25): rank 3 acyclic (x,y,z): E ~ E^T found only when Q ~ Q^op anyway ((1,2,0),(1,2,1),(1,1,2));
  for distinct weights ((1,2,3),(2,3,4),(2,3,5),(3,4,5), all rotations) no frame in the box. No rank-3 counterexample (not a proof).
- E15 plan: rank-4 acyclic census, weights <= W. (a) braid-orbit flood from each reflection class, dump acyclic-type states
  (some sign pattern makes all strict-upper entries <= 0), map to reflection classes: two classes in one B_4^± orbit would answer
  FN's SECOND problem (mutation-acyclic => totally proper). (b) congruence tests inside Coxeter-polynomial buckets (gp when irreducible).
- E15(a) W=2 cap 30: 100 reflection classes, no capped braid orbit meets 2 classes. Running W=2 cap 150, W=3 cap 80 (background-safe timeouts).
- E15(a) results: W=2 (100 classes) cap 3000, W=3 (631 classes) cap 400: NO capped B_4^± orbit meets two reflection classes
  (max orbit 584k nodes). Supports "braid orbit separates mutation-acyclic classes" (FN second Problem: no counterexample here).
- E15(b) now: bucket classes by Coxeter polynomial, run number-theoretic congruence test on pairs (irreducible case), generalise gp
  code: congrU(U1,U2), arbitrary cyclic vector, iferr wrappers. Q vs Q^op (U vs U^T) pairs are included automatically.
- E15(b) W=2 gp run in background (task bx7xv4en1; output out_e15b_W2.txt); slow (>10 min?) - check which bucket is slow.
- USER (2026-11-10 evening): 'please continue to work on this throughout the night' -> keep going autonomously; journal as I go.
- STOPPED HERE (usage limit reached, 2026-11-10). State:
  * DONE+VERIFIED: FN 4-vertex pair has integrally congruent unipotent companions (certificate out_e13_FN_certificate.txt, checked in
    gp and src/e13_verify.py); own-code check of inequivalence + total properness (src/e13_forkless.py).
  * E14: U2 not found in B_4^± orbit of U1 up to cap 1e7; no mod-m obstruction for m<=9 (evidence only).
  * E15(a): acyclic rank-4 census W<=2 (cap 3000), W<=3 (cap 400): no braid orbit meets two reflection classes.
  * E15(b) W=2 UNFINISHED/UNRELIABLE: out_e15b_W2.txt has 2 'unhandled(-2)' pairs (an error inside congrU, cause not diagnosed) and
    the final summary line must be re-read; the run was very slow (a bnfisprincipal blew the stack to 4GB) -> needs debugging.
  * TODO: debug E15(b); W=3 buckets; E12 frame checks; write-up of Lorentzian decidability sketch; final report; memory update done.

## 2026-11-11 — resumed
- Plan: (1) debug E15(b) (errors inside congrU on 2 pairs; slowness); (2) W=3 buckets; (3) E12 frame checks; (4) Lorentzian
  decidability: test implementation; (5) final report.
- E15(b) bug found: "s not a unit" for [0,0,2,1,1,1] vs [1,0,1,1,1,1]. Cause: my check "lattice is an O_K-ideal" was vacuous
  (idealhnf on a square matrix ASSUMES a Z-basis of an ideal). Here index[O_K:Z[x]]=8 and the lattice has non-maximal multiplier ring.
- FIX (congrU v3, general multiplier ring, f irreducible): It_i = O_K*Lambda_i; alpha_0 with alpha_0 It_2 = It_1 (else not congruent);
  candidates alpha = alpha_0*u, u in O_K^×. BFS the (finite) orbit of Lambda_2 under O_K^× (generators fu_j^{±1}, zeta), transversal +
  Schreier generators of H = Stab(Lambda_2) = O^×. Need T = alpha_0^{-1} Lambda_1 in the orbit (via u_0), then h in H with
  N(h) = s0 = kappa_2/(kappa_1 N(alpha_0 u_0)) (s0 is a unit of O by unimodularity) -> integer lattice membership. Certificate verified at the end.
- congrU v3 works: FN pair still congruent (certificate), the two W=2 pairs now decided NOT congruent. Rerunning W=2, then W=3 buckets.
- E15(b) RESULTS: W=2: 100 classes, 28 buckets, 32 pairs: 23 NOT congruent, 9 unhandled (reducible f), 0 congruent.
  W=3: 631 classes, 199 buckets (180 irreducible), 457 pairs: 410 NOT congruent, 47 unhandled, 0 congruent.
  => for small acyclic rank-4 quivers the congruence class of the Euler form separates reflection classes in every decided case
  (in particular U !~ U^T when Q !~ Q^op). The FN counterexample lives in the non-mutation-acyclic, totally real (2,2) world.
- Running W=4, W=5 in background (out_e15b_W4.txt, out_e15b_W5.txt). Then: local (mod m) tests + box search for the reducible pairs.
- (resume) checking W=4/W=5 background census outputs; next: reducible-f pairs via local/box tests.
- !!! W=4 census: "classes 2625 buckets 854 (797 irreducible) pairs 2600 congruent 10 not congruent 2401 unhandled 189".
  10 CONGRUENT pairs of acyclic rank-4 quivers in different reflection classes -> inspect, verify independently.
- Analysis of first W=4 congruent pair a=[0,1,3,4,1,1], b=[0,1,4,3,1,1]: same underlying weighted graph (relabel 0<->1, 2<->3),
  orientations differ; by hand: relabelled Q_a -> flip sink 2, flip sink 3 -> exactly Q_b^op. So Q_a ~ Q_b^op and the congruence says
  U_b ~ U_b^T over Z while Q_b !~ Q_b^op (Pretzel flow invariants (+1,+1) vs (-1,-1), trivial weighted-graph automorphism group).
  TYPE (B) counterexample: acyclic Q with Euler form integrally congruent to its transpose but Q not mutation equivalent to Q^op.
  g tiny (entries <= 7): human-checkable. TODO: check all 10 (and the 66 at W=5) are of type "Q vs Q^op"; check what FN say about Q^op.
- reading COQ-9.tex sec:opposite (lines 5316-5530) to see what FN say about Q vs Q^opp and transposes
- FN paper sec:opposite: they know rank-3 cyclic {4,5,7} has cosquare ~ transpose with Q !~ Q^opp; Remark: no acyclic 3-vertex example known. So type (B) = known caveat ('up to opposites'), my acyclic rank-4 examples are new instances; must check whether ALL W<=5 congruent pairs are of opposite type (script e16_opptype.py).
- !!!! W=5 census (still running): besides 72 opposite-type pairs there are 11 GENUINE pairs (not same class, not opposite), e.g.
  a=(0,0,3,5,0,5) [tree: 1-5->2-5->3<-3-0] vs b=(0,0,3,5,1,3) [triangle 1,2,3 weights 5,1,3 + pendant 0->3 x3]: different underlying graphs,
  certificates verified in Python (e16_opptype.py). Acyclic => totally proper (to check in FN) and CK2 => not mutation equivalent.
  MUST double check sign convention of the unipotent companion (I - N(a) vs I + N(a) are not congruent by signs unless bipartite):
  look at coq.py unip + paper definition.
- reading COQ-9.tex def of unipotent companion (1680-1760) and coq.py
- checking paper's sign convention for b_ij and 'proper' (grep exchange matrix def, proper vertex def)
- reading lines 222-236, 625-680, 2200-2215 of COQ-9.tex for conventions
- conventions confirmed: b_ij>0 <=> i->j, U_ij=-b_ij (i<j), proper = every i->j->k clockwise; acyclic+topological order => U = I - N(a) (Euler form). Now grep 'acyclic' + 'totally proper' statements.
- FN line 8746 cites "Mutation-acyclic quivers are totally proper" (Neville). So acyclic census pairs are totally proper COQs. 
  GENUINE collisions at W=5 are therefore small counterexamples to the congruence Problem (even up to opposites), human-checkable.
- NEXT: (1) are these pairs in one B_4^± orbit? (braidflood with targets) -> would answer FN's SECOND problem positively.
  (2) wait for W=5 census to finish; list all genuine pairs with g; find the smallest; write note.
- running braidflood from U_a (a=(0,0,3,5,0,5)) with targets b=(0,0,3,5,1,3),(0,0,3,5,3,1), cap 1e5
- braidflood: U_b NOT in B_4^± orbit of U_a up to cap 1e5 (3344 nodes). Re-reading FN eg:9-vertex-trees + collision remark to state novelty accurately.
- FN Example eg:9-vertex-trees: three pairs of 9-vertex tree quivers have GL-conjugate cosquares; "We do not know whether these quivers are
  distinguished ... by the integral congruence classes of their unipotent companions". => second target: decide congruence for those
  three pairs (f reducible/cyclotomic factors, maybe non-semisimple => need extension of the method). Reading the figure source now.
- PLAN E17 (general congruence test, semisimple reducible case). V = (+) V_p over irreducible factors p of charpoly(C), chi-orthogonal.
  * p = x-1: V_1 = ker B, chi symmetric there; if definite: qfisom/qfauto (finite). (trees: chi(v,v)=|v|^2 on ker Adj => definite)
  * p self-reciprocal deg>=2 mult 1: number field component (Lambda_j in K_j, kappa_j), isometries = alpha_j* . Aut_j,
    Aut_j = {h in Stab(Lambda_j) : h sigma(h) = 1} (kernel of norm on Schreier generators' exponent lattice).
  * glue: L_(+) = (+) (L cap V_p) subset L, index N. Gamma = prod Aut_j x Aut(G) acts on subgroups of (1/N)L_(+)/L_(+) = (Z/N)^n;
    BFS orbit of L^(2) (mod N), look for phi_0^{-1} L^(1). Found => certificate g = phi_0*gamma (verified exactly). Not found => not congruent
    (rigorous modulo bnf GRH unless bnfcertify).
  Targets: FN's three 9-vertex tree pairs (open question in their Example eg:9-vertex-trees), and the reducible census pairs.
- viewing rest of e13_congruence.gp (lines 60-110) to reuse in e17
- wrote src/e17_congr_general.gp (congrG). Testing: FN pair, a W5 genuine pair, and reducible census pairs.
- congrG tests OK: FN pair congruent (433 digits), W5 genuine pair congruent (same g), reducible examples decided (T3: symmetric parts differ;
  T4: glue orbit excludes), self-test finds isometry.
- E17a: FN's three 9-vertex tree pairs (Figure 9-vertex-trees-3). Encoding (path vertices 1..k, extra after):
  pair1: L = star centre c with 3 leaves + arm of length 5;  R = path of 6 with pendants at positions 2,4,5.
  pair2: L = path of 6, at vertex 2: a pendant and a 2-branch;  R = path of 6 with pendants at 3,4,5.
  pair3: L = path of 5, at vertex 2: a pendant and a 3-branch;  R = path 1-2-3-4-5-6 with pendant at 2 and a 2-branch at 3.
- E17a results: pair1 NOT congruent (definite ternary lattices ker B differ) ; pair2 NOT congruent (norm equation in degree-8 component,
  bnfcertify on); pair3: my encoding of the right tree has a different Alexander polynomial than the paper states -> find which 9-vertex
  tree is cospectral to the left one (script e17b_trees9.py: enumerate 47 trees, group by Coxeter/Alexander polynomial).
- e17b_trees9.py: 47 trees, 5 collision pairs (matches FN). Pair 3's right tree in the TeX figure (as I parse it) is not the tree cospectral
  to the left one; the unique cospectral partner is B = centre with branches (v+2 leaves),(v+2 leaves),(path of 2). Using B.
  Rerunning pair 3 with B, plus the two other collision pairs (FN: cosquares not conjugate) as sanity checks.
- E17a/b RESULT: all five 9-vertex tree collision pairs are NOT integrally congruent (bnfcertify on):
  FN pair A (t-1)^3*sextic: definite ternary lattice (ker B, chi) differs; FN pair B (octic): unit norm equation unsolvable;
  FN pair C ((t^4+2t^3+2t+1)(t^2+1)(t-1)^3): definite ternary lattice differs. => answers the question in FN Example eg:9-vertex-trees:
  YES, these tree quivers are distinguished by the integral congruence class of U.
- Observation: U unimodular "Seifert matrix"; cosquare = monodromy, Alexander module; congruence class = isometric structure / Blanchfield form
  (Levine, Trotter, Stoltzfus, Bayer-Fluckiger). Levine-Tristram signatures sign((1-w)U+(1-conj w)U^T) are real congruence invariants.
- Now: independent cross-checks of the negative answers: (i) Gram matrices of ker Adj lattices for pairs A, C; (ii) Levine-Tristram
  signature functions for pair B (if they differ: elementary proof over R).
- cross-checks: pair A kernel lattices [[2,1,1],[1,2,1],[1,1,4]] vs [[2,0,1],[0,2,0],[1,0,3]] (norm-2 pairs 3 vs 2) ; pair C
  [[2,1,1],[1,3,1],[1,1,3]] vs [[2,0,-1],[0,2,-1],[-1,-1,4]] (norm-2 pairs 1 vs 2) => elementary proofs. Pair B: kernel lattices both <2>,
  Levine-Tristram signatures equal => obstruction is arithmetic (unit norm equation in the degree-8 field). Looking at it in detail
  (is s a norm of a unit of O_K? of an element? local obstruction?) for an independent check.
- pair B field: disc -2^18*7*17^2, Z[x] maximal, h=1, signature (2,3), units: N(fu_1)=1, N(fu_j)=fu_j^2 (j=2,3,4), s = -fu_2^2*fu_4 (exps [0,2,0,1,1]).
  Both lattices principal O_K-ideals => invariant is class of kappa in O_{K+}^x / N(O_K^x). Checking local norm conditions (nfhilbert of s vs y^2-4
  over K+ at primes above 2, 7) to see whether there is a p-adic (elementary) obstruction or a same-genus phenomenon.
- pair B: s = -fu_4^{-1} (mod norms), totally positive, but NOT a norm from K even as an element: Hilbert symbol (s, y^2-4) = -1 at the prime
  over 2 and at one prime over 7. => U_L, U_R of pair B are not congruent even over Q_7 / Q_2 (hence not over Q).
  Independent elementary check to try: Hasse invariants of the symmetric parts U+U^T (= 2I - Adj for trees) at p=2,7.
- pair B: Tits forms U+U^T (det -28, sign (8,1)) have Hasse invariants at (2,3,7,17): [1,1,1,1] vs [-1,1,-1,1] => not rationally equivalent
  => elementary proof that pair B is not congruent (independent of the number field code). TODO python cross-check (e17_verify_trees.py).
- reading FN Remark rem:congruence-AB to see what they say about congruence classes of A=U+U^T and B.
- FN Remark rem:congruence-AB: they say congruence classes of A_Q, B_Q retain much less info than U_Q. (Note: for tree pair B the Tits form A=U+U^T alone already separates over Q.)
- now: check W=5 census status (gp pid 198363), rerun e16_opptype on out_e15b_W5.txt.
- W=5 census FINISHED: classes 8345, buckets>=2: 2595 (irreducible f: 2480), pairs 11356, congruent 93 (82 opp-type, 11 GENUINE, all certs re-verified in python), not congruent 10710, unhandled 553.
  genuine families (up to opposite): {(0,0,3,5,0,5),(0,0,3,5,1,3)}, {(0,0,4,5,0,5),(0,0,4,5,1,3)}, {(0,1,4,5,5,0),(0,1,4,4,1,3)}, {(0,3,4,5,1,1),(0,1,5,4,3,1),(1,0,3,5,0,2)}, {(0,2,5,5,4,0),(1,2,4,4,0,1)}
- next: decide the unhandled pairs with congrG (script e17c_unhandled.py -> gp). First look at return codes -1/-2 and the output line format.
- reading e15b_gen.py to write the congrG variant
- writing src/e17c_gen.py: reruns 'unhandled' census pairs with congrG (iferr -> -2); output out_e17c_W<k>.txt
- e17c W2: 9/9 not congruent; W3: 47/47 not congruent (congrG; fast - spot check verbose). running W4, W5.
- e17c W4: 189/189 not congruent. W5: 1 congruent, 532 not, 20 unhandled -> inspect.
- W5 e17c: new CONGRUENT [0,2,4,5,1,1]~[0,1,5,4,2,1] f=(x^2+4x+1)(x^2+52x+1), small g (2 digits) -> classify opp/genuine with e16.
  unhandled(-1): 11 pairs with f=(x+1)^2*(quadratic): non-semisimple Jordan block J_2(-1). Plan: add case to congrG:
     V=ker(C+1)^2 rank 2, form M = S + A, S sym rank 1, A skew nondeg; adapted basis (k,k') with k = ker S: M' = [[0,a],[-a,c]];
     invariants (|a|, c); isometry group = <-1, [[1,1],[0,1]]> (in adapted basis).
  unhandled(-2): 10 pairs irreducible f, error inside congrU/congrG -> find the error.
- new congruent W5 pair is opp-type. t18 error was stack (no parisizemax in test); rerun with parisizemax to see the real -2 error
- bnfisprincipal overflows instantly even at 8GB for f=x^4+237x^3-251x^2+237x+1: suspect huge regulator; check bnf.reg/no and compact-representation flag
- field has h=924, reg 60, small units; so overflow is elsewhere (non-maximal order? bad idealhnf input?) -> read compiso
- debug: call bnfisprincipal(bnf,J,0) first (class only) then generator; test on failing pair
- cause of -2: bnfisprincipal(bnf,J,3) overflows when J is NOT principal with big class group (h=924; class of J = 836 mod 924). Fix: test class with flag 0 first. Patch compiso in e17 (and congrU in e13 for consistency).
- patch e13 too (variable r); then rerun e17c W5 and add J_2(-1) case
- adding J_2(-1) case to congrG (function j2neg(U,C) returns [B', a, c])
- W5 unhandled now fully decided by congrG: 3 congruent / 550 not / 0 unhandled. classify the 3.
- COMPLETE W<=5 acyclic rank-4 census (after congrG): 8345 reflection classes; 11356 pairs with equal Alexander polynomial; 96 congruent (85 opposite-type, 11 genuine), 11260 not congruent, 0 undecided.
  (bugfix: bnfisprincipal flag 3 overflowed on non-principal J with h=924 -> test class first. new case J_2(-1) in congrG.)
- IDEA (E18) "Theorem A": for ACYCLIC Q_a, Q_b: U_b in B_n^± orbit of U_a  ==>  Q_a, Q_b reflection-equivalent (so mutation equivalent).
  Proof sketch: (1) transitivity of braid group on complete exceptional sequences of kQ_a (Crawley-Boevey, Ringel) => U_b = Gram matrix of a complete
  exceptional sequence F in D^b(kQ_a) with chi(F_i,F_j) = -b_ij <= 0 (i<j).  (2) hereditary => Hom^*(F_i,F_j) in ONE degree d_ij, odd if b_ij != 0.
  (3) parity => A_inf Ext-algebra E of +F_i is formal with rad^2=0 (every m_r lands in even degree, E_ij is in odd degree).
  (4) Koszul dual = graded path algebra Lambda of Q_b with arrows in even degrees, zero differential; D^b(kQ_a) = perf(Lambda).
  (5) if the degree cocycle on the graph of Q_b is nontrivial: after source/sink reflection moves (preserve everything) a chordless cycle has unique
      source s / sink t and two directed paths s->t of different degree => exceptional pair of projectives with Hom^* in two degrees: impossible in hereditary.
      so cocycle trivial => Lambda = kQ_b ungraded => D^b(kQ_a) = D^b(kQ_b)  (6) Happel => reflections.
  Consequences: (a) congruent-but-inequivalent acyclic pairs are NOT in one braid orbit (braid orbit strictly finer than congruence class);
  (b) a B_n^± orbit contains at most one mutation class of mutation-acyclic quivers (partial NO to FN Problem 2), given FN's thm that proper mutations stay in orbit.
  Also noted: braid-orbit invariant = reflection group W=<s_{e_i}> in GL_n(Z); for genuine pair W_a right-angled, W_b has order-3 element => quick proof not same orbit.
  TODO: check FN's definition of the B_n^± action and what they already say about exceptional sequences/acyclic case.
- reading FN sec:bondal (lines 7422-7500) and sec:bondal-to-proper-mut (7849-8070) for the definition of the B_n^± action and Problem 2 context
- FN def:Bn-action: sigma_k(U) = G U G^T, G = s_k(I - u_{k,k+1}E_{k+1,k}) = Gram of (.., e_{k+1}-u e_k, e_k, ..) = K_0 shadow of left mutation. OK. Now read B^± def and Problem 2 context.
- reading FN: def of B_n^± (rho_i), Prop pr:B-orbit-of-COQ, Cor cor:braid-orbit-via-mut
- FN framework checked: B_n^± = B_n x| {±1}^n, sigma_k = lattice mutation; Problem 2 as stated; Cor: B^± orbit = proper mutations+reversals+wiggles. Theorem A applies verbatim.
  refined proof notes: Step 1 needs only existence of mutations (induct on braid word; signs via rho_i). Step 4 w/o Koszul duality: E = R+V trivial A_inf (parity),
  Lambda = graded path algebra with arrow degrees 1-d_ij (even), its simples have the same A_inf Ext-algebra => D^b(kQ_a) = perf(Lambda), F_i <-> S_i.
  Step 5: cocycle class [d-1] in H^1(graph) is invariant under source-reflection move (F_1 -> end, others L_{F_1}); nontrivial => chordless cycle Z with nonzero sum;
  inside thick(F_Z) = D^b(H_Z) flip to unique source/sink => projectives P_s,P_t of Lambda_Z: Hom^* in two degrees, contradiction (exceptional pairs in hereditary: one degree).
- SANITY TEST plan (E18a): braidflood from small acyclic U_a (rank 4, non-tree), dump all 'obtuse' orbit elements (exists sign vector making all u_ij <= 0),
  check each is the Euler matrix of a reflection of Q_a (same weighted graph + flip-equivalent). Look at braidflood.cpp first.
- E18a: braidflood has DUMP_ACYC mode already. writing src/e18a_orbit_acyc.py: for each test quiver run flood (cap, limit), collect obtuse orbit elements, compare refl_class with seed's.
- E18a sanity test (cap 300, 16 seeds incl. non-tree, opp/genuine pair members): all obtuse orbit elements are reflections of the seed. consistent with Thm A.
- check FN: uniqueness of totally proper cyclic ordering (up to wiggles)?
- plan now: (1) write docs/note-braid-orbit-acyclic.md (Thm A full proof via directed A_inf cat / twisted complexes, + Lorentzian Coxeter cross-proof idea), (2) fix e17a, (3) memory, (4) counterexample note, (5) report. New cross-check idea: in Lorentzian case W acts discretely on H^{n-1}; obtuse root basis generating W = chamber walls => conjugate to simple system => Eriksson-Eriksson (conjugate Coxeter elts <=> reflection-equivalent orientations) gives Thm A independently.
- grep FN labels for citing (acyclic totally proper; braid orbit cor; problem 2)
- reading FN lines ~7084 (Seven acyclic), 7855 (braid vs COQ mut), 7990-8080 (orbit cor + Problem)
- grep FN: mutation-acyclic totally proper statement
- reading FN rem:atp + bib entry for 'Mutation-acyclic quivers are totally proper'
- Thm A proof cleaned (in head, to be written to docs/note-braid-orbit-acyclic.md):
  * cycle step w/o computing in Tw by hand: perf(Lambda), Lambda = graded path algebra of Q_Z with arrow degrees 1-d (even), d=0.
    Simples of Lambda = full exc. collection with single odd degrees d => by the SAME parity argument its A_inf cat is the trivial one
    A(Q_Z,d) => thick(F_Z) ~ perf(Lambda) with F_v <-> S_v (Bondal-Kapranov/Keller). Then (e_t Lambda, e_s Lambda) is an exc. pair with
    Hom^* = span of paths s~>t, in 2 degrees if the two sides of the cycle have different degree sums => contradiction with
    single-degree lemma in D^b(H) (exc objects = shifted exc modules).  No need for C-B/Ringel perpendicular category.
  * class [delta] = -[indicator of Hom-type edges] : purely module-theoretic meaning (Hom-type edges fwd = bwd on every cycle).
  * last step: Happel (derived equivalent hereditary => reflections) via sections of ZQ in the transjective component.
- next: quick web search for Happel citation + novelty check (2-3 searches max).
- web: Happel thm confirmed as standardly cited (kQ, kQ' derived equiv <=> finite seq of reflections; e.g. cited in arXiv 1102.4108, 1101.3675). Novelty search #1: nothing found on braid-orbit => mutation class for acyclic; FN problem still listed open. One more search for follow-ups 2025-26.
- web #2: no follow-up found on FN Problem 2 (2409.17832 revised Oct 2025: mutation-acyclic => totally proper + Markov-type invariant). Reading FN example eg:proper-COQs-congr-but-mut-inequiv to see if orbit contains an acyclic quiver.
- re-reading journal entries on Lorentzian decidability / (2,2) finiteness before writing notes
- reading journal lines 336-352, 370-380, 445-455, 486-492
- Decided plan: A. write docs/note-braid-orbit-acyclic.md now. B. E19 = prototype of the arithmetic decision procedure in the
  Lorentzian rank-4 irreducible case: for each linear order pi of Q': g0 = congr(U_0, U'(pi)); Aut(U_0) = norm-one units of the
  multiplier order (generator eta, C = +-eta^m); candidates +-eta^j g0 (0<=j<m); test: columns real roots (descent), then exists k with
  Phi^k g satisfying 2-term simple-minded sign conditions: same-sign pairs i<j: u_ij<=0; (+ before -): u_ij = 0.  YES certified by
  C-matrix; NO relies on completeness (Aut exact, all pi) + PARI bnf.  C. counterexample note, memory, report.
- FN example eg:proper-COQs-congr-but-mut-inequiv: proper (not totally proper) COQ in the braid orbit of an ACYCLIC quiver but not
  mutation equivalent => "Theorem B" (totally proper COQ in orbit of acyclic U_0 => in Mut(Q_0)) needs total properness; open/conjecture.
- checking FN conjecture text just before rem:atp (which ordering of an acyclic quiver is totally proper)
- wrote docs/note-braid-orbit-acyclic.md (Thm A, Cor 1-2, Lemmas 1-3, cross-checks, caveats). fixing wording in 5(a). Next: E19 prototype; first look at congrG interface + what Aut data it exposes.
- E19 design: Aut(U_0) (irreducible f, Lorentzian) = {+-eta^i}; all congruences U_0 -> U'(pi) are +-eta^i*phi_0; realizable = C-matrix of a
  cluster = 2-term simple-minded collection: columns real roots; same-sign pairs i<j: u_ij<=0; (+ before -): u_ij=0. NOT tau-stable in
  general (2-term window) but sign patterns of Phi^k g change only finitely often -> scan i in a window.
  GP side: autgen(U_0) via compdata+compiso(U_0 vs itself) -> eta, m (C = +-eta^m); congrG(U_0,U'(pi)) -> phi_0.  Python side: tests.
- E19a first: convention check in pure python: random mutation sequences from acyclic Q_0 with principal coefficients; check
  B_t = C^T B_0 C, and G' = C^T U_0 C (or with U_0^T) is unitriangular in some order with the sign conditions (b),(c).
- E19a RESULT (convention fixed): for acyclic Q_0 (topological labelling, U_0 = 1 - upper(B_0)): G = C^T U_0^T C is unitriangular in an
  order pi, with (same-sign i<j: G_ij<=0; + before -: G_ij=0) in 100% of 9x2400 samples. Equivalently C^T U_0 C = U'(sigma), sigma = pi^rev,
  with: same-sign a<b: u_ab<=0;  NEGATIVE before POSITIVE: u_ab=0.  (= Speyer-Thomas Thm 1.4 form: positives can be moved first.)
  Converse (conditions => C-matrix) is Speyer-Thomas; will sanity-test by brute force on small g.
- next: read congrG again to write congrAll (g0 + isometry generators of U2) for irreducible f.

## 2026-11-11 (later) — NEW PLAN E19': geometric (Coxeter-axis) decision procedure, no number theory
Ideas formed while planning E19 (write-up before coding):
1. (Prop C, sketch) For Q_0 acyclic connected wild and any unitriangular U': the set of "exceptional bases" {g : g^T U_0 g = U', columns
   real roots} is empty or ONE orbit of A_Delta := image of Aut(D^b(kQ_0)) in Aut(U_0) = finite extension of <+-Phi>.
   Proof idea: g, g' valid, h = g' g^-1 in Aut(U_0); reflections of an exceptional sequence generate W => h W h^-1 = W => h permutes
   reflections => h(real roots) = +-real roots => h e_i is an obtuse exceptional basis with Gram U_0 => (Thm A' + Lemma 2) h is induced
   by an autoequivalence => (Miyachi-Yekutieli) h in +-Phi^k * (reflection-automorphisms). Also all of Aut(U_0) commutes with Phi.
   Matches Assem-Schiffler-Shramchenko: seeds with quiver Q' = one orbit of cluster automorphisms = Aut(transjective comp).
2. Every cluster (any seed) gives a valid 2-term C-matrix w.r.t. the FIXED simple system; seeds tau^k Sigma give infinitely many valid
   elements inside finitely many Phi-orbits => in a YES instance the ASYMPTOTIC sign pattern (k->+inf or -inf) of Phi^k g must satisfy
   the Speyer-Thomas sign conditions. Asymptotic sign of column beta_i = sign of l^+-(e_i) where l^+- = left eigenvectors of
   c' = -U'^-1 U'^T for rho^{+-1} (rho = spectral radius), l^+ = (y^-)^T U'.  => CRITERION E: given U'(sigma) in the braid orbit of an
   acyclic U_0: Q' in Mut(Q_0) via order sigma  <=>  one of +-sign(l^+), +-sign(l^-) satisfies [same sign a<b: u_ab<=0; neg before pos: u_ab=0].
   (purely intrinsic to U'(sigma); h in A_Delta acts on eigenlines by +-1 so cosets don't matter.)
3. ALGORITHM BO (braid-orbit membership / finding the acyclic representative): W(U') = group generated by reflections s_{e_i} w.r.t.
   U'+U'^T. If U' in orbit of acyclic, W(U') is the Coxeter group; functional phi_s = s*l^+ + l^-/s (correct relative sign) lies in the
   Tits cone (negative on finitely many positive roots: transjective ones). Height descent: while some pair has (g_i,g_j)=a>0 replace
   g_i by +-(g_i - a g_j) if it lowers the height (always possible: rank-2 argument) -> obtuse basis Gamma = simple system of the
   chamber containing phi_s (Dyer's criterion). If Gamma^T U' Gamma is triangular in some order => acyclic companion found, and (BDSW
   Hurwitz transitivity for Coxeter elements) U' is braid-equivalent to it. Lorentzian case: any timelike p works and descent always
   terminates (heights discrete) => W(U') always Coxeter; question = is c' a Coxeter element.
   Open point: does the c-axis pass only through "standard" chambers (D on axis <=> max t(p_i)/min t(p_i) < rho^2)? test numerically.
4. => decision procedure for MUTATION-ACYCLICITY of Q' (and equivalence when one side is mutation-acyclic): for each order sigma:
   sign test (cheap) + BO descent; YES certificate = Gamma + asymptotic pattern; uses S-T Thm 1.4, BDSW, Thm A/Prop C.
Plan: src/e19_axis.py (mpmath): T1 axis test on random acyclic; T2 YES instances from random mutation sequences; T3 NO instances
(FN proper-COQ example in orbit of acyclic; mutation-cyclic quivers).
- writing src/e19_axis.py (lib: companion, coxeter, eigen-functionals, sign test, descent, refl class) + T1 axis test
- T1 result: fundamental chamber D is on the axis in ~90% of random acyclic quivers but NOT always (off-axis e.g. (1,0,3), (2,0,2),
  (0,2,0,2,0,2): linear-ish orientations). Refined claim to test: CLAIM M: t(X) < t(Y) for every irreducible map X -> Y in the
  transjective component (t = l^-/|l^+|; t(tau^-1 X) = rho^2 t(X)); i.e. for each arrow i->j of Q: t(p_j) < t(p_i) < rho^2 t(p_j).
  If M holds: windows [theta, theta+1) of x = log t / (2 log rho) cut out slices => every chamber on the axis is a slice chamber
  (standard: c = product of its simple reflections), and exits are through sink/source walls.
- T1b RESULT: Claim M holds in 388/388 random acyclic quivers (n=3..6, weights up to 9), worst margin 0.386. Reformulation:
  t(p_i) = kappa * y^+_i / y^-_i (y^+- = positive eigenvectors of Phi for rho^{+-1}); M <=> for each arrow i->j:
  y^+_j/y^-_j < y^+_i/y^-_i < rho^2 y^+_j/y^-_j.  (proof not found yet; mesh identity: a-weighted mean of r over the middle terms
  of a mesh equals the a-weighted mean of r(X), r(tau^-1 X).)  Algorithm does not need M for YES certificates, only for completeness.
- next: T2 = YES instances (random mutation sequences): sign test on the S-T order sigma, BO descent, class comparison; also all
  other orders.
- T2 first run (n=4, 51 YES instances): BO descent found the acyclic class of Q_0 from U'(S-T order) in 51/51 (<=11 steps).
  Sign test on the particular S-T order fails in 7/51: expected — pigeonhole gives SOME order sigma* (orders of tau^k Sigma vary,
  e.g. rotations). Correct criterion: EXISTS order sigma with (sign test passes AND BO gives acyclic Q_Gamma) => Q' in Mut(Q_Gamma).
  Many other orders are BO-positive with a DIFFERENT acyclic class (432/729) — like FN's proper-COQ example; soundness check needed:
  sign-pass & BO-pass must imply class == class(Q_0). Refining test with per-instance stats.
- Completeness argument improved (no Prop C / pigeonhole needed): for k >= k0, tau^k T is a tilting MODULE without preprojective
  summands, T_{k+1} = tau T_k, and the derived equivalences F_k = -(x)_B T_k satisfy F_{k+1} = tau F_k => smc X^(k+1) = tau X^(k):
  C(tau^{k+1} Sigma) = Phi C(tau^k Sigma) for k >= k0, all valid 2-term with the same S-T order sigma*  => asymptotic (+inf) pattern of
  U'(sigma*) is S-T valid. Soundness: Gamma triangular + Igusa-Schiffler/BDSW + Ringel positivity of y^+ + S-T Thm 1.4.
  Only the completeness of the DESCENT (some axis chamber is standard) needs Claim M.
- Claim M <=> omega(X,Y) > 0 for arrows X->Y of ZQ, omega = l^+ ^ l^- (Phi-invariant skew form);
  omega(X,Y) ~ lim rho^-k [hom(tau^k X, Y) - hom(tau^k Y, X)].  proof still open.
- T2b running in background (slow: mp.dps=120, all orders).
- T2b RESULT: decide() (exists order: sign test + BO) returns exactly {class(Q_0)} on all YES instances: n=4 51/51, n=3 28/28, n=5 23/23.
  No wrong class, none missed. Next: NO instances: (1) FN proper-COQ example, (2) rank 3 vs BBH classification (complete check),
  (3) rank 4 small quivers vs forkless-part ground truth.
- reading FN example text (lines 8110-8150) for exact claims
- T3a: FN example Q=(1,2,-2,0,-2,2) [contains Markov; not mutation-acyclic], Q'=(-1,2,0,0,-2,-2) acyclic: run decide + per-order BO classes
- (waiting on T3a background run btt9wqer8; checking interim output)
- checking running procs (T3a slow? descent step cap 200000 at dps=120 likely the cost on NO instances)
- T3a too slow (>4 min): suspect rel=+1 (spacelike phi, heights not discrete) descents run to the 200000 cap on NO instances.
  Analysis: l^+ ∝ -S'(y^-,.), l^- ∝ +S'(y^+,.); on transjective comp l^+<0<l^-, so slice chambers contain -s l^+ + l^-/s, i.e. rel=-1 (up to global sign).
  In Lorentzian case exactly one rel is timelike => only that one has guaranteed termination. PLAN: kill run (PID 1025421), make bo use rel=-1 first/only,
  add timelike check, lower cap, record which rel succeeded in YES tests.
- reading bo() to add rels/maxsteps params
- patch bo(): params rels, maxsteps, log per-try outcome; rerun T3a with maxsteps 3000 and rel diagnostics
- T3a RESULT (FN example, maxsteps 3000): FN Q (not mut-acyclic): NO order passes sign+BO (2 orders pass sign but BO fails; 12 orders BO-positive
  [classes (-2,-2,-2,-2,1,0) and (-2,-2,0,0,-2,1)] but sign fails) => correct NO. FN Q' (acyclic): order (3,1,0,2) passes both, class (-2,-2,0,0,-2,1). 
  Failures are 'stuck' (pair with S=a>=3, both moves raise height) or timeout, not obtuse-nontri.
- THEORY NOTES: (1) 'stuck' pair => phi outside ±Tits cone of dihedral subgroup => outside ±Tits cone of W: rigorous NO-certificate for that order (given Claim M:
  in YES instances the open axis cone is covered by slice chambers = W-translates of fundamental chamber [APR tilt = simple reflection of the simple-minded collection]).
  (2) chamber of slice T = {chi(x,.) : x in open cone of classes [T_i]}; simple system = classes of simples of tilted heart (dual basis). axis = {chi(-s y^- + t y^+, .)}.
  (3) canonical rel: choose sign with q(x)=2 phi.(U'^{-T} phi) < 0 (kernel-vector signs arbitrary) -- in YES case S(y^-,y^+)=(1-rho)chi(y^-,y^+)>0 for Ringel-positive y^±.
  (4) if phi in int Tits cone & descent ends obtuse => Gamma = w.Pi (Dyer canonical simple system), so outcome is canonical per chamber.
  (5) rank 3: charpoly c' = (mu+1)(mu^2-(C-2)mu+1), C = Markov-type constant of U entries; rho>1 real positive iff C>4; C<0 => negative dominant eigenvalue => NO; 0<=C<=4 nonwild fallback.
- NEXT: clean implementation src/e19_decide.py (canonical rel, per-s outcomes, consistency across s), then T3 b (rank 3 vs BBH), c (rank 4 vs forkless ground truth).
- reading fork_points def in e13_forkless.py to reuse for rank-4 ground truth

## 2026-11-11 02:40 — STOP POINT (usage limit). State + exact next steps
- DONE: E19' prototype (src/e19_axis.py, decide() in src/e19_T2b.py); YES tests 102/102 (n=3,4,5); FN example T3a correct (Q -> NO, Q' -> YES);
  bo() now takes rels=, maxsteps= and logs per-try outcomes.
- NOT DONE (next, in order):
  1. src/e19_decide.py: clean decide with canonical rel (pick sign with phi.(U'^{-T}phi) < 0), per-s outcomes tri/obt/stuck/timeout,
     consistency across s (direct test of Claim M), cap on coefficient size.
  2. T3b rank 3 complete check vs BBH (cyclic (x,y,z): mutation-cyclic iff all >=2 and x^2+y^2+z^2-xyz <= 4); nonwild (0<=C<=4) needs fallback.
  3. T3c rank 4 NO instances vs forkless ground truth (e13_forkless.py is a script, not a library: copy fork_points/forkless from src/qm.py + it).
  4. Proof of Claim M; check Speyer-Thomas Thm 1.4 statement against arXiv 1203.0277; n! orders is exponential -> find order without enumeration.
  5. Notes: docs/note-mutation-acyclicity-algorithm.md, docs/note-congruence-counterexamples.md; fix T3R in src/e17a_trees.gp.

## 2026-11-11 (resume) — step 1: writing src/e19_decide.py (canonical rel, per-s outcomes, consistency)
- reading fork_points in src/qm.py for ground truth
- writing src/e19_decide.py: spectral classification (wild+/unit/other), canonical rel, descent2 with incremental Gram, truth() via forkless BFS, T3b (rank 3 vs BBH)
- BUG?: clean decide says N on acyclic FN Q' -> canonical rel sign probably wrong; debugging order (3,1,0,2): both rels, q sign, outcomes
- FIX: canonical rel sign was inverted. phi = chi(x,.) = S'(p,.) with p = S'^{-1}U'^T x; for eigen-combos q(p) and q(x) have OPPOSITE signs.
  Correct: transjective classes range from direction -y^+ (preinjective end) to +y^- (preprojective end), x = s y^- - t y^+, chi(y^-,y^+) > 0,
  S(y^-,y^+) = (1-rho) chi(y^-,y^+) < 0, q(x) = -2st S(y^-,y^+) > 0  => choose rel with q(x) > 0 (p timelike in Lorentzian case). Numerics on FN Q' agree.
- T3a (clean): FN Q -> N (2.3 s), FN Q' -> Y class (-2,-2,0,0,-2,1) (0.7 s), mixed=0. Running T3b rank3 R=7 vs BBH
- T3b rank3 R=7 (168 cyclic quivers): 164 correct; 4 '?' = C=0 cases (3,3,3),(3,3,6): charpoly (mu+1)^3, polyroots fails -> need exact cyclotomic test for 'unit'.
  Note: reversed orders of a 3-cycle give U' sign-equivalent to the ACYCLIC triangle (x,y,z) (C_U = x^2+y^2+z^2+xyz): BO-positive, wrong class; sign test must reject.
  'MIXED' flags on ~16 quivers (one order each with outcomes differing across s) -> inspect (2,-3,2).
- dbg (2,-3,2) [cyclic (2,2,3), C=5, mut-acyclic]: rotations (1,2,0),(2,0,1) pass sign + tri (class path 2,1) for all s; order (0,1,2): no sign pattern, tri for s != 1,
  'stuck' at s=1 with 0 steps = TIE artifact (non-generic phi) -> use generic s values. Reversed orders: tri with acyclic triangle (2,2,3) class, sign fails (correct).
- patching: exact 'unit' test (strip cyclotomic factors, Kronecker), rho from stripped polynomial, own eigenvector computation, generic tries (1.37, 0.613, 2.91).
- T3b RESULT (after patch): rank 3, all cyclic (x,y,z) <= 8, both orientations: 240/240 agree with BBH (124 N incl. 20 via finite/unit fallback, 116 Y); no mixed flags; 6.7 s total.
- NEXT T3c: rank 4, all canonical connected quivers with |b| <= 2 (then sample of <= 3..5), truth via forkless BFS, multiprocessing pool, background, out_e19_T3c_W*.txt
- CONSISTENCY QUESTION: FN say (Q,tau) [order 0123, U=[1,-1,-2,2;0,1,0,2;0,0,1,-2;0,0,0,1]] is in the B_4^± orbit of acyclic (Q',tau'). Then c' is a Coxeter element of W(Q')
  and (Claim M) the axis should be covered by slice chambers => BO should give 'tri' for this U. Old run showed stuck/timeouts for order 0123. Checking directly
  (both FN matrices U and U', spectral data + descent outcomes for many s).
- IDEA (order enumeration): by Neville's thm mutation-acyclic => totally proper, so only PROPER cyclic orderings of Q' need testing (coq.proper_orders); n! -> few.
- RESOLVED: FN's (Q',tau') uses a NON-topological proper order tau' on acyclic Q' (charpoly (mu^2-7mu+1)(mu-1)^2, rho=6.854, S' degenerate), so U(Q,tau)~U(Q',tau')
  is NOT the acyclic class of Q' (whose topological companion has rho=17.06). BO 'stuck' on both: consistent. No contradiction with Claim M.
- T3c n=4 W=2 (266 cyclic connected canonical quivers): no mismatches/mixed. (Y,Y,class ok) 123; (Y,Y via finite fallback) 10; (N,N) 1; (truth ?, decide N) 132.
  Need stronger ground truth for the 132: hereditary test (full subquivers of mutation-acyclic quivers are mutation-acyclic [BMR/Warkentin]):
  if any quiver met in BFS contains a mutation-cyclic triangle (BBH: all >=2 and C<=4) => rigorous N. Patching truth2.
- T3c n=4 W=2 with hereditary truth: (Y,Y,class ok) 123, (Y,Y fallback) 10, (N,N) 47 [42 bad triangle at start, 4 in BFS, 1 finite], (truth ?, decide N) 86. No mismatch.
  The 86 unknowns (e.g. (-1,-1,-1,-1,1,-1) = 3-cycle + sink; (-2,1,1,-1,0,1)): infinite forkless part, no acyclic quiver or bad triangle within 4000 canonical quivers.
  Need more NO-criteria for truth: (iii) Neville: mutation-acyclic => totally proper => every quiver in class has a proper cyclic ordering; (ii) Seven: admissible
  quasi-Cartan companion. Plan: deeper BFS with proper-order existence check (coq.proper_orders).
- T3d: deep truth (BFS limit 60000; acyclic / bad triangle / no proper cyclic order [Neville thm]) for n=4 W=2 quivers left unknown
- T3d n=4 W=2 limit 20000: Y 133, N 114 (46 bad triangle, 67 no-proper-order [Neville], 1 finite), unknown 19. decide agrees on all 247 resolved (N on the 19 unknown).
  Rerun with limit 500000 for the 19.
- (rerun T3d limit 500000 with output to out_e19_T3d_n4_W2.txt)
- T3d limit 500000: still 19 unknown (no acyclic, no bad triangle, proper cyclic order exists everywhere explored). decide says N on all 19. These are the interesting
  cases (candidates: totally-proper-looking but not mutation-acyclic, no bad subquiver). Inspecting: proper orders, spectral types/charpolys per linear order, BO outcomes.
- IDEA: rigorous necessary condition independent of BO: mutation-acyclic => exists order sigma with charpoly(c'(sigma)) = Coxeter polynomial of an acyclic quiver
  (finitely many candidates by trace positivity) and U'(sigma) congruent to U_0. 
- dbg4 (19 unknown, proper cyclic orders, rotations): 11 have c' of spectral radius 1 (charpolys (mu-1)^4, (mu^2+1)^2, (mu^2±mu+1)^2, (mu+1)^4) with INFINITE class
  => not mutation-acyclic (affine/Dynkin classes are finite); 6 have 'other' (double dominant root e.g. (mu^2-5mu+1)^2, (mu^2-4mu+1)^2, or complex);
  2 [(-2,-2,0,-1,2,-2), (-2,-2,1,0,-2,2)] are 'wild' with charpoly mu^4-13mu^3+36mu^2-13mu+1, BO stuck on all rotations.
- RIGOROUS spectral ground truth: mut-acyclic => exists order sigma & connected acyclic Q_0 with charpoly(c'(sigma)) = coxpoly(Q_0); tr(Phi_0) = -n + sum w^2 + (nonneg)
  => sum w^2 <= n - c1: finite table. Implementing 'N-spec' check for the 19 (all 24 orders).

## 2026-11-11 (later 2) — spectral ground truth; PROOF OF CLAIM M (Theorem M) found

- e19_spec.py (acyclic Coxeter-polynomial table, sum w^2 <= n - c1): the 19 unknown n=4,W=2 quivers all have SOME (non-proper) order whose charpoly matches an acyclic
  quiver => spectral condition alone does not settle them. They stay "predicted N" (decide says N: unit-type with infinite class, 'other', or wild+stuck).

### Corrected sign conventions (theory, y^± = Ringel's POSITIVE eigenvectors, Phi y^+ = rho y^+, Phi y^- = rho^{-1} y^-; Phi = tau on classes)
- l^+ := chi(y^-,.) is the LEFT eigenvector for rho (extracts y^+-coefficient), l^- := chi(y^+,.) left eigenvector for rho^{-1}.
- a := -l^+, b := -l^-.  On indecomposables of the transjective component T (classes of tau^m P_i, m in Z): a > 0, b > 0.
  Regular modules: a < 0 < b. Preinjective modules (= T[1]): a<0, b<0.  (de la Pena-Takane sign theorem; limits of hom-dimensions.)
  a(tau X) = rho a(X), b(tau X) = b(X)/rho;  u := a/b on T, u(tau X) = rho^2 u(X).  a(P_i) = y^-_i/rho, b(P_i) = rho y^+_i.
  chi(y^-,y^+) > 0, chi(y^+,y^-) = -rho chi(y^-,y^+).
- Axis: x_u = y^- - u' y^+ (u'>0), phi = chi(x,.) = l^+ - u' l^-;  q(x) = -2u' S(y^-,y^+) = 2u'(rho-1)chi(y^-,y^+) > 0  (=> code's canonical rel: q(x) > 0. OK)
- The axis crosses the wall H_gamma  <=>  gamma is (±) a TRANSJECTIVE root, exactly once, at u' = l^+(g)/l^-(g) = u(X). Regular roots: never crossed.
- Positive system at x_u:  Phi^+_u = {regular module classes} ∪ {[X] : X in T, u(X) < u} ∪ {-[X] : X in T, u(X) > u}.
  Positive system of slice chamber D_T (heart of slice T): {regular} ∪ {[X] : X in T_{>=T}} ∪ {-[X] : X in T_{<T}}.
  => chamber at x_u is a slice chamber  <=>  {u < const} is successor-closed in ZQ  <=>  (for all u) u decreasing along arrows of ZQ  (= Claim M).

### THEOREM M': for indecomposable A, B in T, A != B, Hom(A,B) != 0  =>  u(A) > u(B).   (=> Claim M: arrows X->Y and Y->tau^{-1}X give rho^{-2}u(X) < u(Y) < u(X).)
Proof sketch (all steps checked once; needs careful write-up):
 (F2) Hom(A,B) != 0, A = tau^{-s}P_i, B = tau^{-t}P_j => t >= s => u(B)/u(A) <= K := max_{i,j} u_j/u_i.
 (F3, Kronecker lemma) exceptional pair (E_1,E_2) in T with Hom^•(E_1,E_2) = k^m in degree 0, m >= 2 => u(E_1) > u(E_2).
     Pf: thick subcat = D^b(K_m); E_{j+1} = right mutations (images of preprojective K_m-modules), pairwise non-iso exceptional objects of D^b(kQ),
     [E_{j+1}] = m[E_j] - [E_{j-1}], Hom(E_1,E_j) != 0 => E_j in T ∪ Reg ∪ T[1], so pi(E_j) = (a,b) in QI ∪ QII ∪ QIII, never in closed QIV.
     pi(E_{1+j}) ∝ v_2 - t_j v_1, t_j increasing in [0,1). If u(E_1) <= u(E_2): the line v_2 - t v_1 goes QI -> QIV -> QIII, never QII.
     Infinitely many E_j in T: u(E_j) >= u(E_2) > 0 but distinct successors of E_1 in T have u -> 0. Contradiction.
     Else infinitely many E_j = D_j[1], D_j in T distinct, u(D_j) <= u(E_1), Hom(D_j, tau E_1) != 0 => D_j go to -infinity in T => u(D_j) -> infinity. Contradiction.
 (Main loop) Suppose (A,B) violates (Hom != 0, u(B) >= u(A)), ratio v = u(B)/u(A) >= 1. Let k >= 0 maximal with Hom(A,tau^k B) != 0, B' = tau^k B.
     (A,B') is an exceptional pair (directedness of T + Serre duality + maximality of k), still violating with ratio >= v. By F3 its multiplicity m = 1.
     C = cone(A -> B') exceptional, in T ∪ Reg ∪ T[1]. C regular => pi(C) in QII => u(B') < u(A), contradiction.
     C in T: triangle (Z1,Z2,Z3) = (A,B',C);  C = D[1] in T[1]: triangle (Z1,Z2,Z3) = (D,A,B'). In both cases all Z_i in T, [Z2] = [Z1]+[Z3],
     see-saw => u(Z1) <= u(Z2) <= u(Z3) and u(Z3)/u(Z1) >= v. Connecting map Z3 -> Z1[1] nonzero (Z2 indecomposable) => Hom(tau^{-1}Z1, Z3) != 0.
     New violating pair (tau^{-1}Z1, Z3) with ratio rho^2 u(Z3)/u(Z1) >= rho^2 v. Iterate: ratio >= rho^{2N} > K. Contradiction with F2.  QED
- Also: exact formula  r_x/r_y = adj_{yx}/adj_{xy},  adj = adjugate of M_rho = (1+rho) - rho N - N^T (y^+ right, y^- left Perron vectors of rho N + N^T);
  path expansion: r_x/r_y = sum_P rho^{f(P)} D_P / sum_P rho^{b(P)} D_P over self-avoiding paths y ~> x; BRIDGE edge => r_x/r_y = rho exactly.
- CONSEQUENCES: every chamber on the Coxeter axis is a slice chamber; completeness of sign test + BO (for the S-T order, generic u) is now PROVEN modulo:
  standard facts (Happel; de la Pena-Takane signs; Ringel positivity; Dyer canonical simple systems; exceptional pairs -> Kronecker subcategories),
  Speyer-Thomas Thm 1.4 (statement to be re-checked against source), genericity of u, and descent termination (proved in valid case: heights discrete on Phi^+_u;
  never stuck by dihedral argument). NO-side termination of descent in non-Lorentzian signature for invalid orders is NOT guaranteed (=> semi-decision there).
- TODO next: (1) check S-T Thm 1.4 in source; (2) numeric check of M' on non-arrow pairs + sign facts; (3) test whether passing orders are always proper cyclic
  orders (then only proper orders need testing, by Neville's theorem); (4) more tests (n=4 W=3, n=5); (5) write note.
- (resume) Step 1: fetch arXiv 1203.0277 (Speyer-Thomas) source into scratchpad/ax_st2 to check Thm 1.4 conventions vs my E19a convention.
- S-T source check (ax_st/main.tex, Thm "characterize" = Thm 1.4): c-vector sets = n roots with (2) same-sign pairs have (v_i,v_j) <= 0, (3) orderable with
  positives before negatives s.t. product of reflections = s_1...s_n (b^0_ij > 0 for i<j). Matches E19a use (neg-before-pos pairs must commute, same-sign u_ab <= 0). OK.
- PLAN now: (a) re-read e19_decide.py; add EXACT certificate check on YES (C = Gamma^{-1} integer, sign-coherent, S-T (2),(3), C^T U_Gamma C = U') so YES answers are
  unconditional given S-T; (b) numeric check of Thm M' via Hom(P_i, tau^{-m}P_j) = (c^{-m}p_j)_i; (c) passing orders vs proper cyclic orders; (d) bigger tests; (e) note.
- NOTE (exact YES certificate): linear coords of e_k w.r.t. Gamma of an arbitrary slice need NOT satisfy S-T (initial-seed change is piecewise linear), but w.r.t.
  Phi^{-m}Gamma_0 (tau-orbit of the true initial heart) they do, and for |m| large signs = asymptotic patterns. So: YES certificate = exact integer C_m
  (rows = coords of c'^m e_k in Gamma basis) for some m with exact sign-coherence + st_ok. => rigorous YES given S-T Thm 1.4 + NZ (B_t = C^T B_0 C). To implement: certify().
- Writing src/e19_M.py: numeric check of Thm M' : (Phi^{-m} p_j)_i > 0 (i.e. Hom(P_i, tau^{-m}P_j) != 0), (i,0) != (j,0)  =>  y^-_i/y^+_i > rho^{-2m} y^-_j/y^+_j.
- e19_M.py bug: p_j = row j of U^{-1} (not column). fixing, rerun.
- e19_M.py RESULT: Thm M' numerically OK: 132 random wild acyclic quivers (n=3..7, W<=6), 23292 pairs (i,j,m<=6) with Hom(P_i,tau^{-m}P_j) != 0: 0 violations,
  min ratio u(A)/u(B) = 1.42.
- Next: add certify() (exact C_m certificate) to e19_decide.py; compare passing orders with proper cyclic orders (coq.proper_orders).
- implementing certify() + stats in e19_decide.py (python patch script in scratchpad)
- IMPORTANT correction to the theory of the sign test (found via 'certnosign' orders on FN Q'):
  * C-matrix of tau^j t w.r.t. H_0 is NOT Phi^j C in general (lift of cluster-tilting object to fundamental domain H_0 ∪ kQ[1] shifts summands by different powers of F).
  * Correct statement: G-matrix = classes of summands of silting lift (linear), C = dual basis. For t' = tau^{-j}t, j >> 0 (all transjective summands preprojective
    modules; regular summands stay): C_{tau^{-k}t'} = Phi^{-k} C_{t'} for all k >= 0. Hence for the order sigma' of t': the far-LEFT asymptotic pattern
    eps_k = sign of e_k as +-[X_k], X_k in T ∪ Reg  (= sign(b_can(e_k)), b_can = -chi(y^+,.) > 0 on T ∪ Reg) satisfies S-T. => Criterion E (b-pattern version) holds
    for SOME order (that of t'), not for every valid order. The a-pattern is not guaranteed (regular summands).
  * Linear coords of e w.r.t. a slice Gamma_T are a genuine C-matrix iff S-T sign conditions hold (S-T Thm 1.4) => exact cert: find m with C_m (coords of c'^m e_k
    in basis Gamma) S-T-valid; exists for |m| large in the b-direction for the order of t'.  YES is now certified exactly; implemented certify() in e19_decide.py.
  * FN run after patch: Q -> N; Q' -> Y with cert m=0, C = identity (order (3,1,0,2)); certnosign=2 orders (valid at an intermediate m only).
- Next: src/e19_T4.py: YES instances n=4,5: decide w/ cert; stats of cert m, patterns; compare set of cert-orders with rotations of proper cyclic orders.
- T4 n=4 first run (60 YES instances, out_e19_T4_n4.txt): with cert requirement only 36/60 Y (24 '?': sign+tri but NO cert within |m|<=40). On certified orders the
  passing asymptotic pattern is always ('+',g=1) [a-pattern], sometimes also ('-',1); so the guaranteed direction is the a-side (mirror of my derivation; S-T's E is
  reversed). cert_not_rot 4, rot_not_cert 60 -> need to look. Debugging failing case (1,3,-2,0,1,2): print per-order patterns, tri, C_m signs.
- dbg5 on (1,3,-2,0,1,2): the passing pattern was -sign(a) while C_m realises +sign(a). Resolution: GLOBAL SIGN. (K_0, chi) has the isometry -1; Gamma from the
  descent is only determined up to overall sign (phi vs -phi), so both C_m and -C_m are legitimate candidates (S-T (1),(3) are sign-invariant; (2)/(3)-order flips).
  => certify must test g*C_m for g = +-1. Patching; also record ALL orders with a cert (stats['certorders']) for the proper-order comparison.
- T4 n=4 after sign fix: 60/60 Y, class ok, cert m in {-1,0,1}, nocert 0. But cert_not_rot 15, rot_not_cert 53 instances: examining (0,0,1,-2,-1,0) cert orders vs rotations of proper cyclic orders.
- dbg6 (0,0,1,-2,-1,0): cert orders not in rot are commutation-variants: e.g. order (0,1,2,3) with C = diag(-1,1,-1,-1) (genuine: mu_0 mu_3 mu_2 of Q_Gamma);
  S-T SORTED order (positives first, then negatives; only commuting swaps) = (1,0,2,3) IS a rotation of a proper cyclic order.
  CONJECTURE P: for every S-T-valid (sigma, eps), the sorted order sigma^ST is a linearisation of a proper cyclic order (FN). If so, only rotations of proper
  cyclic orders need to be tested (n * #wiggle variants instead of n!).  Testing in T4b: for all orders with cert (signs eps from the cert) and for all
  sign-passing orders (asymptotic eps): is sorted order in rot?  Also: does some sign+tri+cert order lie in rot itself?
- T4b n=4: cert_sorted_not_proper 3/268, pat_sorted_not_proper 5/173; all 60 instances have a good order in rot. Checking exceptions modulo linear commutation classes (adjacent commuting swaps).
- dbg7: all exceptions are commutation-equivalent (adjacent commuting swaps) to rotations of proper cyclic orders. Conjecture P holds mod commutation on T4b n=4
  (268 cert orders, 173 patterns). In 60/60 instances a good order (sign+tri+cert) lies in rot itself.
  => decide_proper: orders = rotations of proper cyclic orders; no proper order => N (Neville's theorem). Launch T4/T4b n=5 in background; then re-run NO-side
  tests (n=4, W=2, 266 quivers) with cert-based decide AND with proper-order restriction, compare.
- adding proper_rotations/decide_proper/components/decide_any/equivalent to e19_decide.py; new harness src/e19_T5.py (truth deep2 w/ witness; full vs proper decide).
- T5 n=4 W=2 (all 266, cert-based decide + decide_proper, out_e19_T5_n4_W2.txt): 0 flags. Y 133 (123 exact cert + correct class, 10 fallback), N 114 match truth,
  19 truth-unknown (decide N). decide_proper == decide on all 266.
- RIGOROUS route for the 19 via published theory (FN: proper mutations preserve the B_n^± orbit of U, Alexander polynomial invariant; Neville: mutation-acyclic =>
  totally proper): for mutation-acyclic Q with proper cyclic order sigma, U(Q,sigma) is integrally congruent (mod signs) to U_0 of a connected acyclic Q_0.
  => 11 'unit' ones: Q_0 Dynkin/affine => finite class; but class infinite => N.  6 'other': charpoly not a connected wild Coxeter polynomial (Ringel) => N.
  2 'wild' (mu^4-13mu^3+36mu^2-13mu+1): candidates (-4,-2,0,0,-2,1), (-2,-2,-1,0,-2,2) (trace bound sum w^2 <= 17): test integral congruence with congrG.
- running congrG on the 2 wild unknowns (proper-order U) vs the 2 candidate acyclic classes (topological U_0). scripts: scratchpad/c19.py -> c19.gp
- candidates above had a different charpoly (they matched non-proper orders). Looking up Coxeter polynomial [1,-13,36,-13,1] in acyclic_table(4, 20).
- RESULT: no connected acyclic rank-4 quiver has Coxeter polynomial mu^4-13mu^3+36mu^2-13mu+1 (trace bound sum w^2 <= n - c1 = 17; table bound 20).
  => all 19 "unknown" n=4,W<=2 quivers are rigorously NOT mutation-acyclic by published theory (FN Alexander-polynomial invariance for proper COQs + Neville
  total properness + Ringel + finite-type): 11 unit/infinite class, 6 'other', 2 wild with no acyclic match. So decide() is correct on ALL 266 quivers n=4,W<=2.
- New ground-truth criterion "N-alex" (cheap, rigorous): proper order sigma exists; charpoly(sigma) must be (a) cyclotomic => class finite, or (b) wild-type & in
  the acyclic Coxeter table (sum w^2 <= n - c1). Adding to harness (T6) for bigger runs: n=4 W=3 full, n=5 samples.

## 2026-11-11 (later 3) — FN source check; next: T6 harness
- FN source (COQ-9.tex l.362, th:totally-proper-unique l.5973): totally proper cyclic ordering unique up to wiggles; Algorithm alg:sigma-Q (l.6177) computes a candidate efficiently. => N-alex criterion needs only: SOME proper order sigma is tested; if Q mutation-acyclic then (Neville) Q has a totally proper order, which is among the proper ones -> so "for ALL proper orders charpoly is not an acyclic Coxeter poly" => N. (Must be all proper orders, since only the totally proper one is guaranteed.)
- Now: reading alg:sigma-Q (to replace (n-1)! enumeration), checking out_e19_T4_n5.txt.
- T4 n=5 (48 inst, seed 21): 48/48 Y, class ok 48, nocert 0, cert m in {-1,0,1}. Now reading e19_T5.py + e19_spec.py to write T6 (N-alex truth).
- reading finite_fallback/spectral/truth in e19_decide.py for T6 design
- writing src/e19_T6.py: T5 + alex_truth (poly table cached in out_polys_n{n}_b{b}.pkl), then run n=4 W=3 full in background
- T6 n=4 W=3 launched (pid 1034568) -> out_e19_T6_n4_W3.txt; meanwhile thinking about Conjecture P proof
- T6 n=4 W=3 done in 44s; reading summary
- **T6 n=4, W=3 (all 2011 canonical connected cyclic quivers with max|b|=3), limit 3000, bmax 80: 0 mismatches.** Y 612 (all exact cert + correct class; decide_proper identical), N 1380 matching rigorous truth (576 N-tri, 596 N-noproper, 208 N-alex), 19 truth-unknown (decide N). tmax 9 s, total 44 s on 48 procs.
- Next: for the 19 unknown: list proper orders / charpoly / acyclic candidates with the same Coxeter polynomial; test integral congruence with congrG (scratchpad c20.py).
- 19 unknown (W=3): each has exactly one proper order, wild, charpoly matches 1-3 acyclic classes; running 31 congrG tests (c20.gp)
- **All 31 congrG tests: NOT congruent** => the 19 truth-unknown W=3 quivers are rigorously not mutation-acyclic (FN congruence invariance on the unique proper order + Neville + trace-bound table; PARI bnf). So decide() correct on all 2011 rank-4 quivers with max|b|=3 (and all 266 with W<=2). Script saved as src/e19_unk_congr.py (usage: python3 src/e19_unk_congr.py <T6 output> <gp file>; then gp -q < file).
- Next: T6 n=5: W=1 full, W=2 sample 1000 (bmax 40), background.
- re-reading journal defs of 'slice chamber' / Claim M / Theorem M' to write the completeness proof carefully (worry: phi_lambda is spacelike, not in Tits cone; standard chamber not on axis?)
- (status check) reading out_e19_T6_n5_W1.txt / out_e19_T6_n5_W2s.txt

## 2026-11-11 (later 4) — USER REQUEST: careful writeup (.tex -> pdf), Lean verification, JS/HTML video explainer
- Plan: writeup/ dir: (1) writeup/acyclicity.tex (defs, background thms cited, algorithm, soundness proof, completeness proof incl. full Theorem M' proof,
  termination discussion [Lorentzian: proven; general: open], Conjecture P, validation results, open problems); (2) writeup/lean/ (mutation, involution,
  extended (B,C)-mutation + NZ congruence B_t = C^T B_0 C from sign-coherence [real theorem], Coxeter conjugation lemma, certificate checker sound
  relative to explicit hypotheses (Speyer-Thomas Thm 1.4, sign-coherence), concrete certificates by decide); (3) writeup/explainer.html (animated, narrated).
- Key proof facts re-derived for writeup: axis functional phi_u = u b - a = q(x',.) with x' = -(y^- + rho u y^+)/(rho-1) timelike (q(y^-,y^+) = (1-rho)chi(y^-,y^+) < 0);
  sign test pass + tri => cert exists (asymptotics, strict dominance, y^- constant sign in Gamma coords, st_ok depends only on signs) => certify never fails (nocert=0 explained).
- Checking tool availability: latex (pdflatex/tectonic), lean/lake/mathlib.
- no pdflatex/lean in PATH; searching nix store / GI project
- found texlive full (pajfym...) and ~/.elan; GI project mathlib on lean v4.30.0-rc2
- reading e19_decide.py core (patterns, descent2, analyse_order, decide) + e19_axis st_ok/companion for exact algorithm description
- reading st_ok/companion/gram/tri_order/refl_class in e19_axis.py
- verifying bibliography arXiv ids via export.arxiv.org API (titles only)
- Refs verified via arXiv API: Igusa-Schiffler 0901.2590; NZ 1101.3736; DWZ 0904.0676; BDSW 1402.2500; BMRRT math/0402054; CK II math/0510251; BBH math/0612213; FST 0811.1703.
- Writeup proof decisions: (1) product-of-reflections lemma: w_a = s_1..s_{a-1}e_a = U^{-1}e_a (clean induction-free proof); (2) genericity: s in {1..n+1} suffices
  (each tau-orbit progression u_i rho^{2m} has <=1 rational value since rho^2 irrational unit); descent ending obtuse with positive heights => phi in open chamber
  automatically; (3) stuck interval [2/a,a/2] subset [mu_-,mu_+] => phi outside open Tits cone; (4) completeness order sigma* by pigeonhole over tau^{-k}t',
  k>=k0; (5) Prop: seed => C^T U_0 C = U(sigma) via S-T necessity + Igusa-Schiffler (triangularity) + NZ (uniqueness of unitriangular X with X-X^T = -B).
- checking n=5 T6 runs, then writing writeup/acyclicity.tex
- USER (mid-turn): nix-shell OK; agents welcome (as a fork I am barred from spawning agents -> doing work directly). n=5 runs finished; reading summaries
- n=5: W=1: 268 quivers, 0 wrong, 3 ERR (TypeError None>=int); W=2 sample 1000: 0 wrong answers, 22 ERR, 58 '?' (truth N). Investigating '?' stats + ERR
- dbg8.py: for '?' quivers, per sign-passing order: signature of q=U+U^T, descent outcomes; + traceback of TypeError
- '?' cases = sig (3,2) orders: diverged for some s, stuck for another. stuck (pos heights) is a rigorous per-order rejection for ANY s>0 (N(phi_s) finite for all s at sigma*), likewise obt-nontri. Patch decide accordingly. ERR from mpmath LU in kernel_vec; inspecting
- patch4: kernel_vec safe det (TypeError->0); analyse_order: extra s values (1..8, 1/2..1/8) when no decisive outcome; decide: order rejected if any s gives stuck/obt-nontri (rigorous); rerun n=5
- (user interrupted; checking n=5 T6 runs for a status report)
- T6 n=5 results: W=1 full (268): 0 wrong answers; 3 ERR (TypeError '>=' None vs int, a code bug, to fix). W=2 sample 1000: 0 wrong answers (no Y/N contradicting truth);
  25 ERR (same bug), 58 '?' (decide inconclusive on N instances; decide_proper says N on 32 of them). All truth known (N-alex helped: 12).
  NEXT: fix TypeError; analyse the '?' cases (which stat: unknown/fail/nocert?).

## 2026-11-11 (later 5) — USER REQUEST (main session): .tex writeup with pseudocode + correctness proof (mutation-acyclicity)
- Plan: writeup/acyclicity.tex (+ compile to PDF with nix texlive if available). Contents: setup/conventions, background theorems (cited), algorithm
  pseudocode (algorithmic env) matching src/e19_decide.py, soundness proof (exact certificate + S-T Thm 1.4 + NZ), completeness proof (Theorem M' full,
  slice chambers, pigeonhole order sigma*, genericity, descent termination), status table (proven/conditional/conjectural), validation, open problems.
- Step 1: re-reading e19_decide.py, e19_axis.py, note-braid-orbit-acyclic.md for exact algorithm/defs.
- Found (not previously journaled): T6 n=5 reruns AFTER patch4 (out_e19_T6_n5_W1_v2.txt, out_e19_T6_n5_W2s_v2.txt): W=1 268/268 correct, W=2 sample
  1000/1000 correct (Y 193, N 807), 0 '?', 0 ERR; 63 FLAG lines are 'mixed' only (decide = truth, decide_proper identical). So rank 5: 1268/1268.
- Writeup proof decisions (2026-11-11 later 5): ST conventions checked again (ax_st/main.tex l.340: Ext^1(S_i,S_j)=b_ij for i<j, so Euler Gram = U(B,id);
  Thm 1.4 (2) uses SYMMETRIC form; (3) product = s_1...s_n = -U0^{-1}U0^T). Soundness: cert => ST(1)-(3) directly; B^t via ST GoodStuffRepThry
  b_jk = chi(c_k,c_j) - chi(c_j,c_k) (= NZ C^T B0 C). Completeness: (i) noncrossing order of any seed gives Gram U(B,sigma) + st_ok;
  (ii) tau-shift lemma via g-vectors (G = +-U0^T [lift], C = G^{-T}) => C_{tau^{-k} t'} = Phi^{-k} C_{t'} for far-right seeds (both directions exist);
  (iii) M' proof made self-contained (directedness replaces Lemma 1); (iv) Vinberg/Dyer for descent output; (v) no-stuck lemma via isotropic
  rays of dihedral subgroups; (vi) cert exists at sign-passing TRI orders for |m| large (connected wild Q_Gamma).
- Step 2: locating pdflatex; then writing writeup/acyclicity.tex.
- Writeup structure fixed: idealized DECIDE (n+1 values of s with distinct rational squares; order accepted iff some s gives TRI+cert;
  UNKNOWN only on timeouts); Thm soundness (rigorous via ST 1.4 + ST GoodStuffRepThry/NZ); completeness = Prop seed orders (ST) +
  Lemma tau-shift (SKETCH, categorical: g = A[M], C = G^{-T}) + Thm M' (full proof) + Lemma Tits cone (finite N(phi) => P_phi = wPhi^+)
  + Lemma no-stuck (Dyer canonical simple systems; spacelike sectors argument; alpha=2 via unipotent orbit) + Dyer/Vinberg + slice lemma
  + cert lemma (sign-passing TRI order, connected wild Q_Gamma => cert for |m| large). NEW: axis-scan variant (wall-crossing through one
  period, n walls per period, initial acyclic seed Q_1 := Q_{Sigma_u} chosen ON the axis) => completeness WITHOUT tau-shift lemma. Not implemented.
- Step 3: scratchpad/cert_example.py: concrete certificate for the writeup (mutated acyclic quiver, verify C U_G C^T = U exactly).
- Step 4: writing writeup/acyclicity.tex (cert example: B=(0,7,-110,-5,79,-379) = mu-sequence (2,4,1,3,2) [1-idx] of (2,1,0,3,1,2); order (1,3,2,4), m=0,
  signs (+,+,-,-), Gamma rows (3,31,153,2),(0,1,5,0),(-2,-19,-94,-1),(2,14,70,1), C=[[1,7,2,0],[0,24,5,5],[0,-5,-1,-1],[-2,0,-4,-1]], verified C G U G^T C^T = U).
- DONE (2026-11-11): writeup/acyclicity.tex -> acyclicity.pdf (18 pp, clean pdflatex build with nix texlive-combined-full; no warnings).
  Contents: conventions (ST numbering of arXiv 1203.0277: Thm 1.1 repdesc, 1.4 characterize, 7.2 GoodStuffRepThry, 9.1 link), pseudocode
  (Decide, Spectral/StOk/SignPatterns/Descent/Certify, AxisWalk variant), Thm A soundness (full), Thm M (full), descent lemmas, cert lemma,
  tau-shift lemma (sketch), Thm B (modulo tau-shift + M), Thm B' axis walk (modulo M; not implemented), Lorentzian termination, Conj P, validation.
- NEXT candidates: implement AxisWalk (removes tau-shift dependence); rigorous NO via interval arithmetic; check tau-shift conventions in detail.

## 2026-11-11 (later 6) — USER REQUEST: standalone .py implementing the algorithm (B -> YES/NO), parameter for axis walk
- Plan: mutation_acyclic.py (project root), self-contained (mpmath + fractions): spectral, sign test, descent, certify, finite fallback with
  explicit mutation path, method='sign'|'walk', orders='all'|'proper' (FN proper cyclic orders, Neville => NO if none), disconnected B,
  independent verify_certificate (Kac real-root reduction + ST (2),(3) + exchange-matrix formula), CLI + selftest.
- Axis walk design: axis phi_theta = theta*lam+ + lam- (theta = s^2); chamber of Gamma = {theta: theta*A_i + B_i > 0}; cross the upper wall
  Gamma <- s_{gamma_i}Gamma; one period = factor rho^2 in theta (chamber at rho^2 theta = c^{-1}Gamma); test every chamber of one period with
  certify over m-window (C_m at Gamma = C_0 at c^{-m}Gamma); reject order if non-triangular chamber or > n walls per period; no sign test.
- Step 1: reading src/coq.py (proper orders) and src/e19_T6.py (test generation) to reuse.
- Step 2: wrote mutation_acyclic.py (standalone). Patched: finite_search UNKNOWN -> overall UNKNOWN. Now: CLI smoke test + selftest (bg).
- Step 3 (running): selftest -> scratchpad/selftest.out; comparison new (sign/walk/proper) vs old e19 decide on n=4 W<=2 (266 quivers)
  -> scratchpad/cmp_n4W2.out (script scratchpad/cmp_new_old.py tag n W sample procs). Next: n=4 W=3 sample, n=5 W=1.
- selftest: 168/168 ok. cmp n4W2 (266): sign-all, walk-all, sign-proper all == old decide, classes correct (18 s). Next: n4 W<=3 (2277), n5 W=1 (268).
- cmp n4 W<=3 (2277) and n5 W=1 (268): 0 DIFF for sign-all, walk-all, sign-proper vs old decide (which matches rigorous truth); classes correct.
  Timing: walk ~ sign; proper ~ 3-15x faster. DONE: mutation_acyclic.py delivered (tests in scratchpad/cmp_new_old.py, --selftest).

## 2026-11-11 (later 7) — USER REQUEST: runtime bounds so that YES and NO are computable (decidability)
- KEY ARGUMENT (Theorem D, bounded variant of axis walk; uses Thm M, not tau-shift/sign test):
  (1) trace bound: acyclic Q, sum b_ij^2 <= n + tr Phi_Q = n - a_1 (U^{-1} = sum N^k >= N). At a seed order f_sigma = Cox(Q) => finite
      candidate set Qcal(B) = {(Q,sigma): Cox(Q) = f_sigma, sum w^2 <= n - a_1(sigma)}.
  (2) scale invariant: z_pm = U^{-T} lam_pm; P(Q,sigma) = chi_U(z+,z-)/chi_0(y^-,y^+) = kappa+ kappa-; transported functional
      = +-sqrt(|P|/u) phi_u.
  (3) h(u) = min height of simple system of chamber of phi_u; h(rho^{-2}u) = rho^{-1}h(u) => g(u) = h(u)/sqrt(u) periodic;
      g_* = inf over delta-good u (log-distance >= delta = l/(4(2n+1)), l = 2 log rho) > 0 computable (n slices per period, Thm M).
  (4) s_j = rho^{j/(2n+1)}, j=0..2n: pigeonhole => >= n+1 delta-good for any unknown ratio r.
  (5) descent steps <= n (1 + H_0/(sqrt|P| g_*))^n at seed orders (count of P_phi roots below H_0 via simple-root coordinates).
  (6) cert window m_0 computable (stabilization of sign patterns; needs lam_pm(e_k) != 0, Q_Gamma connected wild).
  (7) walk <= n crossings per period; finite type: BFS within |b|<=2 (finite set).
  => Algorithm BOUNDED-DECIDE halts within computable T(B); completeness via Q_1 = Q_{Sigma_u} (initial chamber on axis), seed order sigma_t.
- Step 1: add Section "Decidability with computable runtime bounds" to writeup + update abstract/intro/status table/open points.
- DONE: writeup Section 6 "Decidability with computable runtime bounds" (Theorem D, Lemmas trace/candidate/scale/gstar/goods/descentbound/window,
  Algorithm 4 BoundedDecide, proof), abstract/intro/status table/open-points updated; 22 pp, clean build. Not implemented (bounds astronomical).
  Caveat: rests on Theorem M (unrefereed); Lemma window uses Jordan decomposition over Qbar for K.

## 2026-11-11 (later 8) — USER QUESTION: could we formalize this in Lean?
- Step 1: checking Lean toolchain / Mathlib availability (GI project) and Mathlib coverage (Coxeter, root systems, derived/triangulated cats,
  quiver reps, cluster algebras) to scope a feasible formalization.
- Lean scoping result: toolchain v4.30.0-rc2 + Mathlib in ~/math/GraphIsomorphismLog2/.lake/packages/mathlib. Mathlib has CoxeterSystem
  (length/inversions), finite RootPairing, triangulated/derived categories + t-structures, Ext, charpoly trace lemma; NO quiver representation
  theory / AR theory, NO infinite-Coxeter root systems / Tits cone / Dyer, NO cluster algebras.
  Feasible plan: Phase 1 (axiom-free): mutation, Lemma 2.1, trace bound, NZ formula B_t = C^T B0 C from sign-coherence (mu_k(B) = F^T B F,
  C' = C F with F = J_k + [eps B]_+^{k.}), certificate checker + soundness modulo 2 axioms (ST Thm 1.4 sufficiency, sign-coherence),
  kernel-checked instances. Phase 2: Sections 5-6 glue with Theorem M / Dyer / spectral facts as axioms. Theorem M itself: out of reach now.
  Awaiting user's choice of scope.

## 2026-11-11 (later 9) — USER REQUEST: separate agent to audit Theorem M
- User explicitly asked for a subagent (overrides the earlier no-subagent preference for this task). Launching a fresh general-purpose agent
  (independent eyes, no inherited context). Deliverable: docs/audit-theorem-M.md (per-step verdicts, gaps, fixes, numerical checks).
  Agent must not edit writeup/acyclicity.tex.

## 2026-11-11 (later 10) — USER REQUEST: explicit T(B) in the writeup (audit agent running in parallel; it only reads the tex)
- Derivation (beta = max|b|, A = 1+beta, Lam = n A^n, L = log(nA)): ||c||, ||c^-1|| <= Lam; adj entries X1 = (n-1)!(2Lam)^{n-1};
  candidates: weights <= sqrt(2Lam), A_Q <= 2 sqrt(Lam), Lam_Q = n A_Q^n, X2 = (n-1)!(2Lam_Q)^{n-1}; |Qcal| <= n!(2sqrt Lam)^{n^2/2}.
  Liouville: nonzero alg. integer, degree d, conjugates <= X => |xi| >= X^{1-d}.
  KEY SIMPLIFICATION (replaces window-based g_*): for delta-good u and simple root pi: phi_u(pi)/sqrt(u) >= min(delta,2) sqrt|p q|(pi)
  (transjective: sqrt(pq)|t-1|/sqrt t >= delta; regular: AM-GM), and sqrt(|P| |pq|) = sqrt(|xi| nu(Q_Sigma,v)) with
  nu = |chi(y-,e_v)chi(y+,e_v)|/chi(y-,y+) normalization-free, computed in slice-quiver coordinates => h_* = delta_* sqrt(xi_* nu_*).
  delta_* = (Lam+1)^{-n}/(2(2n+1)); gap rho - mu >= g0 = (2Lam^2)^{-n^3} (eta = rho^2 - lam lambar, degree < n^3);
  xi_* = (n^2 A^{n-1} X1^2)^{1-n}; nu_* = X3^{-2(n-1)}/X4, X3 = n A_Q X2, X4 = n^2 A_Q X2^2.
  R_* = 2 Lam X1 / h_*, N_* = n(1+R_*)^n, E_* = n! R_*^n, R1 = (2n sqrt Lam)^n R_*, window via Cauchy contour radius rho - g0/2.
  log bounds: log R_* <= 5n^4 L, log N_* <= 6 n^5 L, log M_* <= 4 n^4 L, log|Qcal| <= n^3 L  =>  T(B) <= (n(1+beta))^{8 n^5}.
- Step: add subsection "An explicit bound" to Section 6 + intro/status/remark updates.
- DONE: writeup §6.5 "An explicit bound" (Lemmas sizes/Liouville/lower/heights/caps, Theorem explicit runtime T(B) <= (n(1+beta))^{8n^5},
  log table, remark with magnitudes 10^1513 (3,1), 10^7398 (4,1), 10^9864 (4,3), 10^29402 (5,2)); intro, status table, Remark (i), open points
  updated. 25 pp, clean build. Backup of pre-edit tex: scratchpad/acyclicity.before_explicit.tex. Audit agent still running.

## 2026-11-11 (later 11) — USER REQUEST: read writing tips, make the writeup cleaner
- Step 1: look for local writing-tips files; else use standard math-writing guides (Halmos, Knuth et al., Tao, Serre/Kleiman...).
  Keep all \label names intact (audit agent is reading the tex).
- Sources read: Pak "How to write a clear math paper" (pdftotext of saved PDF, scratchpad/writing_dl/pak.txt), Tao advice list (blog),
  Halmos (scanned; used known headings). Checklist: short title; abstract 8-12 lines; no ToC; first theorem p.1-2; engaging first sentence;
  outline last in intro; final remarks section; one meaning per symbol; consistent terms; short sentences, few semicolons; no "clearly".
- Step 2: notation audit (grep) before editing. Labels must stay.
- Stage 1 done: new title/abstract (~10 lines)/intro (engaging opening, results first, idea, status, outline); ToC removed. Backup:
  scratchpad/acyclicity.before_style.tex. Stage 2: notation renames (P(Q,s)->kappa(Q,s), P_rho->pr_rho, N(phi)->Inv(phi), quadrants->O_i,
  s_j grid->s^{(j)}, g_0->sep, pi(Z)->psi(Z), no-stuck delta->gamma', g->omega, t->r, levels K->Omega, caps S->Y_*, M,M'->N_max,m_max, M_*->m_*).
- Stage 2 done: renames applied (nostuck lemma rewritten; Kronecker p_j -> a_j; closed O_4 named; TikZ quadrant figure added).
- Stage 3 next: sentence-level pass (semicolons, long sentences) + final-remarks restructure (validation before final remarks).
- Stage 3 done (42 sentence edits; AxisWalk M -> N_max fixed; validation criteria as itemize). Stage 4: final remarks restructure.
- DONE (style pass): stages 1-4 + defined "sign-passing"/"certifying"; final remarks restructured (validation now before final remarks);
  25 pp, clean build, no unresolved refs. All \label names unchanged. Backup before style pass: scratchpad/acyclicity.before_style.tex.
- AUDIT RESULT (agent, 2026-11-11): Theorem M proof correct as written; minor gaps G1 (strict signs p<0<q on regular R: q-part needs
  duality via kQ^op; only exceptional regular used), G2 (justify "T morphisms in degrees 0,1" via Hom(preinj,preproj)=0; sections reachable
  from {P_i} by sink/source moves), G3 (coinciding walls on the axis: walk passes chambers the axis does not meet; they are still slice
  chambers; "n walls per period" = with multiplicity; affects proofs of thm:walk / thm:decidable wording), G4 (citations for H5, A'Campo
  bipartite only). Numerics: 632 wild quivers, 44,280 pairs, 0 violations; cor:slicechamber exact on 3,792 samples. Report: docs/audit-theorem-M.md.
- USER: integrate audit fixes G1-G4 into writeup. Step 1: read docs/audit-theorem-M.md in full.
- Step 2: edits planned: perron(e)+proof (dlPT main thm for p, duality kQ^op for q; only exceptional used); (H3) refs; (H5) honest
  strict-dominance sourcing; Thm M Step 1 degrees-0/1 justification; prop:slice reachability + R[i] not in heart; Kronecker: E -> simple
  projective; NEW cor:intermediate (coinciding walls orthogonal; chambers between them are slice chambers); "n walls with multiplicity";
  thm:walk/thm:decidable wording + positivity of transport scalars; status + validation tables.
- DONE: audit fixes integrated (G1 perron(e) proof via dlPT + duality; G2 degrees-0/1 + reachability + R[i] not in heart; G3 new
  cor:intermediate + multiplicity wording + positivity of transport scalars in thm:walk/thm:decidable; G4 (H3) refs, (H5) honest
  strict-dominance note, Kronecker E -> simple projective). Status table + validation table updated. 27 pp, clean build.
  Backup before fixes: scratchpad/acyclicity.before_audit_fixes.tex.

## 2026-11-11 (later 12) — USER REQUEST: Lean-formalize the writeup; gnarly bits as axioms, expand over time
- Plan: (1) read writeup/acyclicity.tex in full; (2) set up Lean project lean/ (toolchain v4.30.0-rc2, reuse Mathlib build from
  ~/math/GraphIsomorphismLog2/.lake/packages/mathlib to avoid re-download); (3) concrete definitions (exchange matrices, mutation,
  mutation-acyclic, Coxeter/companion, c-vectors, certificate checker); (4) axioms file with literature + unproved-by-us results, each
  stated concretely (no opaque types) so they are faithful/true; AXIOMS.md tracking; (5) main theorem statements (soundness, completeness,
  decidability) proved from axioms; (6) axiom-free lemmas proved outright (mutation involutive, Lemma 2.1, trace bound, ...).

## 2026-11-11 (later 12) — USER REQUEST: .py should run the guaranteed-terminating algorithm, exact bigint arithmetic (no floats)
- Plan: new mutation_acyclic.py (old float version kept as mutation_acyclic_float.py). Exact Q(rho): integer polys in rho, rho isolated
  (largest real root of squarefree non-cyclotomic part, Sturm), dyadic intervals, zero test via gcd with h; strict dominance via exact
  Schur-Cohn on f(rho x)/(x-1); lam_pm, y_pm from Faddeev-LeVerrier adjugate (int polys in rho; rho^{-1} side scaled by rho^{n-1});
  rational grid s_j with s^{8(2n+1)} in [rho^{8j-1}, rho^{8j+1}] (=> log-spacing >= 3 delta > 2 delta, pigeonhole ok);
  uniform caps N_bar, E_bar (Lemma caps, exact ints); descent greedy with exact comparisons; walk <= n+1 chambers, exact exit walls;
  certificate window per chamber via rigorous Gelfand bound for c on ker lam_+ (and c^{-1} on ker lam_-) with outward-rounded dyadic
  interval matrices; restricted BFS (|b|<=2) for finite type; no UNKNOWN. No candidate filter / sign test (pruning only).
- Writeup: add remark "implemented variant" in 6.5 after this is tested.
- Step 2: wrote exact mutation_acyclic.py (Rho class with dyadic isolating interval + gcd zero test, Sturm isolation, Schur-Cohn,
  adjugate eigenvectors, rational grid, exact greedy descent, exact walk, Gelfand window with outward-rounded interval matrices,
  uniform caps, restricted finite search). Now smoke tests.
- Lean setup: project at lean/ (toolchain v4.30.0-rc2 binaries in ~/.elan/toolchains/.../bin run directly), mathlib rev 2f9133a; real copy
  (cp -a) of GI .lake/packages (7.1G) to avoid rebuild; disk 172G free.
- DESIGN (decided): all objects concrete (Matrix (Fin n) (Fin n) Int, mutation, seeds = mutation of (B,C) from (B0,1), real roots as
  inductive closure under simple reflections w.r.t. cartan B0 = 2 / -|b_ij|). Literature axioms: (ST) Speyer-Thomas Thm 1.4 as iff;
  (NZ) B_t = C_t^T B0 C_t for upper-labelled acyclic B0; (Kac) real roots are >=0 or <=0. Our claim (axiom, unrefereed):
  small_seed: mutation-acyclic skew B has an acyclic B0 and seed t with B^t = relabel B and |entries of B0, C_t| <= certBound n beta,
  certBound = 2^((n(1+beta))^(8n^5)) (from Thm D + Lemma caps: entries <= n Lam^{m*} R1; finite type via FST path bound).
  Direct certificate (B0, r, sigma), r listed positives-first: V0 B0 skew+upper; V1 roots; V2 same-sign obtuse; V3 no neg before pos
  and s_{r0}..s_{r(n-1)} = coxeter B0; V4 B(sigma a)(sigma b) = r_a^T B0 r_b. Soundness: ST<= + NZ. Bool checker with root descent
  (fuel = height). Decision procedure = search over certs with entries <= certBound (computable Lean def); correct modulo axioms.
  Then: Theorem A (algorithmic form, via Lemma coxeter (b)), Lemma trace, Lemma coxeter; roadmap doc for decomposing small_seed.
- Exact version: selftest 49/49; cmp vs float on n4 W<=2 (266): all agree, classes match, tmax 2.6 s, 0 cap hits. Next n4W3 (2277), n5W1 (268).
- Exact vs float: n4 W<=3 (2277) all agree, tmax 5.5 s; n5 W=1 (268) all agree, tmax 49 s; 0 cap hits. Next: n5 W2 sample 200 + YES stress.
- Writeup: added Remark rem:exactimpl (6.5) + pointer in Remark impl (Section 3). Waiting: n5W2 sample (200) + YES stress (50) — bg task.
- Git repo initialized (user request, 2026-11-11), initial commit 7463ac4. Commit at milestones.
- Sanity test (Tests/Sanity.lean): mutated §3.3 example matches writeup. Full test was exponentially slow (lazy function matrices
  recompute entries along mutation sequences) -> memoize via Array tabulation in test code.
- BUG found (termination audit): ExactOrder.power(m) was recursive -> RecursionError for windows > ~1000. Fix: iterative.

## 2026-11-11 (later 13) — USER: does it output the mutation sequence to an acyclic quiver?
- Only in finite type (BFS path). Plan: from c-vector cert build extended matrix [B; C] (column sigma_a of C = V[a]); best-first search on
  sum|C| with extended mutation until B acyclic. Terminates: C determines seed (g-vectors, NZ/DWZ), finitely many C with sum|C| <= F,
  initial seed (C = I, B acyclic) reachable. Attach path to every YES; verify_certificate checks path when present.

## 2026-11-11 (later 14) — USER: in phylliida.github.io make quiver3.html = quiver.html + "extras" after Principal Framing running the
   mutation-acyclicity test (port of exact mutation_acyclic.py to JS/BigInt) and showing the mutation graph with the path. quiver.html unchanged.
   Delegate to a fresh agent (user suggested; context budget).
- Launched porting agent (general-purpose, fresh context): quiver3.html (copy of quiver.html + EXTRAS button after PRINCIPAL FRAMING),
  JS/BigInt port of mutation_acyclic.py in a Web Worker, d3 mutation-path graph, Node-based comparison vs Python. No commits; quiver.html untouched.
- Sanity tests PASS (Tests/Sanity.lean, array-based; crossCheck = array code agrees with seedOf/cartan/coxeter on all sequences of
  length <= 2): 1750 random seeds, 9 initial quivers (ranks 2-5, Dynkin/affine/wild): NZ formula, c-vectors sign-coherent real roots,
  same-sign obtuse, positives-first order with product = coxeter. Lesson: Lean compiler eta-expands defs returning functions ->
  Mat-valued code can't be memoized; use Arrays for bulk computation.
- Next: Axioms.lean (ST 1.4 iff, NZ, Kac positivity), Certificate.lean (direct certificate soundness).
- ST source (arXiv e-print 1203.0277, scratchpad/st_src/main.tex) read: Thm "characterize" (= Thm 1.4) matches our axiom verbatim
  (roots; same-sign => (v_i,v_j) <= 0; positives-first order with product of reflections = s_1...s_n); mutation rule matches
  ([a]_-[b]_- = [-a]_+[-b]_+); 2x2 example matches Seed.mutate. Thm 7.2 (GoodStuffRepThry) gives b^v via Ext of noncrossing V_i;
  NZ form C^T B0 C derived in writeup Thm 2.2(b) proof; also NZ + DWZ sign-coherence. Writing Axioms/Literature.lean now.
- DONE: Axioms/Literature.lean (speyerThomas iff, exchange_eq_cT_mul_mul_c, realRoot_nonneg_or_nonpos); Certificate.lean
  (Certificate, Valid, Valid.exists_seed / Valid.mutationAcyclic: Theorem A direct form, from ST + NZ); Checker.lean (rootDescent,
  isRealRootB, Certificate.check, check_sound [no Kac], check_complete [Kac]). All compile.
- Next: Examples.lean — kernel-check §3.3 certificate with decide (watch kernel cost of lazy vectors).
- DONE: Examples.lean: §3.3 certificate (direct form: B0 = Q_Gamma relabelled by pi=(1,0,3,2), r = rows of C with g=-1,
  sigma = swap 1 2) kernel-checked by `decide +kernel` in seconds; axioms: cert33_check none beyond std; B33_mutationAcyclic uses ST+NZ;
  B33_mutationAcyclic' axiom-free via known sequence [1,2,0,3,1]. Tests/Axioms.lean prints axiom deps.
- Next: Axioms/Claims.lean (smallSeed, our claim from Thm D + caps), Decide.lean (decideMA over cert box, correctness).
- DONE: Axioms/Claims.lean (smallSeed + derivation note; maxAbs, certBound), Decide.lean (intBox/matBox computable, certSearch K B,
  decideMA = certSearch certBound, mutationAcyclic_of_decideMA, exists_small_certificate, decideMA_iff). Tests/Decide.lean: certSearch 1
  runs on rank-2 examples (true/true/false). Root module QuiverMutation.lean; full lake build clean; no sorry/native_decide.
- IDEA (next): prove exchange_eq_cT_mul_mul_c from speyerThomas + Kac: sign-coherence of c-vectors (ST => roots, Kac => sign) and
  NZ induction: if column k of C_t is eps-signed, C' = C F_eps, F_eps = J_k + row k [eps b_kj]_+ (j != k), and mu_k(B) = F^T B F
  for skew B. Then literature axioms = ST + Kac only.
- DONE: NZ.lean: rowE, mutate_eq_transpose_mul_mul (mu_k B = F^T B F, F = 1 + rowE), mutate_C_eq_mul, cvec_signCoherent,
  exchange_eq_cT_mul_mul_c now a THEOREM (from ST + Kac); axiom removed. Literature axioms = speyerThomas + realRoot_nonneg_or_nonpos.
  Docs updated (AXIOMS/README/ROADMAP; ROADMAP uses LaTeX labels not numbers).
- Next: Lemma coxeter (Coxeter.lean), Theorem A algorithmic (TheoremA.lean), trace bound (Trace.lean).
- DONE: Coxeter.lean: IsUnitri, partialProd, mul_reflProd_simple (V (s_1..s_n) = -V^T, writeup Lemma coxeter(b), row-by-row
  invariant as in the writeup), coxeter_preserves (a), cartan_eq_companion_add, companion_mul_coxeter (U0 Phi = -U0^T).
- Next: Trace.lean: X = sum_{k<n} N^k (N = 1 - U >= 0 strictly upper, N^n = 0), X U = 1 (geom_sum_mul_neg), Phi = -X U^T,
  termwise X_ij U_ij <= [i=j] - [i<j] b_ij^2 => sum_{i<j} b^2 <= n + tr Phi.
- DONE: Trace.lean: strictUpper, companionInv = sum_{k<n} N^k (nonneg, diag 1, >= b_ij), companionInv_mul, sum_sq_le_trace
  (writeup Lemma trace), axiom-free. README/ROADMAP updated. Lean total ~1190 lines, no sorry.
- STOP POINT (Lean, 2026-11-11): build clean; axioms: speyerThomas, realRoot_nonneg_or_nonpos (literature), smallSeed (ours).
  Next per ROADMAP: general-basis Lemma coxeter(b), Theorem A algorithmic form, Lemma sizes/liouville, candidate set, Kac positivity.

## 2026-11-11 golfed implementation
- Task (user): golfed .py of the exact guaranteed-terminating algorithm, 100-200 lines, still provably always YES/NO.
- Plan: read mutation_acyclic.py, identify minimal pieces (exact rho arithmetic, orders, grid/window, descent, walk, certify,
  finite fallback), write mutation_acyclic_golf.py, cross-check vs mutation_acyclic.py on test sets.

## 2026-11-11 (later 13) — USER REQUEST: prove ALL results of the writeup in Lean, then the axioms
- Rule: literature facts = axioms (concrete or via an abstract derived-category model with literature axioms); every result of
  OUR writeup (levels, homclosure, kronecker, Thm M, section, slicechamber, intermediate, axis, transport, nostuck, descent,
  certexists, signstable, B, walk, D lemmas, explicit, lorentz, perron (a)(d) + our parts of (b)(c)(e), tits, Theorem A alg.) proved.
- Tracker: lean/PROGRESS.md (every writeup label -> Lean name -> status). Commit after each file.
- DESIGN NOTES (decided):
  * Layer R (concrete root system): IsW (group gen. by simple reflections), real roots, s_v for roots, s_{wv} = w s_v w^-1,
    s_i permutes Delta+ \ {e_i} (Kac). Functionals phi : Fin n -> R, generic, P_phi, Inv, Lemma tits.
  * Layer S (spectral): "wild" := Phi has eigenvalue of modulus > 1 (concrete). (H5) axiom: rho > 1 simple strictly dominant
    real eigenvalue with positive eigenvectors y+- (dlPT90/Ri94/AC76; strict dominance for cyclic quivers UNSOURCED -> flagged).
  * Layer D (derived category model): structure with Obj, cls, shift, tau, hom dims; axioms H1-H4, Serre, Euler, projectives,
    transjective T indexed by Z x Fin n (tobj (m,i) = tau^m P_i), ZQ0^op arrows concrete, directedness, irreducible => nonzero,
    Kronecker (Bondal), exceptional-pair cone, dlPT asymptotics for regular R, Kac theorem, slices (Prop slice, Ha88/Ri84).
    Key derived fact: on T, Hom(X,Y) != 0 <=> chi0(X,Y) > 0 (X != Y), so Theorem M has a concrete statement.
- ERRATA found while planning (to report / fix in tex at the end):
  E1. Lemma tits: "Pi_phi consists of the indecomposable elements of P_phi" is FALSE for real roots: Kronecker (b12=2),
      (2,1) is a positive real root not a sum of two positive real roots, yet not simple. Uniqueness of the simple system of a
      positive system still holds (heights argument: u Delta+ = Delta+ => u permutes simples). Fix wording + Cor slicechamber proof.
  E2. (H4) "positive real roots = classes of exceptional modules" is doubtful for wild quivers (real non-Schur roots); the proofs
      only need Kac's theorem (every positive real root is the class of an indecomposable module) and perron(e) for ALL regular R.
      Replace R^exc by "regular indecomposables with real-root class". (Check literature before asserting falsity.)
- DONE: Reflections.lean (moved generic lemmas from Checker), Weyl.lean (IsW, comp, exists_inv, bil_mulVec, isRealRoot_iff_exists,
  reflMat_mulVec_conj, reflMat_neg, reflMat_mul_self, IsRealRoot.reflMat_isW, reflSimple_nonneg_of_ne [Kac], realRoot_nonneg_xor).
- NOW: Moves.lean (IsWgen, Reachable, invariant: W_gamma = W and e_k = eps M gamma_l), then TheoremA.lean (algorithmic):
  P = matrix with columns gamma(pi a); G = P^T U P unitriangular nonpos => B0 := quiver of G (companion B0 = G);
  hr: P r_k = g c^m e_k; proof: (a) roots via W_gamma = W_U and P^-1 conjugation; (b) product: c P = P Phi0 from Lemma coxeter
  twice (P^T U (cP - P Phi0) = 0); (c) obtuse via isometry + StOk; (d) exchange via chi_U(c x, c y) = chi_U(x,y);
  (e) positives-first via stable-partition lemma for list products (neg-before-pos pairs commute since U_ab = 0).
- DONE: Moves.lean (IsWgen, Reachable, MoveInv, Reachable.moveInv, Reachable.isWgen_iff), CoxeterPow.lean (coxInv, coxUnit, coxPow
  m : Z, isW_coxPow, coxPow_preserves, coxPow_inv, coxPow_commute).
- NOW: TheoremA.lean (quiverOfGram, StOk, colMat, transport lemmas, posFirst permutation + stable partition, theoremA).
- Design (golf): Z[rho] as fixed-length int lists mod h; Rho = dyadic isolating interval + gcd zero test; Graeffe test
  for cyclotomic f (replaces strip_cyclotomic); descent cap = T(B) = (n(1+beta))^(8n^5) >= N_* (Thm explicit); no E cap;
  grid j=0..n (n+1 points suffice by the pigeonhole of Lemma goods); Gelfand on E_e = M^e - rho^e y lam/(lam y) exactly
  in Z[rho] (no interval matrices; window: |alpha_k| min|w_i| (rho/th)^m > ||G^-T|| C); path via best-first on sum|C|.
- golf v1 (276 lines) works: selftest 49, disc 4, r4b2 266 -> 0 disagreements with exact (answers, paths acyclic,
  reflection classes); golf tsum 124 s vs exact 212 s. Copy at scratchpad/golf_v1.py; r4b3 running (cmpg_v1_r4b3.out).
  Next: compress to <= 200 lines.
- Porting agent finished quiver3.html (js/mutationAcyclic.js; 0 disagreements JS vs Python; 11 rank-5 cases time out
  600-900 s in both). Report to user.
- DONE: TheoremA.lean: quiverOfGram, StOk, colMat, bil_mulVec_mulVec, reflMat_transport, prod_map_filter (stable partition),
  exists_perm_filter_first, det_eq_one_of_unitri, theoremA (algorithmic Theorem A) — axioms: ST + Kac. Full build OK.
- NEXT: spectral layer + derived-category model design (see plan below), Lemma tits.
  Model fields planned: Obj, cls, sh, tau, hom : Obj->Obj->N, P i; cls_sh, cls_tau (Phi), U0^T cls(P i) = e_i; hom_sh, hom_tau,
  sh_tau, serre (hom X (sh Y) = hom Y (tau X)); IsMod, mod_or/mod_unique (H1), hereditary vanishing, euler_mod; tobj (m,i) =
  tau^m P i, IsMod for m<=0, IsMod (sh tobj) for m>=1 (H2); tobj injective, cls injective on T, T disjoint sh T (non-Dynkin);
  vanishing preinj->preproj, reg->preproj, preinj->reg (H3); path-directedness (ZQ0^op arrows (m,j)->(m,i), (m,i)->(m-1,j) for
  i->j); arrows => hom != 0; hom X X >= 1; Kronecker (Bondal) sequence; exceptional-pair cone (Z: cls = cls B - cls A,
  hom B Z != 0, hom Z (sh A) != 0); dlPT limits for regular modules (both directions); Kac (positive real roots = cls of
  modules); classes of T are real roots; Prop slice (sections -> positive systems w Delta+, triangular Gram, Q_Sigma).
- STRATEGY: blueprint-first for the remaining big layers (state everything, sorry for laborious own results, fill later; track
  sorries in PROGRESS.md). Order: Functional/tits -> Spectral (H5 axioms split: literature part + dominance claim) -> Derived model
  -> Transjective (levels, homclosure, kronecker, Thm M) -> Slices -> Axis/transport -> SeedOrder -> Descent (Dyer, nostuck) ->
  Completeness (B) -> Walk (B') -> Decidability (§6) -> Lorentz. Perron (d) provable via Gelfand formula
  (Mathlib Analysis/Normed/Algebra/GelfandFormula: pow_norm_pow_one_div_tendsto_nhds_spectralRadius) on N = Phi/rho - E.
- NOW: Functional.lean: ev, precomp, Generic, PosSys, Inv, Lemma tits (induction on ncard Inv), simple systems unique (heights).
- DONE: Functional.lean: ev, precomp, Generic, PosSys, InvSet, WPos, tits (Lemma tits main part), finite_posSys_le,
  simple_system_unique (heights argument; corrected form of the "indecomposable" claim, erratum E1).
- NOW: Spectral.lean: toReal, IsConnected, IsWild (charpoly root over C of modulus > 1), SpectralData (rho, simple, maximal,
  y+- positive eigenvectors), axiom H5a (dlPT90/Ri94) Nonempty SpectralData; axiom H5b (dominance; A'Campo trees; UNSOURCED);
  projClass i = companionInv^T e_i; tclass m i = coxPow m projClass; pF, qF functionals; perron (a),(b).
- DONE: Spectral.lean: toReal, vR, chiR, chiR_mulVec_coxeter, chiR_coxeter_coxeter, Adj/IsConnected, coxPoly, IsWild, SpectralData,
  axioms spectralData_nonempty (dlPT/Ringel) + spectral_dominant (CLAIM), projClass (+ bil_projClass), tclass, ellP/ellM/pF/qF,
  perron (a) ellP_coxeter/ellM_coxeter, perron (b) pF_projClass/qF_projClass. No sorry.
- MODEL PROOF CHECK (done in head, all OK): homclosure from H1+hereditary+serre+vanishing; T_degrees (Hom between T objects only
  in degrees 0,1) from same; Kronecker lemma via sequence axiom + homclosure + quadrant algebra + levels (finitely many objects per
  level); Thm M via max k (levels), no-cycles (combinatorial ZQ0^op potential (m,i) lex-decreasing), cone axiom, mediant.
  Arrow convention: tobj (m,i) = tau^m P_i; arrows (m,j)->(m,i) and (m,i)->(m-1,j) for each arrow i->j (B i j > 0, so i<j).
  perron(e) needs dlPT limit field + perron(d) (Gelfand, to prove) + perron(c).
- NOW: Derived.lean (DerivedModel structure + axiom derivedModel_nonempty), then Transjective.lean.
- DONE: Derived.lean: TArrow/TPath (ZQ0^op), IsSection, structure DerivedModel (fields with sources), axiom derivedModel_nonempty.
- NOW: Transjective.lean: arrow_lt, TArrow.lex, TPath lex-monotone/antisymm, tau_path, arrow_mesh; model: tobj, cls_tobj, hom_shpow,
  InT/Preproj/Preinj/Regular, homclosure, T_degrees, levels. Then PerronLimit.lean (perron (d) sorry, (c),(e)), TheoremM.lean.
- golf v5 = mutation_acyclic_golf.py, 200 lines, max line 125. Changes vs v1: inverse via Faddeev-LeVerrier, comps by
  label propagation, one search() for path + finite type, window m by doubling search, Gelfand accepts only e >= 4
  (e = 1, 2 gave poor theta, windows 30x the exact ones). Rank 4: r4b2 266 + r4b3 100 + selftest 49 + disc 4: 0 bad,
  golf tmax 1.5 s (exact 4.2 s), tsum about half the exact. Rank 5 |b|=1 (268) golf vs float running: cmpg_n5W1.out.
- Rank 5 |b|=1 (268): golf vs float 0 disagreements (169 YES / 99 NO, same as exact's earlier run), paths acyclic,
  classes match; golf tmax 29.9 s, tsum 1344 s (exact earlier: tmax 49 s, tsum 2984 s; machine heavily loaded now).
- DONE: Transjective.lean: lt_of_arrow, LexLE, TArrow.lex, TPath.lexLE/le_fst/antisymm, TArrow.mesh, exists_neighbour, tau_path;
  DerivedModel: tobj, InT, IsPreinj, IsRegular, sh_zpow_add, hom_sh_zpow, hom_tau_zpow, sh_tau_zpow, tobj_tau(_inv), tobj_injective,
  tobj_eq_sh_pow, T_degrees, levels, cls_tobj, homclosure. (perm_apply_inv/perm_inv_apply helpers.)
- NOW: PerronLimit.lean (ellP_yp_ne_zero, perron_limit_plus/minus: SORRY placeholders, to prove via Gelfand), Perron.lean (model:
  ev pF/qF on coxPow powers, T values, perron (c) ellP_yp_pos, ellM_ym identity, perron (e) regular), then TheoremM.lean.
- DONE: PerronLimit.lean (coxInvR, ellM_ym_eq proved; ellP_yp_ne_zero, perron_limit_plus/minus = SORRY), Perron.lean (uval,
  ev_pF/qF_coxeter, ev_pF/qF_coxPow, pF/qF_tclass (+pos), uval_tclass, model: tclass_nonpos, ellP_yp_pos (perron c),
  perron_regular (perron e)).
- NOW: TheoremM.lean. Plan: pv/qv/uT on objects; kseq (Chebyshev a_j) with a_{j+1} >= a_j + 1; closed form of Kronecker classes;
  kronecker_lemma (contradiction via quadrant + levels + finite levels sets, Set.Finite.of_finite_image); step lemma (max k via
  Nat.findGreatest, cone, homclosure, mediant) ; theoremM by iterating ratio >= rho^{2k} vs bound Omega.
- DONE (big): TheoremM.lean: mediant_ge/le, kseq (+mono), pv/qv/uT, uT_eq/uT_shift, exists_level_lt/gt, kronecker_lemma,
  Viol, viol_step, ratio_bound, theoremM. Axioms of theoremM: only sorryAx (from perron (d) sorries); model D is a parameter.
- NEXT: prove perron (d) (PerronLimit.lean sorries: ellP_yp_ne_zero, perron_limit_plus/minus) via Gelfand formula; then concrete
  Theorem M corollary; Lemma section, slicechamber, intermediate, axis.
- DONE: DominantLimit.lean (maxGenEigenspace_eq_span, eq_smul_of_eigvec, dot_left_right_ne_zero, tendsto_pow_entry_zero via
  Gelfand + linfty op norm, toC/vC, dominant_limit), PerronLimit.lean sorries discharged (charpoly_coxInv: Psi = U^-T Phi^T U^T,
  charpoly_mul_comm). Theorem M axioms now: propext, Classical.choice, Quot.sound, spectral_dominant. NO sorry anywhere.
- NEXT: concrete corollaries + Lemma section (combinatorial), Cor slicechamber/intermediate, Lemma axis, transport.
- NOW: Slices.lean. Part A: projClass = s_n...s_{i+1} e_i (induction: x^(k) supported on {i..k}, chi0(x^(k), e_j) = delta_ij for
  j <= k), hence T classes are real roots. Part B: Lemma section (succ-closed + tails => k_i - k_j in {0,1}: (k_i,i)->(k_i-1,j),
  (k_j,j)->(k_j,i)). Part C (model): module trichotomy, real roots = +-cls T, +-cls R; phiU = u q - p; Lemma axis (a)(b)(c);
  Cor slicechamber (k_u from u(m,i) = rho^{2m} u0 monotone; Thm M => succ-closed; slice field).
- DONE: ProjRoots.lean: projVec, projVec_spec, projClass_eq_projVec ([P_i] = s_{n-1}..s_{i+1} e_i), projClass_isRealRoot,
  tclass_isRealRoot.
- DONE: Slices.lean: isSection_of_succClosed (Lemma section), phiU, module_trichotomy, realRoot_cases, cls_tobj_isRealRoot,
  Lemma axis (ev_phiU_tobj, ev_phiU_regular, phiU_generic, posSys_phiU, invSet_phiU_finite, ev_phiU_shift), slicechamber.
- NEXT: Cor intermediate; Dyer axiom + Lemma nostuck; Descent (relation) + Prop seedorder (ST Thm 1.1 axiom) + transport +
  Prop descent; certexists; tau-shift axiom; signstable; Thm B; walk + B'; §6; lorentz.
- PLAN seedorder: axioms igusaSchiffler (reflection factorization of Phi by real roots => chi0(v_b, v_a) = 0 for a<b) and
  bdsw (such reflections generate W). Prop seedorder from ST 1.4 (positives-first order tau) + IS + NZ + ST(2); neg-before-pos
  vacuous. Testing IS numerically first (Tests/Sanity.lean extension).
- PLAN later: Dyer axiom concrete (two forms: rank-2 canonical simple system; obtuse generating subset of P = simple system);
  Descent as relation; nostuck; Prop descent; transport; certexists; tau-shift axiom; signstable; B; walk; B'; §6; lorentz.
- DONE: axioms igusaSchiffler (tested: runIS, 660 seeds, all product-Phi orders) + bdsw_generate; SeedOrder.lean: skew_eq_companion,
  bil_cartan_eq, seedOrder (Prop seedorder a,b,c + positives-first + roots), coxeter_conj_of_gram, transport_coxeter.
- NEXT: Descent.lean: IsWgenI (general index), Dyer axioms (rank-2 canonical simple system; obtuse generating subset of wDelta+
  = simple system), dihedral normal form (M in <s_g, s_g'> is omega^k or omega^k s_g), nostuck, descent relation, termination,
  Prop descent. NOTE: writeup's nostuck "Delta(W') = W'{+-g,+-g'}" is right via dihedral normal form (det); avoid orthogonal-
  complement argument (form may be degenerate).
- DONE: Axioms/Dyer.lean (IsWgenI, dyer_rank2, dyer_simple_system); NoStuck.lean (det_reflMat, eq_or_eq_neg_of_reflMat_eq,
  reflUnit, refl_conj_zpow, dihedral_normal_form, isW_zpow_of, det_units_zpow_eq_one, InSpan2, bil_comb, refl_mem_dihedral,
  branch_pos, branch_pairing_pos, isWgenI_fin_zero/one, bil_comb2, nostuck). NOTE: nostuck needs hypothesis gamma != gamma'
  (writeup implicit: basis vectors distinct).
- NOW: Descent.lean: normPos, DStep, invariant (PosSys, det colMat unit, generation), step preserves invariant, termination
  (finite states + strictly decreasing potential), terminal => obtuse (nostuck) => = simple system (Dyer). Then transport to
  U-side and Lemma transport.
- DONE: Descent.lean: normPos, DStep (relation, any pair), DInv (PosSys, unimodular colMat, generation), DStep.inv, ev_le, sum_lt,
  descent_terminates, terminal_obtuse, descent_terminal, dstep_transport.
- ASSESSMENT: remaining §5: transport (needs model: kappa+ kappa- < 0 via perron c), descent assembly at seed orders, certexists,
  tau-shift axiom, signstable, Thm B, intermediate, walk + B'. §6: candidate (easy), scale, gstar, goods, descentbound, window,
  sizes, liouville, lower, heights, caps, explicit (analytic number theory heavy). Plan: finish §5 first, then §6 / derive smallSeed.
- ERRATA added: E3 (Theorem B: idealized Alg 1 may not terminate at earlier non-seed orders; formalize as existence of a
  succeeding order/s), E4 (nostuck needs gamma != gamma').
- NOW: Transport.lean (model namespace): left-eigenvector uniqueness for Phi^T and Psi^T, transport (a) kappas, kappa+ kappa- < 0
  via L x = kappa+ y- + kappa- y+ and isotropy, (b) psi_s o L^-1 = eta phi_{u(s)}.
- DONE: Transport.lean: transpose_mulVec_eq_of_left, left_eig_eq_smul_ellP/ellM, ellM_coxInv, chiR_self_eig_zero,
  eq_zero_of_chiR_forall, DerivedModel.transport (kappa+ kappa- < 0), transport_axis (psi_s = eta phi_{u(s)} o L).
- NOW: DescentSeed.lean: prop_descent (U-side): termination via dstep_transport; terminal lifts (reverse transport);
  L o Gamma = simple system; slicechamber + simple_system_unique => permutation => triangular Gram.
- DONE: DescentSeed.lean: dstep_lift, exists_perm_of_simple, DerivedModel.prop_descent (termination + triangular Gram of every
  terminal output at a seed order). No sorry.
- NEXT: certexists (needs H5 for Q_Gamma + perron d in Gamma coords), tau-shift axiom, signstable, Thm B (E3 form).
- DONE: Certexists.lean: sgnZ, sign_facts, sgnZ_pm, sgnZ_mul, toReal_pow', certexists_plus (output = exactly theoremA's
  hypotheses: m, g', r with colMat r = g' c^m e_k, nonzero, sign-coherent, StOk). LESSON: never name a local `Pi` (clashes
  with namespace Pi); avoid `set` on expressions appearing in types of data hypotheses (SpectralData) — take them as
  parameters with defining equations instead. NOTE: StOk is NOT invariant under global sign flip (second clause).
- STATE (2026-11-11 late): build clean, no sorry. Remaining: certexists_minus; tau-shift axiom; signstable; genericity (transport c:
  rho^{2k} not rational); Thm B assembly (E3 form); intermediate; walk + B'; §6 (candidate, scale, gstar, goods, descentbound,
  window, sizes, liouville, lower, heights, caps, explicit) + derive smallSeed; lorentz; Cor class (CK2 axiom).
- DONE: certexists_minus. STOP POINT (usage limit, 2026-11-11): build clean, no sorry.
  NEXT (in order): tau-shift axiom (flag: sketched in writeup) + Prop signstable; genericity (transport c: rho^{2k} not rational);
  mutation preserves connectivity; Theorem B assembly (E3 form, negation lemma DStep psi <-> DStep (-psi) (-Gamma));
  Cor intermediate; axis walk + Theorem B'; §6 lemmas + derive smallSeed (explicit bounds); Prop lorentz; Cor class (CK2 axiom).
- RESUMED (usage limit reset). DONE: Axioms/TauShift.lean (tauShift, flagged sketched claim), SignStable.lean
  (ev_qF_ne_zero, signstable).
- NOW: Genericity.lean: rho, rho^-1 integral over Z (eigenvalues of integer matrix); rho^{2k} not rational (k != 0);
  pigeonhole over n+1 rationals => some s with phi_{u(s)} generic.
- DONE: Genericity.lean (isIntegral_of_eigvec, rho_isIntegral, rho_inv_isIntegral, int_of_isIntegral_rat, rho_zpow_ne_rat,
  exists_generic_s), ConnMut.lean (mutation/relabel preserve connectivity).
- NOW: strengthen prop_descent output (mutation equivalence of Q_Gamma with B0), DStep negation lemma, spectral radius
  uniqueness for equal coxPoly, TheoremB.lean assembly (statement: exists order sigma; charpoly(c_U)=coxPoly; forall normalized
  lambda+-: lambda- no zero entry & StOk(U, g sgn lambda-); forall S (n+1 pos rationals) exists s in S: descent terminates and every
  terminal output has triangular Gram, connected Q_Gamma, and Certify data (theoremA hypotheses)).
- DONE: TheoremB.lean: ev_neg_fun, normPos_neg_fun, dstep_neg, rho_le/eq_of_coxPoly_eq, charpoly_eq_of_conj,
  coxPoly_eq_of_charpoly, isWild_of_coxPoly_eq, det_isUnit_of_gram, gramOf, CertifyOK, isWgen_of_list, gramOf_neg,
  DerivedModel.theoremB (E3 form). prop_descent now also exports mutation equivalence of Q_Gamma with B0.
  Axioms of theoremB: bdsw, dyer x2, IS, Kac, H5 (spectralData_nonempty), spectral_dominant, ST, tauShift (+ model D param).
- NEXT: Cor intermediate; axis walk + Theorem B'; §6; lorentz; Cor class.
- DONE: ReflClass.lean (IsSinkOrSource, ReflStep, ReflEquiv, MutEquiv (+symm, trans), axiom calderoKeller, cor_class).
- NOW: Intermediate.lean: euler_T (chi0 on T objects = hom - hom[1], via T_degrees r in {-1,2}); (a) equal-u objects:
  Hom^. = 0, orthogonal classes; (b) S'_J = S'_{u-} u J is T>=Sigma_J (Lemma section) -> slice positive system;
  (c) simple-root lemma: positive systems differing by one sign => the root is simple; crossing gives P_{J\{j}}.
- DONE (Intermediate.lean, part c core): wPos_mul_simple (w s_i Delta+ = flip of w e_i), simple_of_flip.
- NOW: Intermediate.lean rest: euler_T (4 cases via tobj_isMod / sh_tobj_isMod, T_degrees, hom_vanish), (a) homAll_eqU,
  bil_cartan_eqU, reflMat_comm_of_bil_zero; generic exists_section_of_tail (succ-closed + down-closed + bounded + nonempty);
  SJ := {uT < u-} u J, PSet S' (positive system description), (b) intermediate_section (+ D.slice), (c) pset_flip via
  wPos antisymmetry, intermediate_cross; posSys_phiU = PSet {uT < u} for generic u (u+ and u- ends).
- DONE: Intermediate.lean complete ((a) homAll_eqU/bil_cartan_eqU/reflMat_comm_eqU, euler_T; (b) intermediate_section;
  (c) intermediate_cross + intermediate_ends). Full build OK. Committing.
- NEXT: axis walk + Theorem B'. Plan: formalize the walk abstractly: chambers along the axis as a sequence of Weyl elements
  w_0, w_1, ... with w_{t+1} = w_t s_{i_t}, each WPos = PSet(S'_t) for a tail set; show reachability of the target chamber
  (S' of the slice Q1 in the transported model). Need to study writeup proof more closely.
- PLAN Theorem B' (no new axioms needed):
  * Walk.lean: WalkStep S a b Γ Γ' (exit wall i: ev b (Γ i) < 0, minimal exit param ev a/(-ev b), Γ' = s_{Γ i} Γ);
    walkStep_neg, walkStep transport by L (positive scalars). Q-frame (model D): IsLevel S' := {uT<u*} ∪ J (J ⊆ E(u*));
    State Γ S' := Γ = w e∘τ, WPos w = PSet S', IsLevel S'. Increasing u (a=ellP, b=qF): step adds min-uT y ∉ S'
    (exit walls = -[y], y ∉ S', param uT y; -[y*] simple via pset_flip'). Decreasing (a=qF, b=ellP): removes max-uT y ∈ S'.
    level sets are sections (no gap hyp needed) -> slice chamber -> triangular gram. Measure: ncard between u0 and u1.
    pset_standard: PSet {x.1 <= 0} = WPos 1.
  * Q1Axis.lean: Q1 = quiverOfGram(slice gram at generic u); P = colMat(w e∘σ) maps Q1 real roots to Q0 real roots, Q1
    positive roots into PosSys0(phi_u). ellP0∘P = cp ellP1, ellM0∘P = cm ellM1 (left eigvecs). Positivity of phi_u∘P on
    Q1 preprojectives (x.1<=0) and preinjectives (-cls, x.1>=1) + u-values -> 0 / -> inf forces cp, cm > 0 and
    {uT1 < u cm/cp} = {x.1 <= 0}: standard chamber of Q1 is an axis chamber.
  * TheoremBp.lean: Q1-pattern seed t with B^t ~ B, seed order, descent terminal = axis chamber (need prop_descent variant
    exporting L Γ = w e∘τ), walk both directions triangular, the right direction reaches {uT<u1} -> CertifyOK with m=0.
    Stopping rule of Alg 3 ("until sign patterns stabilized / >n walls per period") NOT formalized; walk unbounded.
- 2026-11-11: user asked for Rust (WASM for quiver3.html + standalone CLI). Toolchain present (rustc 1.93, wasm32 target,
  ~/.cargo/bin/wasm-pack). Launched background agent: crate ~/math/quiver-mutation/rust/, wasm into phylliida.github.io
  wasm/ (or js/), quiver3.html uses WASM with JS fallback, tests vs py_/js_*.jsonl, no commits, quiver.html untouched,
  agent notes in rust/NOTES.md. Report its results when it finishes.
- DONE: Walk.lean (WalkStep, transport/neg lemmas, pset_flip', pset_standard, IsLevel/WState, level_slice, wstate_slice,
  walk_inc_step/walk_dec_step, exits, reach, walk_inc_reaches/walk_dec_reaches (measure = ncard), wstate_standard).
- NOW: Q1Axis.lean (standard chamber of slice quiver Q1 is an axis chamber).
- User: standalone Rust app must be a single self-contained Linux exe (no runtime deps). Relayed: static musl build, verify with file/ldd, binary at rust/dist/mutation-acyclic.
- DONE: Q1Axis.lean: isRealRoot_transport, standard_axis (no derived equivalence needed; only PosSys(phi_u) = WPos w).
- NOW: TheoremBp.lean. Need prop_descent variant exporting L Γ = w e∘τ with WPos w = PosSys(phi_u) (WState start).
- DONE: DescentSeed refactor (descent_start_inv, prop_descent_terminal); TheoremBp.lean helpers (CertifyOK0, GramOK,
  WalkOK, WalkReaches, neg lemmas, frame_reach, gramOK_of_slice, walk_conclusion). NOW: theoremBp assembly.
- DONE: TheoremBp.lean: theoremBp (Theorem B'), axioms: literature + spectral_dominant + derivedModel_nonempty, NOT tauShift.
  standard_axis needs no derived equivalence. Docs updated (README table, AXIOMS derived/spectral section, PROGRESS).
- NEXT: §6 (bounds) and Prop lorentz. Then axioms.
- DONE: Lorentz.lean (Prop lorentz, no axioms beyond Lean's). Committing.
- NEXT: §6 elementary lemmas: candidate (trace bound at seed orders), goods (pigeonhole mod ell), descentbound (counting),
  window (existence of m0 via Perron limits), sizes (a)-(d), Liouville. Explicit runtime theorem = out of scope (cost model).
- DONE: Bounds.lean: candidate, goods, card_wpos_le, descent_steps_le, DerivedModel.descentbound. Committing.
- NEXT: sizes (a)-(c) (U^{-1} entry bound, |c_ij| <= A^n, adjugate via det_le, candidate weights), Liouville (general monic g),
  lower (a) (eigenvalue bound via row sums), window (extract from certexists), heights (first part, sinh inequality).
- DONE §6 (elementary part): candidate, goods, descentbound, window (refactor of certexists), sizes (a), Liouville,
  lower (a), heights (first part), scale. Not formalized: gstar, sizes (b)-(d), lower (b)-(d), heights (second), caps,
  Algorithm 4 / explicit runtime; smallSeed stays as the claim axiom standing in for them.
- NEXT: axioms phase. Candidate: realRoot_nonneg_or_nonpos (Kac / Humphreys 5.4) via Coxeter-group length argument.
- AXIOMS PHASE START. Target: replace axiom realRoot_nonneg_or_nonpos by a theorem (Kac.lean, imported by Literature.lean).
  Plan (Humphreys 5.4 on the matrix group): S CartanLike with S_ij <= 0 off-diagonal; r_i = reflMat S e_i; words = lists;
  len w = sInf {k | exists word of length k}; parity via det r_i = -1 => len(w r_i) = len w +- 1. Main: strong induction
  on len w: len(w r_s) > len w => w e_s >= 0. Parabolic factorization w = v vI (vI an {s,t}-word, lengths add, len v
  minimal); IH on v for s,t; dihedral lemma: lenI(vI r_s) > lenI(vI) => vI e_s = a e_s + b e_t, a,b >= 0, via
  alternating words alt_t(K) and Chebyshev d_{k+1} = c d_k - d_{k-1} (c = -S_st); c=1 needs K<=2 (braid relation
  r_t r_s r_t = r_s r_t r_s), c=0 needs K<=1 (commutation). Then real root = w e_i is >=0 or <=0.
- DONE: Kac.lean proves Kac's theorem (real roots sign-coherent) — axiom realRoot_nonneg_or_nonpos is now a theorem.
  theoremA depends only on speyerThomas; check_complete and tits on no axioms. Docs updated.
- DONE: dyer_simple_system is a theorem (extra hypothesis: Γ a basis, supplied by DInv.unimod in descent_terminal).
  Remaining axioms: speyerThomas, igusaSchiffler, bdsw_generate, dyer_rank2, calderoKeller, derivedModel_nonempty,
  spectralData_nonempty (literature); spectral_dominant, tauShift, smallSeed (claims).
- NEXT: dyer_rank2 via rank-two descent with integer heights (w = 1 WLOG), using Kac machinery.
- PLAN dyer_rank2 removal: in nostuck (alpha >= 3), replace the Dyer argument by: beta_k = d_{2k+1} g - d_{2k} g'
  (d = Kac.cheb alpha) are positive roots (= (s_g s_g')^k g) with s_g' beta_k negative (stuck inequalities + alpha d_j <
  2 d_{j+1}), infinitely many, contradicting finiteness of inversion sets of W elements (new lemmas invW_finite,
  posSys_inv_finite). Then delete axiom dyer_rank2.
- DONE: dyer_rank2 removed (nostuck alpha>=3 via inversion-set finiteness). Dyer.lean has no axioms.
- USER (2026-11-11): approved order: (1) bdsw_generate for c-vectors (maybe with igusaSchiffler), (2) smallSeed, (3) tauShift/spectral_dominant.
- NOW (1): read igusaSchiffler / bdsw_generate statements and seedOrder usage; plan induction along mutations.
- ANALYSIS (1): bdsw_generate for c-vectors provable by induction on mutation (c'_j ∈ {c_j, s_{c_k} c_j}, c'_k = -c_k)
  using ST order (positives first, obtuse same-sign), NZ, and IS property. IS itself NOT provable this way: linear
  algebra handles nondegenerate S only (corank>=2 has antisymmetric counter-solutions); mutation-induction needs ST's
  reordering (stay-before-pass orthogonality). Plan: remove bdsw_generate, keep igusaSchiffler.
- DONE (1): bdsw_generate removed (cvec_generate, cvec_mutate_mem in SeedOrder.lean). igusaSchiffler kept (see PROGRESS).
- NEXT (2): smallSeed. Plan to scope: the derivation needs (i) finite type (FST) case, (ii) disconnected case,
  (iii) wild case explicit bound. Look for a cheaper route to SOME explicit computable bound.
- PLAN (2) smallSeed (multi-step):
  A. liouville_eigen: nonzero eigenvalue xi of integer matrix N => |xi| X^{n-1} >= 1, X >= max(1, row sums of |N|).
     (sep: rho^2 - lam lam-bar is an eigenvalue of c^2 (x) I (x) I - I (x) c (x) c, size n^3.)
  B. adjugate eigenvectors (columns of adj(M - rho I)) as algebraic-integer-valued polynomials in rho.
  C. effective bounds for Perron functionals on bounded integer vectors (Liouville via A).
  D. h* (simple-root heights) via heights (first part) + slice-quiver coordinates (weights bounded by trace bound,
     since slice quivers share the Coxeter polynomial) + C.
  E. descent output bound (card_wpos_le/descentbound) + walk crossings within one period (<= n, Cartan entries
     bounded) => R1.
  F. window via u-values in slice-quiver frame: row sign changes once (T) or never (regular); level bounded by
     log-ratios of u-values (normalization-free) => effective m* (no sep/Cauchy needed).
  G. assemble wild case -> certificate -> seed (Theorem A) with bounded entries.
  H. finite/affine type: new literature axiom FST (finite mutation class, |b| <= 2) + path-length bound.
  I. acyclic case (topological relabel). J. disconnected case (blocks). K. define certBound as derived bound.
- NOW: A (Liouville for eigenvalues) in Liouville.lean / Sizes.lean.
- DONE: LiouvilleEigen.lean (eigenvalue_norm_le, liouville_eigen, liouville_eigen_real). Committed.
- WILD-CASE CONSTANT CHAIN (existence proof in Q1-frame, B-frame normalization intrinsic):
  K1 |lambda±(e_a)| <= X1 (lambda± = adjugate rows of c_U - rho^{±1}); K2 |xi| >= xi* (xi = chi_U(z+,z-), Liouville);
  K3 nu(Q',v) >= nu* for slice quivers Q' (adjugate normalization; nu = |p q(e_v)|/|chi(y-,y+)| is invariant under
  slice transport P since y-1 = c_p P y-', y+1 = c_m P y+'); K4 delta >= delta* (lower(a)); K5 s delta-good (goods);
  => descent output coords R* = (s+1/s) X1 / (min(delta,2) sqrt(xi* nu*)) (|kappa| |pq| = |xi| nu, |eta| = sqrt(|kappa|/u)).
  K6 walk <= n steps to target chamber rep u1' in [u0, rho^2 u0): Cartan entries of slice quivers <= 2 w* (trace bound:
  slice quivers share Coxeter charpoly) => R1. K7 window via u-values in Q_{Gamma'} frame (T-class level a bounded by
  log-ratio of normalization-free u-values; regular: sign fixed by p<0<q). K8 r entries <= (rowsum c^{±1})^{|m|} n R1.
  K9 Gram entries <= w*. Reachability: DStep/WalkStep are moves. Certificate at m = -k (c-vectors of t) -> window.
- TOOLS NEXT: liouville_poly (spectral mapping: roots of charpoly(f(M)) = f(roots of charpoly M)), adjugate entry bounds.
- DONE: LiouvillePoly.lean (map_aeval_int, roots_aeval_subset, liouville_poly, norm_adjugate_le). Committed.
- KEY SIMPLIFICATION: adj(rho I - M) = (charpoly'(rho)/(l.y)) y l^T (derivative of (XI-M)adj = charpoly I, then
  sandwich with l, y). So nu(Q,v) = |(U^T adj(rho I - Phi))_{vv}| / |charpoly'(rho)| (normalization-free), u-ratios =
  ratios of (adj x)_r values, xi via divX trick (rho^{-1} = -a0 divX(rho)). Phi^{-1} ~ Phi^T so same charpoly.
- NOW: AdjEigen.lean: charmatrix adjugate eval identity; derivative identity; rank-one form at simple eigenvalue.
- DONE: AdjEigen.lean (matDeriv, adjugate_add_mul_eq, adjugate_simple_eig: adj(rho I - M) = (chi'(rho)/(l.y)) y l^T).
- NEXT: Coxeter applications (nu identity, u-ratio identities), then explicit Liouville lower bounds.
- DONE: SpectralAdj.lean (adj_coxeter, adj_coxInv, nu_eq, eval_derivative_ne_zero_of_simple). Committed.
- NEXT: AdjBounds.lean: adjVal M W z = sum W_ij adj(zI - M)_ij; integer polynomial; norm bound; Liouville lower bound.
  Note chi'(rho) = trace adj(rho I - Phi) = adjVal M 1 rho.
- DONE: AdjBounds.lean (adjPoly, adjVal, eval_adjPoly, adjVal_ofReal, norm_adjVal_le, adjVal_lower). Committed.
- NEXT: NuBound.lean: nu(Q,v) >= nu*(n, beta_Q) via nu_eq: numerator adjVal(Phi, W_v) (W_v = column v of U),
  denominator adjVal(Phi, 1) = chi'(rho) (trace of rank-one adjugate).
- DONE: NuBound.lean (ev_pF_ne_zero, nu_lower: nu(Q,v) >= nuLow n beta). Full build OK. Committed.
- REMAINING FOR smallSeed (wild case W), in order:
  W-A entry/eigenvalue bounds for c_U^{-1} (charpoly(c^{-1}) = charpoly(c^T) = charpoly(c) for any unitriangular U);
  W-B xi lower bound (product of two adjugate polynomials; liouville_poly with explicit f);
  W-C normalized lambda± (adjugate rows, sign rule) + transport kappas; W-D delta-good s via goods;
  W-E coordinate bound |k| <= |psi(e_a)|/min psi(Gamma0_i); W-F min psi(Gamma0_i) >= min(delta,2) sqrt(|xi| nu*)
  (needs nu transport invariance through slice P, as in standard_axis); W-G walk to target (<= n steps, weights <= T
  via trace bound with charpoly = charpoly(c_U)); W-H window via u-ratio Liouville bounds in slice frame;
  W-I assemble theoremA data -> valid Certificate with entries <= K. Then H (FST axiom), I (acyclic), J (disconnected).
- USER: "very nice" (no redirect) -> continue (2) per approved order.
- NOW W-A: charpoly(c^{-1}) = charpoly(c) for any unitriangular U (c^T = U c^{-1} U^{-1}); entry bound for
  coxPow(-1) = -U^{-T} U in terms of beta (mirror cox_abs_le using companionInv bounds).
- DONE W-A: CoxInv.lean (coxInv_eq_neg, charpoly_coxInv', coxInv_abs_le <= n(1+b)^n). Committed.
- SIMPLIFICATION (replaces W-B/xi): max-normalize l± in the B-frame (max_a |l±(e_a)| = 1), couple y+ by l- = y+^T U.
  K_ab := |l+(e_a) l-(e_b)|/|l+.y+| = |(U^T adj(rho I - c))_{ba}|/|chi'_c(rho)| (rank-one formula for c), so
  |l+.y+| >= 1/K_max, K_max <= adjVal upper / Liouville lower bound of chi'_c(rho) = adjVal(c, 1). Then
  psi_s(pi) >= min(delta,2) sqrt(|l+(pi) l-(pi)|) = min(delta,2) sqrt(N(pi) |l+.y+|), N(pi) = nu1(L pi) >= nu*.
  Coordinates of e_a in descent basis <= (s + 1/s) / (min(delta,2) sqrt(nu*/K_max)). No product Liouville needed.
- DONE W-B': KBound.lean (trace_adj_simple, weighted_adj_simple, Kc, K_le). Committed.
- NOW W-F2: nu transport through slice P: if P^T U1 P = G (companion of Q_Sigma), then
  ellP1∘P = c_p ellP_S, ellM1∘P = c_m ellM_S, yp1 = c_m P yp_S, so nu1(P e_v) = nu_S(e_v).

- W-F2 DONE: NuTransport.lean `nuF_transport` (nuF sd (P x) = nuF sd' x under P^T U P = G unitriangular, G_ab<=0 above diag). Next: W-F3 = nuF on simple roots of a slice-chamber frame bounded below by nuLow n T (need T bound on Q_Sigma entries via trace/companion size), then W-C (B-frame normalization).

- STOP POINT (2026-11-12, usage limit). Revised wild-case plan after rereading TheoremBp/Certexists/Walk:
  * Existence needs no descent: the chamber of psi_s exists (slicechamber, transported by L^-1); coords of e_a in it
    are <= |psi_s(e_a)| / min psi_s(gamma_i) (e_a real root => coords sign-coherent).
  * Normalize lp := ellP1∘L / Mp, lm := -ellM1∘L / Mm (Mp, Mm = max_a |.|(L e_a)), so kp > 0 > km, eta = s kp > 0.
    Then psi_s(gamma) >= min(delta,2) sqrt(|lp(gamma) lm(gamma)|) (heights, B'-frame form), and
    |lp(gamma) lm(gamma)| = nuF sd1 (L gamma) / K_ab >= nuLow n T / Kc n beta (nuF_transport + nu_lower + K_le).
  * Window WITHOUT sep/Cauchy (B'-frame): for an axis chamber Gamma containing psi_s, sign of Gamma-coords of c^m e_a
    = sign psi_s(c^m e_a) = sign(s rho^m lp(e_a) + s^-1 rho^-m lm(e_a)). Constant for |m| >= m* once
    min_a |lp(e_a)|, min_a |lm(e_a)| are bounded below: needs "K_ge" (Liouville lower bound via adjVal_lower, mirror of
    K_le) and a NONSTRICT variant of certifyAt_transfer (Nonneg/Nonpos + nonzero instead of strict signs).
  * Target chamber: Gamma = c^-k Gamma_std (Gamma_std = standard chamber of Q1, passes CertifyOK0 at m=0, so Gamma
    passes CertifyAt at m=-k); choose k so its s-interval meets [1, rho).
  * Walk from the delta-good chamber to Gamma: walk_inc_reaches/dec_reaches already use N = #T-objects with u in
    [u0,u1); make quantitative (<= n when u1/u0 < rho^2); coordinate growth per step via Cartan entries of slice
    quivers (trace bound, charpoly = charpoly c_U).
  NEXT: K_ge in KBound.lean; nonstrict certifyAt_transfer; quantitative walk count; then assemble.

- RESUME (user away until noon next day; keep going). NOW: K_ge in KBound.lean (Liouville lower bound mirror of K_le).
- DONE K_ge (KBound.lean: Kg, Kg_pos, K_ge). NOW: nonstrict certifyAt_transfer (Bounds.lean).
- DONE certifyAt_transfer' + sign_facts' (Bounds.lean). NOW: design the wild-case assembly; check CertifyOK -> Certificate conversion.
- PLAN SIMPLIFIED (2026-11-12): no goods/descent/walk. Q1-frame: standard chamber (a0,b0)=(max uT(0,i), min uT(1,i)); width log(b0/a0) >= Liouville via psiW (W1-W2)/psiW W2; u_mid = sqrt(a0 b0) is delta-good with delta = width/2; heights at u_mid for e_v; coords of Phi^-k x_a <= (1+rho) sqrt(Kc/nuLow)/min(delta,2) for k with rho^k sqrt(u_mid Mm/Mp) in [1,rho); window: sign of Phi^(m-k) x_a = sign(rho^(2m) ellP(x_a) - rho^(2k) u_mid ellM(x_a)), constant beyond m* (Bernoulli, Kc/Kg); cert at m=clamp(k) with basis L^-1 Phi^k; B0 = Q1. theoremA_cert variant with hroots hypothesis instead of Reachable. NOW: PsiBound.lean (psiW, psiW_le, psiW_ge, psiW_rank1).
- DONE PsiBound.lean. NOW: StdChamber.lean (a0,b0, width bound, sign at u_mid, heights at u_mid).
- DONE StdChamber.lean (std_width: Liouville width etaW; std_chamber: good u_mid with delta >= etaW/(2(1+etaW)); std_sign; std_height). NEXT: coxPow facts for ellP/ellM, coordinate bound, then the assembly SmallWild.lean.
- DONE theoremA_core (TheoremA.lean): explicit certificate given hroots (no Reachable). NOW: SmallWild.lean helpers (coxPow_conj, abs_coord_le, coxPow_mulVec_le, quiverOfGram_companion, weights_le, window_real, wild_coords).
- DONE helpers. NOW: wild_coords (Q-frame: shift k, coordinate bound, sign formula).
- DONE wild_coords. NOW: wild_small main theorem (setup copied from theoremBp; K bounds in B'-frame; window M via Bernoulli; theoremA_core).
- DONE wild_small (SmallWild.lean): wild case of small certificates, B0 entries <= wT n beta = n + n(1+beta)^n, rows <= wR n beta. Uses theoremBp setup (axioms: speyerThomas, igusaSchiffler, derivedModel_nonempty, spectralData_nonempty, spectral_dominant via standard_axis? check). NEXT: remaining cases for exists_small_certificate: n<=2/acyclic, finite type (FST axiom + path bound + c-vector growth), disconnected (certificate combination); then natural-number certBound.
- PLAN smallSeed remainder: (1) finite type: axiom finiteType_weights (FST/A'Campo) + short path (pigeonhole on matBox n 2) + C growth x3; (2) wild_small -> seed with C bound via speyerThomas.2; (3) disconnected: glue seeds (Fin (k+m), castAdd/natAdd), decomposition, strong induction on n; (4) computable certBound (ℕ formula dominating real bounds); (5) delete axiom smallSeed. NOW (1): Boxes.lean (intBox/matBox moved from Decide + card), SmallFinite.lean.
- DONE (1) SmallFinite.lean + Axioms/FiniteType.lean (finiteType_weights) + Boxes.lean. NOW (2): Certificate.Valid.exists_seed_C.
- DONE (2) smallSeed_connected (SmallSeed.lean) + exists_seed_C. NOW (3): Glue.lean (block gluing on Fin (k+m): glue, mutate_glue_left/right, seed gluing, relabel gluing, upper/skew), decomposition of disconnected quivers, restriction of mutation-acyclicity.
- DONE Glue.lean. NOW: disconnected_split (relabel to two blocks), eq_glue_of_split.
- smallSeed PROVED (SmallSeed.lean); Claims.lean deleted; Decide uses theorem. Running full build.
- DONE (2026-11-12): axiom smallSeed REMOVED. decideMA_iff axioms: derivedModel_nonempty, finiteType_weights (new, literature),
  igusaSchiffler, spectralData_nonempty, spectral_dominant (claim), speyerThomas. Docs updated (AXIOMS/PROGRESS/README/ROADMAP).
  Key new files: PsiBound, StdChamber, SmallWild (wild_coords, window_real, wild_small), SmallFinite, Glue, SmallSeed, Boxes,
  Axioms/FiniteType. Route differs from writeup: no descent/walk/sep/Cauchy; standard chamber width by Liouville.
  NEXT (3): tauShift / spectral_dominant.
- (3a) spectral_dominant: Lenzing-de la Peña survey (arXiv:0805.1018 §1(ii)(d),(e), citing Dlab-Ringel 1981 PAMS, de la Peña-Takane 1990) states lim rho^-n [tau^n X] = lambda y+ for preinjective X. NOW: Dominance.lean: literature axiom preinj_limit (injective classes U^-1 e_i), prove spectral_dominant (no other eigenvalue on |z|=rho).
- DONE (3a): spectral_dominant is a theorem (Dominance.lean) from literature axiom preinj_limit. decideMA_iff, theoremBp, theoremM: literature only. Remaining claim: tauShift (Theorem B only). Docs updated.
- (extra) NOW: Gstar.lean (lem:gstar with explicit bound: heights of simple roots of every delta-good axis chamber >= sqrt u min(delta,2) sqrt(nuLow n (wT n beta) |ellP.yp|)).
- DONE Gstar.lean (lem:gstar explicit). Full build OK.
- (extra) NOW: Gset.lean: lem:gset (which exponents certify) + reachable_isRealRoot (extracted from theoremA).
- DONE Gset.lean (lem:gset, no axioms). PROGRESS lists later writeup additions (depth, Theorem P, reject/anyclass) as not formalized. NOW: lem:swap.
- DONE Swap.lean (lem:swap).
- (extra, 03:30) NOW: depth bound (lem:fold, lem:rays, thm:depth). Stage 1: Depth.lean standard frame: dp via Nat.find, r_i permutes Delta+ minus e_i, lem:fold.
- DONE stage 1 (Depth.lean: dp, r_nonneg_of_ne, fold). Stage 2 plan (rays without Dyer): sequence e0=x', e1=y, e_{k+2}=alpha e_{k+1}-e_k (real roots, e2=x); recurrence sign lemmas A (phi increasing from k>=1) and B (+ at 0, - at 2 => - for all k>=2); finiteness of inversion sets => contradiction; last-letter argument.
- DONE stage 2 (Rays.lean: lem:rays). Stage 3: DepthDescent.lean: GStep (greedy), dpP via w0^-1, depth_step (D drops), chain bound.
- DONE stage 3 (DepthDescent.lean: GStep, depth_step, depth_bound, dp_le_ht). All axiom-free.
- DONE lem:reject (theoremBp_reject, card_nongeneric_le).
- STATUS CHECKPOINT (2026-11-12 ~03:40): axioms: speyerThomas, igusaSchiffler, calderoKeller, derivedModel_nonempty,
  spectralData_nonempty, preinj_limit (new, survey-cited), finiteType_weights (new, literature); claim: tauShift only.
  New Lean today: NuTransport, KBound(K_ge), PsiBound, StdChamber, SmallWild, SmallFinite, Glue, SmallSeed, Boxes,
  Dominance, Gstar, Gset, Swap, Depth, Rays, DepthDescent, theoremA_core, theoremBp_reject.
  Later writeup additions done: gset, swap, fold, rays, depth, reject. Not done: thm:P, cor:Lambda (Neville/FN framework),
  prop:anyclass, cor:R2, cor:6n4 (runtime), prop:lowerbound (symbolic sketch).
  NEXT (optional): prop:anyclass relative to a seed order (rotation identity T_x^T X T_x [FN Prop 4.4] + swaps).
- NOW: AnyClass.lean: IsTransport, rot_gram (FN Prop 4.4 identity), transport under rotation and unjoined swap, ReflTransGen of order moves => transport data => prop_descent applies (prop:anyclass relative to a seed order).
- DONE AnyClass.lean (prop:anyclass relative to a seed order; rot_gram = FN Prop 4.4).
- FIX: AnyClass built only under lake env lean (autoImplicit differs); fixed, full lake build green. Lesson: always check with lake build before committing.
- DONE DepthOrder.lean (depth_order, gstep_transport).
- CAVEAT (03:55): zbMATH review of dlPT90 (MaRDI Q1262929): theorem for BIPARTITE Delta. General k[Delta] statement only in LdlP survey (citing DR81 unchecked + dlPT90). Docs/writeup updated accordingly.
- STOP POINT (2026-11-12 ~04:00). Full lake build green, no sorry. Axioms by theorem:
  decideMA_iff: derivedModel_nonempty, finiteType_weights, igusaSchiffler, preinj_limit, spectralData_nonempty, speyerThomas.
  theoremBp/wild_small/reject: same minus finiteType_weights. theoremM: preinj_limit. theoremB: + tauShift (only claim left).
  gset, depth_bound: no axioms. Remaining gaps: alg:walk stopping rule, op counts (alg:bounded, thm:explicit, cor:6n4),
  later additions thm:P, cor:Lambda, cor:R2, prop:lowerbound. Caveat: preinj_limit general form only in LdlP survey
  (dlPT90 review: bipartite Delta).

- USER (2026-11-12): "Nice ty!! Let's continue formalizing things". NOW: check writeup for new results not in PROGRESS; pick next targets.
- NOW (a) document dlPT_plus/minus caveat (same source issue as preinj_limit); (b) replace axiom finiteType_weights by
  smaller literature axiom isWild_of_not_psd (Ringel 1994 / Howlett 1982 + Kac trichotomy) and PROVE weights <= 2 for PSD
  Cartan forms: at a seed order |b^t_xy| = |<c_x,c_y>|, c real roots, <c_x +- c_y, same> = 4 +- 2<c_x,c_y> >= 0.
- DONE: finiteType_weights -> theorem weights_le_two_of_psd; new smaller axiom isWild_of_not_psd. dlPT caveat documented.
- NOW: DecideEquiv.lean — Theorem D's last claim: mutation equivalence decidable when one quiver is mutation-acyclic (bounded certificate search + bounded reflection-path search; CK axiom).
- DONE DecideEquiv.lean (decideME_iff: Theorem D equivalence part). Lesson: Finset.range binder in decide gave metavariable instance answer; use Fin (N+1).
- NOW: certify_stable (Gset.lean): beyond all thresholds the C_m sign pattern and the Certify verdict are constant (justifies the walk's stopping rule).
- DONE certify_stable_big/small (Gset.lean).
- NOW: ProperOrders.lean. Defs: IsChordlessCycle (Fin l -> Fin n, finRotate successor), wind, InLambda.
  Axioms: neville_fn (Ne Lemma 5.8 + proof of Thm 1.1 + FN Cor 14.10: some order making U_t unitriangular is in Lambda(B^t));
  fn_wiggle (FN Thm 2.14 + H1 spanned by chordless cycles: equal chordless winding numbers => OrderMove-connected).
  Proofs: wind depends only on comparisons of joined pairs; same vertex-indexed companion => same winding numbers;
  thmP (seed orders in Lambda); corLambda1 (MA => Lambda nonempty), corLambda2 (unjoined swap); anyclass_full.
- ProperOrders: full draft written (wind_congr, opos_lt_iff_companion, thmP, relabel, lambda_nonempty, InLambda.swap, anyclass_lambda); fixing build errors (wind_congr pos case: simp rewrote finRotate to i+1).
- ProperOrders BUILT (no sorry): thmP [neville_fn], lambda_nonempty, InLambda.swap [no axioms], anyclass_lambda [+fn_wiggle, preinj_limit]. NEXT: cor:R2 (one-class NO rule) mimicking theoremBp_reject.
- cor:R2 plan: DescOK U psi (no infinite chain + terminal obtuse); isTransport_of_inLambda (D-free, refactor of anyclass_lambda); corR2: charpoly eq + card{s | not DescOK} <= m+1, proof like theoremBp_reject without the walk. In ProperOrders.lean.
- corR2 + isTransport_of_inLambda' BUILT (full lake build OK). Axioms corR2: derivedModel_nonempty, fn_wiggle, igusaSchiffler, neville_fn, preinj_limit, speyerThomas. NEXT: docs (PROGRESS/AXIOMS/README), commit.
- Docs updated (PROGRESS rows thm:P, cor:Lambda (1)(2)(3), prop:anyclass, cor:R2; AXIOMS section 'Proper cyclic orders'; README). Committing.
- Committed 686e653. Root import already committed by another session (613f9c2). NEXT: diff writeup labels vs PROGRESS; check tau-shift status in writeup (Lemma D / Conj U).
- NEXT: prop:lowerbound in new LowerBound.lean. Plan: Bk k = triangle (k+2,2,k); comb core: invariant J(t): Γ0=e0, {Γ1,Γ2}={x_t,x_{t+1}}, x_j=e1-jδ, only admissible move x_t->x_{t+2} while 2(t+1)<=k; needs ψ(e0)>0, ψ(δ)>0, kψ(δ)<2ψ(e1). Algebra: lp=a p0, lm=b m0, p0=(2(1+√2)k-4, k²+6k-4√2, -k²-4k+4), m0 = conjugate; ab>0 from x0-normalization; condition s²|lp0|>|lm0| replaces 's>1' (normalization-dependent). cor:6n4 -> out of scope (op count).
- LowerBound.lean comb core BUILT (triK, mutate_triK, triK_mutationAcyclic, JInv, start_J, step_J, nonterminal_J, triK_descent_long). NEXT: algebra (cmat, eigen -> lp = a p0, normalization ab>0) via sympy linear_combination certificates.
- lowerbound algebra works in scratch but one declaration exceeds heartbeats; splitting into triK_eigen_form / psiOK_of_pos / lowerbound in LowerBound.lean.
- lowerbound BUILT, axiom-free (triK_mutationAcyclic, triK_descent_long, lowerbound). Hypothesis s^2|lp0|>|lm0| instead of 's>1'; checking which normalization the writeup/solver use.
- Solver normalization (row 0 of adj(rho I-c), rho^2 row 0 of adj(rho^-1 I - c)) gives |lm0|=|lp0|=(rho-1)^2 for all k, so condition == s>1 as in writeup. Adding corollary lowerbound_solver.
- lowerbound_solver BUILT (axiom-free). Docs updated (PROGRESS cor:6n4 out of scope, prop:lowerbound P/partial; README). Committing.
- Committed 112543e (lowerbound). NEXT: assess tauShift (last claim axiom): how Theorem B uses it; can a weaker form suffice or be proved (re-rooting / ST iff)?
- tauShift assessment: needs cluster category (CT objects <-> seeds, Lemma D, tau action); only route = new literature axioms package. Deferred.
- NEXT TARGET: prove fn_wiggle (FN Thm 2.14) combinatorially, new file Wiggle.lean. Plan:
  eta_o(v,w) cochain (wrap indicators); wind = sum eta. Step 1 (cohomology): equal winds on chordless cycles => eta_o' - eta_o = d g (g(v)-g(w)) via cycle-splitting induction + path integration. Step 2: rotation of first vertex x adds d(1_x); choose x = o-first element of argmax g (all nbrs after it) -> move to front by swaps (same orientation), rotate, sum g decreases. Lemma A: same orientation on joined pairs => swaps (inversion count induction).
- Wiggle step 2 basics compile (eta, eta_anti, SameOr, rotO/eta_rotO, swapO, invCount, eq_of_invCount_zero) in scratch w/W1.lean. Next: adjacent inversion + Lemma A, exists_front (cycleRange), moves_of_pot.
- Wiggle step 2 COMPLETE in scratch (swaps_of_sameOr, exists_front, moves_of_pot). Next: step 1 (closed walks via lists: wsum, splitting at repeats/chords, list->Fin cycle conversion) then g via component roots + paths.
- Wiggle step 1a COMPLETE in scratch w/W2.lean (wsum, cyc_sum, chord_decomp, chordless_of_list, dup_decomp, closed_walk_zero). Next: exists_potential (roots via min', paths via exists_isChain_cons_of_relationReflTransGen), then assemble Wiggle.lean (move defs from ProperOrders), replace axiom fn_wiggle by theorem.
- fn_wiggle PROVED (Wiggle.lean, axiom-free; ~700 lines): defs moved from ProperOrders; ProperOrders now only axiom neville_fn. Full build OK, no warnings in new files. Docs updated. Committing.
- Committed b7238a6. Looking at SignStable.lean use of tauShift: idea = ST iff gives seeds for Phi^{-k}C when signs of Phi^{-j}c are stable (j>=0); existence of a sign-stable seed t' is the hard part.
- Found writeup Section 8 (SELECT; Lemma D lem:dual; tau-shift proof sec:tauproof) added by another session (dc6a079, ab781cf). Checking new labels vs PROGRESS.
- §8 analysis: elementary = lem:zflip (entrywise: rotating source x maps kernel vector z of X+muX^T to update z x (-mu z_x)), lem:perronrule (via Wiggle potentials: z^{o'} = (-mu)^g z^o; one-signed both => g even diffs => same orientation), prop:windingorder core, lem:R1 (Kac+Dyer). Lemma-D-dependent: thm:select, cor:perronNO, thm:chain, thm:selectdecide, tau-shift proof (sec:tauproof). Out of scope: prop:selectpoly, alg:select, remarks.
- tau-shift note: t*_m = seedOf B0 (rev(src^m) ++ ks) is a seed of the Q0 pattern with B = B^t; claim reduces to Phi^m C_{t*_m} eventually constant (combinatorial, but proof needs change-of-root formula or Lemma D).
- NOW: add §8 rows to PROGRESS; then PerronFlip.lean (lem:zflip, lem:perronrule).
- Wiggle refactor: pot_step + sum_pot_step extracted (builds). Writing PerronFlip.lean (compV, IsPerronVec, zflip, perronVec_of_pot, perron_rule).
- PerronFlip: zflip (IsPerronVec.rotO) BUILT. Next perronVec_of_pot, eta_diff_le, eta_eq_iff, exists_nat_potential, perron_rule, perron_unique.
- PerronFlip.lean BUILT, axiom-free: zflip, perronVec_of_pot, perron_rule, perron_unique. Committed. STOP POINT (usage limit). Next: lem:R1, prop:windingorder core; Lemma-D items not formalized; tauShift remains.
- RESUMED after usage reset. NEXT: lem:R1 (obtuse end => generic u => slice chamber) — look for existing coordinate/Kac lemmas; then prop:windingorder core.
- lem:R1 assessment: needs invariant "every e_j in ±W'(Γ)·Γ" through seeds (cvec_generate), transport moves, descent steps; then Kac for Gram(Γ') gives genericity. ~300 lines; deferred.
- NOW: WindingOrder.lean = prop:windingorder core: (sound) Y with 1<=Y_v-Y_u+N k_uv<=N-1 on arrows + k-periods = targets => Tuple.sort by (Y mod N, v) in Lambda; (complete) lambda in Lambda + k periods = targets => Y exists (N=n+1) via exists_potential. Step (2) (k from GF(2) basis) not formalized.
- WindingOrder.lean BUILT, axiom-free (windingorder_sound/complete). Committing.
- lem:R1 new plan: perturb u to generic u' (φ_{u'}>0 on obtuse Γ'), tits+dyer_simple_system at u' => real roots = ±ℕΓ' => φ_u ≠ 0 on real roots => u generic. Need: step invariants w/o genericity, generic u' near u.
- User: new efficiency progress in writeup; reading it before continuing (R1 design paused, nothing written).
- R1.lean BUILT (generic_of_obtuse, lemR1; axioms: preinj_limit only + std). Docs updated. Committing.
- Committed bd25ca9 (R1). NEXT: lowerbound order (0,1,2) in Lambda(triK k) (3-vertex chordless cycles) + transport data via isTransport_of_inLambda' (frame triK 0). Remaining §8 core (thm:select etc.) needs Lemma D -> ask user about modelling.
- triK_inLambda (axiom-free), triK_mutation, triK_transport BUILT. Committing.
- Memory updated. STOP POINT: report to user; open question = Lemma D modelling.
- USER CHOSE OPTION 2: axiomatize at literature level (Fu–Keller g-vector = index; NZ C = G^{-T}) and formalize the convention translation to Lemma D, then thm:select / perronNO / tau-shift.
- Step 0: gather exact FK §6 (Prop 6.2, Thm 6.3, §6.6) and NZ Thm 1.2 statements + conventions (audit2 fetched FK).
- Sources read (scratchpad/papers/{fk,nz}). NZ Prop 1.3: C' = C(J_l + [eps_l(C) B_t]_+^{l•}), G' = G(J_l + [-eps_l(C) B_t]_+^{•l}); Thm 1.2 (skew): G_t^T = C_t^{-1}. FK Thm 6.3(b)+Prop 6.2 (§6.6 acyclic, C_Q, T = kQ RIGHT modules): g-vector of X'_M = [ind_T M : T_i]; bijection reachable CT objects <-> clusters, mutation compatible.
- PLAN option 2: Stage A (no axioms): define G by NZ recursion (= FZ g-vectors by NZ Prop 1.3), prove G^T C = I (induction: (J+X)^2 = I for X = [eps B]_+^{l•}), dual basis D = U^{-T} G with D^T U C = I. Stage B: FK axiom (model C_{H'} via DerivedModel of opposite quiver + k-duality), derive Lemma D. Stage C: thm:select, tau-shift.
- Stage A DONE: GMat.lean (seedGOf, gmat, NZ Thm 1.2 proved, dualBasis_spec). Committing. Next: Stage B design (FK axiom).
- Stage B design: weak Lemma D for the Q0-pattern. Axiom fuKeller (FK Thm 6.3(b)+Prop 6.2 §6.6, NZ Prop 1.3, index on fundamental domain = U·[M], k-duality D: mod kQ^op ≅ (mod kQ)^op preserving dims/rigidity): g^t_k = -e_i or U·cls N (N rigid indecomposable kQ-module). Derived (Lean): d^t_k = -cls(P_i) or -cls(τ^{-1}N) via UΦ = -U^T. Strong form (CT objects, rerooting) = later stage, needs discussion.
- Numerical check of axiom form (scratchpad/fkcheck): 9546 g-columns all -e_i or U·(positive real root); NZ G^T C = I holds; transposed convention fails 3796/9546 (test discriminates). Writing FuKeller.lean.
- FuKeller.lean BUILT: axiom fuKeller + lemmaD_weak (axioms: fuKeller only). Docs updated. Committing. Next: thm:select (=>) via tau-power trick (Sigma_m = tau^{-m}Sigma_0, Q_{Sigma_m} = Q0, coordinates via Phi^m), no new axioms.
- NEXT: SelectPass.lean = thm:select (=>): pass => z one-signed. Steps: deep m (Perron limit for signs of Φ^m w; depth vs tobj classes via T_cls_inj), seedframe via speyerThomas (<=) for v = g'Φ^m w, weak Lemma D for that seed, dual basis uniqueness, p-signs (tobj p>0, regular p<0), z_a = -κρ ellP(d_a).
- Writing SelectPass.lean part 1: seed_of_frame (seedframe <=, via speyerThomas + positives-first reordering), frame_pow (g Φ^m L e_a: roots, Gram, reflection product Φ).
- SelectPass helpers compile (coxPow_natCast_eq, ellP_coxPow_neg, tobj_mod_le, pF_cls_neg, cls_tau_symm). Writing select_pass skeleton (conclusion: ∀ a, 0 < g * z a).
- select_pass: hdual/hduniq/hVsign filled. Filling deep m, hdseed, hpd, hzd.
- select_pass PROVED (SelectPass.lean; axioms fuKeller, preinj_limit, speyerThomas). Committing. Next: bridge position-indexed z to vertex-indexed IsPerronVec; corollary: at most one class passes.
- isPerronVec_of_chi (bridge) + select_unique (at most one class passes λ+; axioms fuKeller, preinj_limit, speyerThomas) BUILT. Committing.
- STOP POINT: report to user. Open design question: strong Lemma D axiom package (CT objects T_ks with d = -[T], mutation compatibility, re-rooting by sink/source rounds = tau-shift of CT objects with lifts to the fundamental domain) for existence half of thm:select, perronNO, tau-shift. Alternative: NZ Prop 1.4 (left-end/change-of-root formula) is provable combinatorially but stabilization still needs categorical input.
- USER: do the full cluster-tilting layer. DESIGN:
  ClusterCat.lean: IsFD X := IsMod X ∨ X = P_i[1]; extC X Y := hom X (sh Y) + hom Y (sh X) [BMRRT 1.7]; IsCT T (fd, inj, rigid); initCT = H[1]; tauC X := if X = P_i then sh X else tau X.
  structure ClusterModel D: complement (BMRRT 5.1, ∃! other complement), tauC_fd, tauC_surj, tauC_ext (BMRRT 1.3), cls_inj (rigid FD objects determined by class), lemmaD (dvec ks k = -cls (ctOf ks k), FK+Ψ+NZ). axiom clusterModel_exists : ∃ D, Nonempty (ClusterModel D) (bundled, avoids weird models). fuKeller REMOVED (weak form derived).
  Theorems: mutation involutive; commutes with tauC; source round ctOf (finRange) = tauC ∘ H[1] (via lemmaD + cls_inj + [I_k] - Σ b_mk [I_m] = [S_k] = [P_k] - Σ b_km [P_m]); ctOf (src^m ++ p) = tauC^m ∘ ctOf p; transjective index c(x); stabilization of Φ^m C(seedOf (rev src^m ++ ks)) => tauShift theorem; Φ^{-m}C(seedOf (src^m ++ ks)) => thm:select existence.
- Step 0: numerical check (a) d(srcRound) = -U^{-1} e_i, (b) Φ^m C(rev(src^m)++ks) stabilizes, (c) Φ^{-m} C(src^m ++ ks) stabilizes.
- Numerical check (scratchpad/fkcheck/stab.py): 59 wild cases: (a) d(srcRound) = -U^{-1}, (b),(c) stabilization by m=5. All OK. Phase 1: ClusterCat.lean (defs, ClusterModel, clusterModel_exists), remove fuKeller, adapt SelectPass.
- Phase 1 DONE: ClusterCat.lean (IsFD, extC, IsCT, initCT_isCT proved, tauC, mutCT, ctOf, ClusterModel, clusterModel_exists); fuKeller removed; select_pass/select_unique take C. Committing. Next Phase 2: mutCT involutive, mutation commutes with tauC (tauC injective on FD).
- Phase 2 DONE (ClusterMut.lean: mutCT_eq, mutCT_mutCT, foldl_append_reverse, ctOf_append, tauC_injOn, isCT_tauC, tauCT, mutCT_tauC, foldl_tauC). Committing. Phase 3: ClusterRound.lean: srcPrefix induction (B flips, C cols >= k nonneg, d-vectors: j<k -> -U^{-1}e_j, j>=k -> projClass j); srcRound returns B0; ctOf srcRound = tauCT init via cls_inj.
- srcPrefix_inv BUILT. Adding mutateSeq_srcRound, ctOf_srcRound (cls_inj), srcRep m, ctOf_srcRep_append (tauCT^m).
- Phase 3+4 DONE: ClusterRound.lean (flip_B_succ, srcPrefix_inv, mutateSeq_srcRound, dvec_srcRound, ctOf_srcRound [APR], srcRep, mutateSeq_srcRep, ctOf_srcRep_append [tau_C^m]). Committing. Next Phase 5: transjective index c x, FD classification, stabilization, tauShift theorem.
- ClusterStab part 1 BUILT (cT, tauC_cT, cT_injective, fd_cases). Adding tauC_regular, iterates, cls_of_iter, stable_dvec, stable_C, tauShift_of_cluster.
- Phase 5+6 DONE: ClusterStab.lean (cT, fd_cases, tauC_regular, stable_dvec, stable_C, tauShift_of_cluster); TauShift.lean: tauShift is a THEOREM (axioms clusterModel_exists, speyerThomas); Axioms/TauShift.lean deleted. No claim axioms remain. Committing.
- NEXT Phase 7: thm:select existence: stable_C_plus (Φ^{-m} C(srcRep m ++ ks) const), signstable_plus (sign c = sign ℓ⁺(c) for deep seed), select_exists (seed order of that seed passes λ+ test), then perronNO.
- select_exists BUILT (axioms igusaSchiffler, preinj_limit, speyerThomas + ClusterModel hyp). Next: select_exists_lambda (+ InLambda via thmP), perronNO (soundness of Perron-rule NO rules; kernel-line hypothesis).
- Phase 7 DONE: SelectExists.lean (stable_C_of_dvec, stable_C_plus, ellP_ne_zero_of_realRoot, eventual_sign, signstable_plus, select_exists(_lambda), perronNO, unconditional select_exists', perronNO'). Committing.
- STOP POINT: report to user. Open: thm:chain (sketch, Thm M), λ- side of select not separately formalized, kernel-line hypothesis (ρ simple ⇒ 1-dim eigenspace) not discharged.
- USER: go on kernel-line hypothesis. PLAN: perron_line: IsTransport B0 U L => Perron vecs at o form a line. (U+ρUᵀ)z=0 ⇒ Φ_Uᵀ(Uᵀz)=ρ Uᵀz; charpoly Φ_U = charpoly cox B0 (conj by L); sd.simple ⇒ eigenspace 1-dim (DominantLimit.eq_smul_of_eigvec). Then drop hline from perronNO/select_unique.
- perron_line BUILT (SelectPass); hline removed from select_unique, perronNO, perronNO'. Full build + axioms check.
- Docs+memory updated. Committing perron_line.
- USER: do 1 (λ- side of select), 2 (literature axioms, e.g. neville_fn), 3 (thm:chain). Step 1 first: reread writeup thm:select λ- statement.
- λ- design: pass_minus = select_pass with Φ^{-m} frame, bad objects sh(tobj x) x.1>=0 (q<0) excluded by depth (d = ±cls tobj y, y.1>=m), z_a = κρ⁻¹q(d_a); g' = -g·sκ; conclusion 0<g z_a. perron_line_minus: (U+ρ⁻¹Uᵀ)z=0 ⇔ c_U z = ρ z (right eigvec), no ρ⁻¹-simplicity needed. exists_minus via stable_C (τ-shift side) + signstable_minus.
- SignStable refactor: signstable_of_cluster (C) + wrapper signstable. Writing SelectMinus.lean.
- SelectMinus.lean part 1 written (frame_zpow, perron_line_minus, sh_tobj_mod_pos, eventual_sign_minus, select_pass_minus). Building.
- SelectMinus part 1 BUILT. Appending part 2 (select_exists_minus, select_unique_minus, perronNO_minus, unconditional).
- λ- side DONE (SelectMinus.lean, same axioms as λ+). Docs updated. Committing. Next: item 2 (literature axioms): survey which are feasible (neville_fn first).
- STOP (usage limit). Item 2 assessment: only neville_fn (Neville ATP §5: Lemmas 5.x U unipotent / U gives proper, uses Seven A-matrices = sym Gram of c-vectors) and isWild_of_not_psd (Howlett/Perron argument: r(λ)=ρ(λP+Pᵀ) vs λ+1, needs Perron–Frobenius + continuity) look feasible; others need cat. infrastructure. Key reduction for neville_fn: seed order σ is fixed on joined pairs by c-vectors; arrow x→y is backward in σ iff (c_x,c_y)>0, so need: oriented chordless cycles have exactly one positive edge, non-oriented have winding 0. Item 3 (thm:chain) not started.
- RESUMED: item 2, isWild_of_not_psd. Checking existing IsWild criteria.
- PLAN isWild_of_not_psd: A(λ)=λU+Uᵀ Z-matrix; S(λ):=∃u>0,A(λ)u>0. (b) min q on stdSimplex -> y≥0, Cy≤0 on supp<m<0 -> ¬S(1+δ). (a) u with Uu>0 + continuity in ε=1/λ -> S(Λ). (c) S open. (d) Z-matrix monotone: S(λ), A x≥0 ⇒ x≥0. λ*=sSup{λ∈[λ0,Λ]:¬S}: ¬S(λ*), det A(λ*)=0 (else x*=A⁻¹1 > 0). det A(λ)=charpoly Φ at λ.
- WildPSD.lean part 1 (Amat, IsZ, Pos, monotone, pos_open, pos_large, not_pos_of_cert). Building.
- WildPSD part 2 written (exists_not_pos, exists_singular, exists_root_gt_one). Building.
- WildPSD core BUILT; adding eval_coxPoly_eq_det + isWild_of_bil_neg wrapper.
- isWild_of_not_psd now a THEOREM (FiniteType.lean imports WildPSD). Full build.
- Docs updated for isWild theorem; committing. Remaining literature axioms: 8.
- isWild DONE (94ba681). spectralData_nonempty: maximality |μ|≤ρ not reachable by M-matrix comparison (|μ+1| ≤ |μ|+1 wrong way) -> skip. Checking thm:chain prerequisites (Theorem M status).
- thm:chain needs Lemma D rooted at arbitrary slices Σ_u (beyond τ-shift re-rooting) -> large. Reading Neville §4-5 to size neville_fn.
- ASSESSMENT: neville_fn = Neville Thm 1.1 (totally proper; uses Seven's A-matrix theorems: red/green arrow rule, no-vortex acyclicity) + FN Cor 14.10 (totally proper => chordless winding) -> formalizing swaps 1 axiom for Seven's unless those are proved too; very large. thm:chain needs Lemma D rooted at arbitrary slices Σ_u (Q_Σu ≠ Q0, needs APR/derived equivalence layer) -> large. STOP POINT: ask user which to pursue.
- USER: do thm:chain then neville_fn. FINDING: thm:chain needs Lemma D at slope-slice roots Σ_u; NOT derivable from ClusterModel (re-rooting changes which exchange relation holds in K0(D) for moved summands; only equal mod (Φ+1)). Options: extend ClusterModel (lemmaD at slice roots + reachability of slice CT objects, literature FK+Prop slice/BMRRT) or skip. neville_fn needs Seven's A-matrix theorems (red/green rule, no vortex) + FN 14.10. Asking user.
- USER: prove thm:chain FULLY (no stronger axioms); neville_fn: check Seven first. Route for slice re-rooting: NZ change-of-initial-seed (tropical dualities, from sign-coherence = speyerThomas). Reading NZ.
- PLAN thm:chain (full): (1) NZ left-end formula for SOURCE root changes (sign-coherence at both acyclic roots + G-row sign at source = k-th coords of CT classes, from rigidity); (2) Lemma D at section roots by induction along source paths (lift change only on P_k[1] -> τP_k); (3) slope slice Σ_u reachable by source path from τ^a Σ_0; (4) thm:chain in Q0-world following writeup. Surveying NZ.lean, Slices.lean, Derived fields.
- Part1 design: left-end at source k by induction on ks with G:=C^{-T}; cases c_ℓ=±e_k (sign flips, ε switches to -s) vs not (s'=s via sign-coherence at B1). Needs row-k sign-coherence of G (from cluster model of the root quiver via rigidity). Plan: only partial-round roots srcPrefix j (j≤n) in a reference world whose projectives form a slope section labelled by increasing u(P_i); Φ-translation covers all u.
- Numerical check (scratchpad/leftend/le.py): 3000 random cases, source left-end C^{μ_k B}_t = (J_k + [−εB]_+^{k•}) C^B_{k::ks} with ε = sign of row k of G = C^{-T}: 0 failures; row never zero (G invertible). Writing LeftEnd.lean: abstract lemma (hyps: sign-coherence at both roots, Gᵀ C = 1, row-k sign-coherence, exchange formula).
- LeftEnd helpers BUILT; writing main leftEnd induction.
- LeftEnd.lean BUILT: abstract leftEnd (source root change) proven. Next: discharge hyps at acyclic roots (relabel transport; row sign-coherence from root's own cluster model).
- KEY: LD at prefix roots j→j+1 via leftEnd with G := Γ_jᵀU0ᵀD (from LD(j)); hrow: row j entries = -(cls ℓ_a)_j (γ_j = U0⁻¹e_j), coherent by rigidity (P_j[1] vs module M_j>0); ε=+1 ⇔ P_j[1]∈T; identity row j of R_j = e_jᵀ(I+Φ⁻¹)Γ_j from exchange + B=Uᵀ-U. hsc/hexch via relabel to rotated upper labelling.
- PrefixRoot.lean part 1 written (seedOf_relabel, sign-coherence/exchange via relabel, rotKey upper labelling, source_rot, hom_P_mod). Building.
- PrefixRoot part1 BUILT. Writing part2: ctOf_srcPrefix, liftP, Dmat, lemmaD_prefix induction.
- PrefixRoot helpers BUILT (prefix_UΓ_col, prefix_Γ_col, prefix_R_row, liftP lemmas, negcls). Writing lemmaD_prefix induction.
- STOP (usage limit). PrefixRoot.lean: part1 + ctOf_srcPrefix/liftP/Dmat/helpers BUILD; lemmaD_prefix has 2-3 small remaining errors: hE case c=k (line ~505 'rw [hc]; simp [hRkk]' unsolved), hsplit simp no progress (~542), a=a0 final rw (just patched, unverified). PrefixRoot NOT imported in root; full build unaffected. Next after lemmaD_prefix: chamber identification (Γ_j-coords = χ0(cls Σ_b,·)), reference world (slicechamber + transfer, window), thm:chain (⊆ via slice world, ⊇ via prefix roots). Then neville_fn: check Seven first.
- RESUMED 2026-11-13: fixing lemmaD_prefix errors.
- lemmaD_prefix BUILT (axioms: speyerThomas + ClusterModel hyp); leftEnd axiom-free. Committing. Next: chamber identification for prefix slices, reference world, thm:chain.
- PLAN rest of thm:chain (single slope-reference world): S1 Gram(Γ_j)=Y_j (euP R_j rotKey; step FᵀY_jF=Y_{j+1} checked by hand); S2 chamber id for prefix slices; S3 real-root transfer; S4 seedframe/frame-from-seed at r_j; S5 z-signs via lemmaD_prefix; S6 deep τ-shift for O⁺,r; S7 ⊆,⊇; S8 intrinsic invariance + slope reference construction.
- PrefixFrame part1 BUILT (MoveInv.isWgen_iff, reflectAll, moveInv_isRealRoot). Adding euP, prefix_gram, moveInv_prefix, forward transfer.
- prefix_gram BUILT. Adding moveInv_prefix + frame facts F1-F5 (P = colMat(Γ_j∘sort rotKey)).
- PrefixFrame BUILT: MoveInv tools, isRealRoot_of_iso, euP, prefix_gram, moveInv_prefix, frameP_gram, prefix_coord, prefix_coord_nonneg (chamber). Committing. Next S4: frameP facts (cartan iso, coxeter conj, root transfers) + seedframe at r_j.
- NEXT ChainCore.lean: A1 z-formulas (z_a = κρ p(d_a), κρ⁻¹ q(d_a)) for any frame with dual Dm; A2 normalization: N(z⁺,z⁻)>0 ⇔ κ₊κ₋<0. Then seedframe at r_j, deep frame for O⁺, theorems. Statement plan: V_tr,r from ANY normalized Perron pair at o⁺ (N>0).
- ChainCore part A written (zFormula_plus/minus, norm_pair). Building.
- ChainCore part A BUILT. Writing part B (rootQ facts, seedframe_prefix, frame_of_seed_prefix with W-generation).
- ChainCore parts A,B BUILT (zFormula±, norm_pair, rootQ facts, frameP root transfers, seedframe_prefix, frame_of_seed_prefix). Committing. NEXT Part C: deep_ratio (V_tr = transjective summands, r = K uT(idx)) via deep τ-shift srcRep M ++ p, seedOrder frame, perron_unique ⇒ class O⁺, perron_line(±) + norm_pair for scalars. Then Part D: J at r_j and theorems ⊆, ⊇.
- ChainCore part C start: NormPV, normSum_pos, perron_of_frame± BUILT. Writing deep_ratio.
- deep_ratio BUILT (V_tr ⇔ transjective summand; |zp/zm| = K uT(idx)). Committing. NEXT Part D: helpers (phiU shift by coxPow k; perturb u generic; window index j + hsec; P⁻¹ coords = Σ_j-coords; B' = relabel lam B_t from Gram), sign_at_prefix (z^o<0 ⇔ p(cls lift)>0), chain_sub, chain_sup.
- Writing Part D helpers in ChainCore.
- Part D helpers BUILT (phiU_coxPow, companion_transpose_sub, exists_generic_u, relabel_of_gram, frameP_inv_apply, window_index, prefix_sign). Committing. Writing pF_liftP_cases + sign_at_prefix.
- sign_at_prefix + pF_liftP BUILT. Writing defs (IsInitSeg, CutOr, GNon) + chain_sub.
- chain_sub (⊆) BUILT. Committing. Next chain_sup (⊇).
- Writing chain_sup helpers: exists_sep_generic, shift_ctOf (srcRep a ++ rev(srcRep b) ++ ks), frameP_cvec_eq.
- chain_sup (⊇) BUILT. thm:chain both inclusions proved relative to a slope reference. Committing. Remaining: count ≤ n+1, O⁻ = O⁺⊕cut(V_tr), slope-reference construction from arbitrary Q0.
- Adding chain corollaries: chain_minus (O⁻ = O⁺⊕cut(V_tr) via perronNO_minus) and chain_count (≤ n+1 initial segments).
- chain_minus + IsInitSeg.total + initSeg_card_le BUILT. Committing. NEXT (c): intrinsic GNonI ⇔ GNon_ref; slope reference existence (slicechamber + transfer p0∘P=c_p p1 with c>0, window, sort by u via Thm M, relabel transfer); final unconditional theorem.
- PLAN (c) ChainFull.lean: GNonI (vertex λ± = Σ z_y compV y x; θλ⁺+λ⁻; StOk on companionAt∘o) + class invariance + gnon frame lemma (c₊c₋<0 via norm_pair, ellP_yp_pos) ; slope ref: ratio_transport (NuTransport-style cp,cm>0 via pF/qF on projClass→tclass), sort step (Theorem M + arrow_hom ⇒ sorted relabel upper), source step rootQ B 1 (frameP, dualBasis cols = tclass), iteration potential Π r_last/r_a < (ρ²)^K; MutEquiv bookkeeping; final chain theorem.
- SlopeRef.lean part1 written (ratY, uT_zero, ratY_transport, mulVec_projClass_of_dual, permMat*, upper_of_sorted). Building.
- SlopeRef part2 written (dual_col_prefix, frameP_dual, pot_step, source_step, slopeRef_aux, slopeRef_exists). Building.
- SlopeRef BUILT (slopeRef_exists). Next: ChainFull: GNonI, StOk class invariance, gnon frame lemma, final theorem.
- ChainFull.lean written (lamV, GNonI, stOk_congr, gnonI_congr, gnonI_iff_frame, gnon_iff_gnonI, exists_normPair, chain, exists_normPair'). Building.
- ChainFull BUILT. Adding imports + #print axioms, full build.
- Docs updated (PROGRESS thm:chain P, README). Committing. NEXT: neville_fn — check whether Seven's A-matrix facts follow from speyerThomas/Lemma D.
- SEVEN CHECK (2026-11-13): Seven arXiv:1201.4270 proofs use only c-vectors = sign-coherent real roots (ST+Kac) + elementary mutation combinatorics => follow from speyerThomas. SHORTCUT found: wind_o(C) in seed order = signed count of A_t-positive edges (a_vw>0 iff arrow backward in o); Seven-style reduction (mutate at interior vertex of chordless cycle: C' = C-{v}, [A'_uw>0]=[A_uv>0]+[A_vw>0], traversal preserved; source-mutation case preserves signed count) down to triangles; triangles via red/green (StOk) + quasi-Cartan at mu_k t. => proves InLambda(seed order) directly, removing neville_fn without Neville §5 / FN 14.10. Checking Lean infrastructure (seedOrder StOk, cvec mutation, IsChordlessCycle).
- Numeric check: signed A-positive count on chordless cycles = expected: 10061 cycles, 0 bad. Writing SevenCycles.lean.
- SevenCycles.lean part1 written (aT, aT_order red/green, mutation formulas, edge_unchanged, reduce_core, triangle_core). Building.
- SevenCycles part1 BUILT. Writing part2 (source_core, edgeT/cntA/expV, shifts, reduce_last, source_last, triangle, main induction).
- SevenCycles part2a BUILT (source_core, edgeT/cntA/expV, shifts, index lemmas). Writing 2b (reduce_last, source_last, triangle, main induction, neville_fn theorem).
- SevenCycles BUILT: neville_fn THEOREM (axioms: speyerThomas, igusaSchiffler). Removing axiom from ProperOrders, full build.
- neville_fn docs updated (AXIOMS, PROGRESS, README) + writeup Remark rem:Pdirect + status rows; Seven bibitem. Committing.
- NEW TASK (user: another literature axiom): igusaSchiffler. Plan: (1) nondegenerate case by matrix algebra: reflProd S v * V = V * c_G (G=V^T S V); W=V^T U0 V and T=upper(G) both satisfy X c_G = -X^T; Z=W-T skew, Z(c_G-1)=0, c_G-1=-T^-1 G invertible (det V≠0 from c-1 = V K, det(c-1)=±det S). (2) general B0: embed in Bhat=[[B0,wI],[-wI,0]] (det cartan ≠ 0 for w^2 > 2Σ|S|), mutate only at old vertices, restrict seed order. Only seedOrder uses IS.
- IgusaSchiffler.lean written (igusaSchiffler_nondeg, bigQ, cartan_bigQ_det_ne, bigQ_seed). Building.
- IgusaSchiffler.lean BUILT. Rewiring SeedOrder: seedOrder_nondeg (+hdet) and seedOrder via bigQ restriction.
- igusaSchiffler axiom deleted (seedGram via bigQ). Full build.
- Docs (AXIOMS/PROGRESS/README) + writeup Remark rem:ISc updated. Committing.
- preinj_limit via regular spanning: BLOCKED. (1) Strict dominance from dlPT_plus needs regular classes to span (left mu-eigenfunctional with |mu|=rho vanishes on regular classes); spanning is not derivable from DerivedModel fields (Kac gives modules for real roots, but certifying a real root regular needs p(R)<0<q(R)). (2) That sign classification (perron_regular) and ellP_yp_pos themselves use perron_limit_plus, i.e. dominance: circular. Also simplicity of rho <=> ellP.yp ≠ 0 (Perron-root derivative of tU+U^T), no elementary sign. Possible partial: maximality of rho via Birkhoff-Vandergraft on the Phi-invariant cone of preinjective classes (needs derivedModel) + M-matrix threshold t* = rho; simplicity would remain. Reporting to user.
- 2026-11-13 STOP POINT (usage limit). USER: "prove spectral facts fully with no axioms, use the paper's proof". Numerics: 14735 random connected wild acyclic quivers n=3..7: rho simple, strictly dominant (rel gap >= 0.27), y± > 0, ellP.yp > 0 (scratchpad spec.py; use /run/current-system/sw/bin/python3, venv numpy broken).
  Ringel, Math. Ann. 300 (1994) 331-339 (open access: https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0300/LOG_0030.pdf, scanned; render with /nix/store/9wxndncjva1acn178yk4x3rxy6507jd5-poppler-utils-26.10.0/bin/pdftoppm) proves for ANY connected GCM neither finite nor affine: rho(C)>1, multiplicity one, all other |lambda|<rho. Proof is ELEMENTARY: (1) graph with a cycle: Lemma 1 + Prop 1 give an admissible change of orientation (source sequence, Coxeter matrices conjugate) with a "grip" (i0..it); basis b(i)=e(i) off the grip, b(i_r)=sum_{j>=r} e(i_j); Prop 2: C maps cone K=cone(b) into itself (nonneg matrix), Prop 3: C^{h+t+2} maps K into K° (primitive); then Perron-Frobenius. (2) trees: bipartite case [A'Campo, Subbotin-Stekol'shchik]: Phi=[[XX^T-I,-X],[X^T,-I]], det(t-Phi)=(t+1)^{q-p} prod((t+1)^2 - t sigma_i), sigma_i eig of XX^T (primitive) -> PF.
  Mathlib: only Matrix.IsIrreducible/IsPrimitive DEFS (LinearAlgebra/Matrix/Irreducible/Defs.lean), no PF theorem.
  PLAN: (a) PF for primitive nonneg real matrices (positive eigvec, strict dominance, simple root of charpoly); (b) Ringel grips + cone (cycle case); (c) tree case: reorient to bipartite by source flips (rootQ/frameP conjugacy + relabel) + sigma analysis; (d) build SpectralData (ym via Phi^{-1} = Coxeter of relabel rev (-B)), prove spectral_dominant directly -> delete spectralData_nonempty AND preinj_limit (preinj_limit only used for spectral_dominant). Estimate ~3000-4000 lines, several sessions.
- RESUMED: step 1 Perron-Frobenius (PerronFrobenius.lean): radM = max |root|; not_super (Gelfand via tendsto_pow_entry_zero); abs eigvec of max root is eigvec; pf_exists; dominance via equality in triangle inequality with M^N>0; simplicity via min-ratio + left PF vector killing Jordan chains; finrank maxGenEigenspace = rootMultiplicity.
- PerronFrobenius.lean written (radM, not_super, abs_eigvec, pf_exists, eq_mul_unit_of_norm_sum_eq, perron_frobenius). Building.
- PerronFrobenius.lean BUILT, axiom-free (perron_frobenius: r>0, positive left/right eigvecs, strict dominance, simple root). Next: source-flip conjugacy + positivity transfer (row eq at flipped vertex: (rho+1)y_x = rho*sum_out + sum_in > 0), tree/bipartite case, Ringel grip lemmas, Prop 1, assembly. Note: Ringel's C (row action, R_0 first) = our Phi^{-1} = s_{n-1}...s_0 (column action); for y+ apply Prop1+Ringel to B^op.
- RINGEL PROTOTYPE (scratchpad ringel/*.py): grip found in flip class for 1308+ wild quivers with cycles; M=P^{-1} Psi P >= 0 and M^{h+t+2} > 0 always. Ringel Lemmas 3,4,5 verified; NOTE t=1 grips: "extra arrow g0->gt" only meaningful for t>=2 (Ringel's c_0 = a10+at0-1 double counts if t=1).
  Psi = Phi^{-1} = coxPow(-1) satisfies U^T Psi c = -U c, i.e. (Psi c)_k = -c_k + sum_{j<k} b_jk (Psi c)_j + sum_{j>k} b_kj c_j (knitting recursion; orientation-intrinsic).
  PRIMITIVITY PLAN (replaces Ringel's exact-time "clearly" claims, which need wave invariants that fail locally): work with c ≼ d (d-c in K, lambda-coords). Facts: (revQ) b(w) ≼ Psi b(w') for every arrow w->w' [cases w' non-grip (Lemma2 calc), interior grip (R2: b(g(r-1)) ≼ Psi b(g r)), w'=gt (Lemma3: non-grip in-nbrs get c>=B, g0 gets B_{g0 gt})]; (persist) m ≼ Psi m (Lemma 4); special vertex s with m ≼ Psi^k b(s): main case s=g0 (m ≼ Psi b(g0)); non-main: s=y (out-nbr of g0, y≠g1): alpha_{g0 y}>=2 => m ≼ Psi e_y; all alpha=1 => w ≼ Psi e_y, m ≼ Psi w (w = b(g0)+path x1..x_{s-1} + e_gt); link g0 -> y: b(x) ≼ Psi b(g0) (x non-grip -> gt), x ->* x1 via revQ along additional path, b(y) ≼ Psi e_{x1} (since (Psi e_{x1})_{g0} = B >= 1 forward to y). Every vertex ->* g0 via revQ (topological induction). Then m ≼ Psi^N b(v) for all v (uniform N by persistence), and Psi^{t+1} m ≽ m + sum_r b(g r) ≽ sum_v b(v) (Lemma 3 + Lemma 4) => M^{N+t+1} > 0.
- RingelCone.lean part1 written (psiM, psi_rec knitting recursion, Reach, Grip structure). Building.
- RingelCone part2 BUILT (basic sums, psi_simple_nonneg, Grip/IsG/w/InK/Prec, structural lemmas). Writing part3: inK_psi_simple (Lemma 2), inK_psi_w (Lemma 3 InK) by strong induction.
- RingelCone: Lemma 2 (inK_psi_simple) + Lemma 3 InK (inK_psi_w) BUILT, no sorry. Next: decomposition c = sum_{v∉G} c_v e_v + sum_r lam_r w_r => Prop 2 (psi preserves K); then Prec facts C1-C5, assembly.
- Ringel non-main (β) refined: use S = {v ∉ G : Reach x1 v ∧ Reach v x} and w'' = w 0 + Σ_{v∈S} e_v + w t; (1) w'' ≼ Ψ e_y (y third out-nbr of g0, y ∉ {g1,x1}); (2) m ≼ Ψ w''. Out-nbr on path may be grip (w 0 covers all grip). Link: Prec e_x (Ψ w0), revQ along Reach x1 x, Prec e_y (Ψ e_{x1}).
- Prop 2 (psi_inK, psi_prec, psi_pow_prec, decomp) BUILT.
- PRIMITIVITY DESIGN (verified on paper): lamV = λ-coords (gidx via Nat.find), bV, Pm/Lm (Lm*Pm=1 via lamV linear), M=Lm Ψ Pm, (M^k)_{a u}=lamV(Ψ^k bV u) a. Prec c d ⟺ ∀v lamV c v ≤ lamV d v. Facts: lamV_psi_ge (λ_a(Ψx) ≥ -x_a+Σ_out B x); revQ (Prec bV a ≼ Ψ bV a' for a→a'); Lemma4 c=Ψ1: c≥1 everywhere, ≥2 at non-sinks ⇒ 1+w_t ≼ Ψ1; main: 1 ≼ Ψ w0; non-main (3c): S={v∉G: Reach x1 v ∧ Reach v gt}, w''=w0+wt+1_S; s=x1 if B(g0,x1)≥2 else 3rd out-nbr y; (a) w'' ≼ Ψ e_s, (b) 1 ≼ Ψ w''; link0 bV x ≼ Ψ w0, link1 bV y ≼ Ψ e_x1. Assembly: N0=Σ_v K_v, persistence via Lemma4, prec_tail: 1+Σ_{i<t} w(t-i) ≼ Ψ^t 1.
- Writing part A (gidx, lamV, bV, Pm, Lm, linearity). Building.
- Part A (coords/matrices) BUILT. Writing part B (facts + primitive).
- RingelCone COMPLETE: primitive (M=Lm Ψ Pm, M^N>0) + nonneg_M, axiom-free. Committing. Next: spectral transfer (charpoly M = coxPoly, eigvecs), flips/relabel conjugacy, grip existence (Prop 1), tree case.
- REFACTOR: moving pure gram/conj lemmas (TheoremB: charpoly_eq_of_conj..det_isUnit_of_gram; SlopeRef: permMat..permMat_gram, coxPoly_eq_of_gram; PrefixFrame: euP..prefix_gram, bil_entry, rotPerm, frameP, frameP_gram) into new untainted CoxConj.lean so SpectralData construction can sit below axiom users.
- Writing FlipMoves.lean: ppR, EigEq (orientation-local eigen-eqs), eigEq_iff_coxeter, relabel/neg, cutFlip/PredClosed/Move/MoveReach, move_symm, eigEq_cutFlip (z' = λ⁻¹z on S), acyclic/connected preserved, coxPoly_relabel_eq, sort_prefix, coxPoly_move (via srcPrefix_inv + frameP_gram + upper_rot).
- FlipMoves.lean BUILT (no sorry): EigEq/PosEig, eigEq_iff_coxeter, eigEq_relabel, eigEq_neg (reverse arrows: λ↔λ⁻¹), cutFlip/PredClosed/Move/MoveReach, move_symm, eigEq_cutFlip, posEig_moveReach, isAcyclic_cutFlip, coxPoly_relabel_eq, sort_prefix, coxPoly_move, coxPoly_moveReach.
- 2026-11-13 STOP (usage limit). REMAINING PLAN (all in files NOT importing axiom users; final theorem in new file imported by Gstar/PerronLimit/SlopeRef/SmallSeed/SmallWild/TheoremB/TheoremBp):
  (1) wild ⇒ ∃ vertex of weighted degree ≥ 3: if all deg ≤ 2, cartan 2I-|B| is PSD (AM-GM), and Φv=μv with |μ|≠1 forces χ(v̄,v)=0 ⇒ Sv=0 ⇒ Φv=v, contradiction.
  (2) Lemma 1 (raw): repeat Move(J^c), J = reach set of x; edges in J unchanged, in-nbrs of J only shrink; ends with x unique source.
  (3) Case split with z (deg≥3) unique source: (I) every v≠z has exactly one in-nbr ⇒ graded by #ancestors ⇒ min-level moves to bipartite ⇒ bipartite analysis (T=|B| symmetric, T²=Φ+Φ⁻¹+2, PF on T+I, y± explicit (u_P, u_Q/√ρ),(u_P, √ρ u_Q), simplicity via geometric simplicity + ℓy⁺=|u_P|²(1-1/ρ)≠0). (II) some vertex has ≥2 in-nbrs ⇒ minimal-t configuration (Nat.find over MoveReach class) ⇒ inner_out by re-rooting at i_r via Lemma 1 ⇒ extra is (3b)/(3c) ⇒ Grip (after relabel) ⇒ PF on Lm Ψ Pm (RingelCone.primitive/nonneg_M); charpoly psiM = charpoly coxeter (CoxInv.charpoly_coxInv' + cartan_eq_companion_add); y⁻ = Pm v; y⁺ by running (II)/(I) on -B and eigEq_neg; r'=r by mutual eigenvalue bounds.
  (4) Build SpectralData + prove spectral_dominant directly; delete spectralData_nonempty and preinj_limit; docs/AXIOMS/PROGRESS/writeup; commit.
- RESUMED 2026-11-13: step (1) WildDeg.lean: wild ⇒ ∃ z, 3 ≤ Σ|B z x| via real/imag parts a,b of eigvec: Φ-invariance of χ ⇒ (|μ|²-1)(χaa+χbb)=0; symR=U+Uᵀ=2-|B| PSD if deg≤2; kernel ⇒ Φa=a, Φb=b ⇒ a=b=0.
- WildDeg.lean BUILT (wild_deg3). Writing MakeSource.lean: exists_rank, uniqSrc_of_reach_all, reach_all_of_uniqSrc, exists_cross_edge, makeSource (Lemma 1 by strong induction on #unreachable, move S = complement of reach set).
- MakeSource.lean BUILT (makeSource = Ringel Lemma 1). Writing GripExists.lean: PGrip (partial grip), exists_path, orient_cases (arborescence ∨ PGrip), reroot (re-root at g r via makeSource gives PGrip (t-r)), between, grip_of_pgrip, exists_grip (Nat.find minimal t).
- GripExists.lean BUILT (orient_cases, reroot, between, gripOfPGrip, exists_grip). Next RingelSpec.lean: SpecOut structure (pos, root, simple, dom, ym : PosEig B r⁻¹), Grip.relabel, specOut_of_grip via PF on toReal(Lm Ψ Pm), specOut transfer along MoveReach.
- RingelSpec.lean BUILT: SpecOut, Grip.relabel, specOut_of_grip (PF), specOut_transfer, specOut_of_pgrip. Cycle case DONE. Next: arborescence case (grading by #ancestors, min-level moves to bipartite, bipartite spectral theorem with explicit z_λ = (u on P, τ/(1+λ) u on Q), T = |B|, PF on T+I).
- BipartiteSpec helpers BUILT (line_of_pos, rootMult_one_of_line, primitive_add_one, isRoot_of_realEig, real_of_add_inv). Writing specOut_bipartite.
- BipartiteSpec.lean BUILT: specOut_bipartite (A'Campo case, explicit eigvecs, T²=Φ+Φ⁻¹+2, PF on T+1). Next: Arbor.lean (graded_of_arbor, bipartite_of_graded, specOut_of_arbor), then SpectralExists (final).
- SpectralExists.lean written (specOut_exists, spectral_exists via opposite quiver, spectralData_nonempty THEOREM, spectral_dominant THEOREM). Axioms spectralData_nonempty + preinj_limit DELETED from Spectral/Dominance. Full build running.
- Full build 1: name clash Matrix.zpow_neg (new Mathlib import via SpectralExists) in Perron.lean etc. -> qualified _root_.zpow_neg in 12 files. Writeup (H5) row/item + Remark rem:H5 updated, pdflatex clean. Full build 2 running.
- FULL BUILD PASSES (8433 jobs). #print axioms: spectralData_nonempty, spectral_dominant: [propext, Classical.choice, Quot.sound]. Tests/Axioms: remaining non-standard axioms speyerThomas, calderoKeller, derivedModel_nonempty, clusterModel_exists. decideMA_iff: derivedModel_nonempty + speyerThomas. Docs (AXIOMS/PROGRESS/README/writeup rem:H5/PDF) updated. Committing.
- 2026-11-13: user OK'd next step: audit derivedModel_nonempty fields (which are used, which might now be provable since H5 is a theorem).
- AUDIT derivedModel_nonempty (2026-11-13): ~30 fields, nearly all used. kronecker+cone only in TheoremM; kac only in Slices; dlPT_plus/minus only in Perron.perron_regular, which feeds TheoremM, Slices, Select*, ChainCore, SignStable, Walk, Bounds, NuBound. Removing the axiom = formalizing D^b(mod kQ) (AR theory, Happel, Kac real roots via BGP, Bondal/CB, dlPT growth for regular modules). Reported options to user.
- 2026-11-13 PIVOT (user): formalize efficiency claims of the algorithm (writeup has new material). Surveying writeup for complexity statements + PROGRESS.md status.
- PLAN (efficiency): Stage 1 = thm:accelr (macro-moves via DStep compositions, F2/F3, lem:consecutive, inductive ACCEL-R with counts, potential Psi, UG_r as hypothesis, U1=1, U2=2X+3). Stage 2 = ACCEL-R ends at Pi_phi. Stage 3 (ask user) = UG for r=3 (unaudited moonshot). Out of scope: bit-cost claims. Reading docs/moonshots/thmg/REPORT.md first.
- ACCEL-R FORMALIZATION DESIGN (2026-11-13):
  * Concrete inductive Call I Γ Γ' (cost t d : ℕ) (s : Bool = first step is an episode): done (no positive pair in I) | thick (thick macro-move, then rest) | episode (no thick macro-move; y top of I; sub-call on I.erase y; reduction of y mod S with k macro-firings, k ≤ U(|I|-1); then rest). t = thick count, d = #episodes directly followed by an episode (= [s_rest]).
  * Cost invariant (proved on paper by induction): cost ≤ t + f(|I|)·(t + d + [s]), f(m) = Σ_{r∈[1,m)} U_r. Thick: uses [s'] ≤ 1. Episode: c1 - t1 ≤ f(|I|-1)(t1+d1+1), k ≤ U_{|I|-1}(t1+d1+1).
  * Potential: t + d ≤ Ψ(Γ) - Ψ(Γ'), Ψ = Σ_i log2(h(γ_i)/h_min) ≥ 0, Ψ_0 ≤ nX. Needs: thick lowers Ψ ≥ 1 (by def of thick: product of moved heights at least halves); all ops never raise heights; D-episode (rest starts with an episode) lowers Ψ ≥ 1 by Lemma consecutive.
  * Final: cost ≤ nX + (nX+1)·Σ_{r=1}^{n-1} U_r(X).
  * Root-system inputs: (F2) case-2 move (h(y) - α h(x) < 0) is thick; (F3) non-thick ⇒ α h(x) < h(y)/2. Proof w/o Dyer: sequence f_0=y, f_1=x, f_{k+2}=α f_{k+1}-f_k; s_x maps f_{1+j} to -f_{1-j}; if all f_k in P then N(s_x) w.r.t. P infinite, contradiction (P = P_φ differs from Δ⁺ finitely). So the decreasing run from y hits the turning point; heights h(a_m)=u_{m+1}h1+u_m h2 with u_{m+1} ≥ 2u_m for α ≥ 3 ⇒ h(z) ≤ h(y)/4; α=2 ⇒ division (gain ≥ 13).
  * WRITEUP IMPRECISION: §8.7 defines macro-firing as ANY composition of allowed firings => every reduction is 1 macro-firing, U_r trivial. Intended (Conj UG): single firing or affine macro-firing. accelr unaffected (U_r hypothesis); U_2=2X+3 depends on it. To flag/fix.
  * Order: (1) abstract counting core (cost invariant + list lemma) — pure combinatorics; (2) concrete states/macro-moves/F2/F3; (3) Lemma consecutive; (4) Ψ accounting; (5) U_1, U_2.
- Writing AccelRoots.lean: chain (dihedral sequence through a positive pair), chain_props, refl_chain (s_x f_{j+1} = -g_j), pos_of_le, chain_inj (α=2 linear, α≥3 pairings), chain_not_allpos (posSys_inv_finite), heights_ne, F2 bound h(αx-y) ≤ h(y)/4 for α≥3 via first exit index K and β1=f_{K-1}, β2=-f_K.
- AccelRoots.lean BUILT (chain_not_allpos, heights_ne, f2_bound), axiom-free. Next: AccelConcrete (Sys instance: states, macro-move incl. α=2 division, thick, Ψ, Lemma consecutive, final accelr).
- Writing AccelConcrete.lean: states = subtype {Γ // all in P ∧ injective}; macroNew (α=2 & h(y)<2h(x): division β1=x-kδ, β2=δ-β1, k=⌊h(x)/h(δ)⌋; else (x, normPos(y-αx))); IsThick = new product ≤ old/2; Fire/Red with T-position; Ψ = Σ logb2(h/hmin); hmin parameter (positive lower bound on heights of P). Runs are over valid states (preservation not proved yet - note).
- AccelConcrete part 1 BUILT (defs, L lemmas, division_thick, thick_of_case2=F2, f3, macro_le). Writing part 2: Call frame/monotone, hthick/hred, Lemma consecutive, accelr.
- AccelConcrete BUILT: consecutive (Lemma 8.16), accelr (Thm 8.17 count) axiom-free; full build OK. PROGRESS rows added (conj:UG, lem:consecutive, thm:accelr, thm:rank4) incl. writeup imprecision on 'macro-firing'. Remaining Stage 1: U1, U2; validity preservation; Stage 2: termination/end Pi.
- 2026-11-13 USER: do items 1-3 (U1/U2 with corrected macro-firings; validity preservation; termination + end = Pi_phi).
  PLAN: (A) Valid := pos ∧ IsUnit det (injective derived); fire_valid, macro_valid (single: ±s_x y; division: β1 = chain_{k+1}, β2 = -chain_{k+2}, det change 1 via 3 column ops).
  (B) MacroR := Fire ∨ AffinePair (Ã1 run: two nodes with pairing -2, maximal play within them); RedR ⇒ red. exists maximal play (strong induction on ⌊h(y)/hmin⌋). U1: |S|=1 ≤ 1. U2: |S|=2 obtuse, a = -pairing: a=2 one affine macro; a≠2 maximal play length via fired values V_{t+1} = aV_t - V_{t-1} (a=0: ≤2, a=1: ≤3, a≥3: ≤ 2X+1, doubling away from min; V_t < H0/hmin).
  (C) Stage 2: termination (every iteration lowers a height; heights in a finite set) + end obtuse ⇒ Pi_phi via R1/Dyer (needs gen invariant; division gen-preservation).
- AccelRun part A BUILT: fire_valid, macro_valid (division: chain_two, column ops, gen via chain conjugation). Next part B: RedR, maximal plays, U1, U2.
- Writing AccelRun part B: Stuck, AffRun (Ã1 run), MacroR, RedR (⇒ red), steps_snoc/play_steps/play_tg, fire_drop, exists_maxplay (induction on N with h < N hmin), tpos_of_stuck, red_one, seq_bound (a=0: L≤2, a=1: L≤3, a≥3: min/doubling), play_two_seq (nodes alternate, V_{t+2}=aV_{t+1}-V_t), red_two.
- AccelRun part B BUILT: RedR/MacroR/AffRun, exists_maxplay, tpos_of_stuck, red_one (U1=1), seq_bound, play_two, red_two (U2 ≤ 2X+3). Next part C: termination + end = Pi.
- Writing AccelRun part C: measure μ = Σ_i #{v ∈ F : h v < h(Γ i)} (F = roots of P with h ≤ H0, finite), accel_exists (strong induction on |I| then μ; episode progress via F2/top as in consecutive), accel_end (Dyer), accel_run.
- AccelRun part C BUILT: accel_exists (termination), accel_end (Pi via Dyer), accel_run. All axiom-free. Full build OK. Writeup §8.7 macro-firing definition fixed; PROGRESS thm:accelr row updated. Committing.
- 2026-11-13 USER: prove EVERY run terminates. Small-step semantics AccelSteps.lean:
  Frame = loop I | red I y Γ0 (Γ0 ghost = state at episode start); Config = St × List Frame.
  Step: ret (¬pos), thick, start (pos, ¬hasThick, top y, y∈I: push loop (I.erase y), parent → red I y Γ), fire (single firing of y vs I.erase y), finish (TPos → loop I).
  Good: heights ≤ H0; Chain (lower frames are red I y Γ0 with upper.set = I.erase y); reds facts (pos/¬hasThick/top/y∈I at Γ0, current heights ≤ Γ0's); topred (top red ⇒ Γ ≠ Γ0 ∨ ¬pos (I.erase y) Γ).
  Rank = toLex (meas Γ, V), V = Σ wt, wt(loop I) = 3^|I|, wt(red I y Γ0) = 0 if Γ0 = Γ else 2·3^|I|. Fresh finish impossible (no_trivial_finish).
  Theorems: step_good, rank_lt, no_infinite_run, progress, final (empty stack ⇒ ¬pos univ ⇒ Pi via Dyer; botSet invariant).
- 2026-11-13: writing lean/QuiverMutation/AccelSteps.lean (first draft, wt(loop I)=|I|+1, fresh red 0, stale red |I|+2). Usage limit hit; draft may need fixes.
- 2026-11-13: AccelSteps done (ac4115b, axiom-free). Now: PROGRESS.md thm:accelr row + memory update.
- 2026-11-13 USER: 'sure' -> prove every complete small-step run assembles into Call (CPS invariant Inv: [] => ∃ Call univ Γi Γ; loop I => ∀ Call I Γ Γe → Inv Γe rest; red I y Γ0 => ∃ Γ1, Call (I.erase y) Γ0 Γ1 ∧ RTG Fire Γ1 Γ ∧ ep-facts ∧ ∀ Call I Γ0 Γe → Inv Γe rest), then accelr count with U = 1.
- 2026-11-13: run_call + run_count done (axiom-free, full build OK). Committing.
- 2026-11-13 USER: finite bound on total steps? Plan: Run gets counters f (firings), N (all steps); run_len N+len+reds = τ+f+3ε+1; run_fire f·hmin ≤ Σh(init)-Σh(c); extend (Acc+progress: every run prefix extends to a complete run, counts grow); run_steps: N ≤ nX + n(H0-hmin)/hmin + 3(n-1)(nX+1) + 1.
- 2026-11-13: run_steps done (axiom-free, full build OK).
- 2026-11-14 USER: 'Sure' -> shrink certBound to 2^poly(n, log β) so decideMA searches exponentially many certificates. Step 1: read SmallSeed/SmallFinite/SmallWild to locate the 3^(5^(n²)) (PSD branch) and wRN = (..)^MN (wild window) terms.
- 2026-11-14 design: decideMA' B := ∃ M ∈ reach K B (BFS within box K=max(β,2), (2K+1)^{n²} rounds), certSearch K' M with K' = new single-exp certBound'. Pieces: W1 wild least-window (generalize wild_coords to Φ^{m-k}, Nat.find window, wR' = Λ²√(Kc/Kg)·wR1); W2 smallSeed' with in-box mutation prefix (PSD comps -> acyclic, trivial cert); W3 BFS reach + lemmas; W4 decideMA'_iff; W5 explicit single-exp bound on certBound'.
- 2026-11-14: W1 DONE (wild_coords generalized to Φ^{m-k} with ρ^{|m|}; least_window lemma; wR = Λ²√(Kc/Kg)·wR1; wRN = Λ²(KcN·KgInvN+1)·R1N; MN/wM_le removed; maxHeartbeats 400000 on wild_small). Next: DecideExp.lean with BoxReach (inductive), bfsStep/reach (iterate (2K+1)^{n²}+1, stabilization), smallSeed' (PSD comps -> acyclic via BoxReach), decideMA'.
- 2026-11-14: W2-W4 DONE (DecideExp.lean compiles: BoxReach, SmallData, smallSeed', bfsStep/reach, decideMA'_iff). Next: full build, axioms, then W5 explicit bound certBound'_le.
- 2026-11-14: W5 DONE (certBound'_le, decideMA'_search_le, axiom-free). Fixed docstring: per-check root descent is ≤ height steps (exponential), not polynomial. PROGRESS + memory updated.
- 2026-11-14 USER: formalize docs/combinatorial-M/PROOF.md. Step 1: read it.
- 2026-11-14: DerivedModel is a full derived-category structure (cannot be built). Plan: remove derivedModel_nonempty from the decideMA'_iff chain by reproving the D-lemmas it uses (wild_small -> exists_generic_s, slicechamber, standard_axis, std_chamber, std_height, std_sign) via PROOF.md. Mapping deps.
- 2026-11-14: writing lean/QuiverMutation/ArrowIneq.lean (PROOF.md Thm 1 via flows; equality case -> all degrees 2 -> contradicts wild_deg3). Explore agent mapping D-deps in background.
- 2026-11-14 dep map (agent): decision path uses D only via wild_small: D.exists_generic_s, D.std_chamber (cls only), D.slicechamber (theoremM arrow form + `slice` field + posSys_phiU[kac,dlPT]), standard_axis(D1) [cls_mod_nonneg,T_mod,T_shmod], std_sign/std_height/wild_coords(D1) [posSys_phiU_pset, pset_standard, phiU_generic, heights, nu_lower — kac, dlPT], ev_pF/qF_ne_zero(D1). uT(m,i)=ρ^{2m-2} ym_i/yp_i (D.uT_zero in SlopeRef.lean + uT_eq). Plan: stage 1 formalize PROOF.md results standalone (Thm1, Cor1.1, 1.2, Lemma 3.1-3.3, Thm2, Cor 2.1-2.4); stage 2 rewire wild_small D-free.
- 2026-11-14: ArrowIneq.lean DONE: arrow_ineq (Thm 1) + ellP_yp_pos_comb (Cor 1.1), axiom-free. Next: Cor 1.2 (uT decreasing along T-arrows, D-free formula), Lemma 3.1 mesh, sections/Lemma 3.2, Thm 2.
- 2026-11-14 KEY SIMPLIFICATION: wild_small uses Q0 only to get Q1 with standard chamber = axis chamber (hu1std); slopeRef_exists gives such Q1 (window max r < ρ² min r) and is D-free once upper_of_sorted uses arrow_ineq. Then for Q1 need D-free: std_sign (Thm 2 at projective section: e_k = p_k - Σ_out b p_l = -Φp_k + Σ_in b Φp_i, φ_t(e_k) affine ≥0 at A_k,B_k), Cor 2.3 (p,q≠0 on real roots, via |φ_u|≥h + Φ-shifts), nu_lower, std_height (cases on signs of q(e_v), endpoints A_v,B_v ∈ u(T) so δ-good applies), std_width/std_chamber (formula). General sections/Thm 2 NOT needed for Theorem D.
- 2026-11-14: SlopeRef D-free (slopeRef_exists: speyerThomas only); NuBound split (nu_lower_of core). Now rewriting StdChamber Std section D-free with tu + phi_simple_ends + std_sign + Cor 2.3 + heights.
- 2026-11-14: StdChamber D-free part compiles (tu, phi_simple_ends, std_sign, std_nonvanishing (Cor 2.3), std_height_simple, std_height). Now SmallWild: drop DerivedModel ns, wild_coords via new lemmas, wild_small via slopeRef_exists' + axis_of_window.
- 2026-11-14: MILESTONE: decideMA_iff, decideMA'_iff, wild_small, slopeRef_exists depend only on speyerThomas (derivedModel_nonempty removed from Theorem D). decideME_iff: calderoKeller + speyerThomas. Files: ArrowIneq, StdChamber (tu, phi_simple_ends, std_sign, std_nonvanishing, std_height_simple), NuBound (nu_lower_of), SlopeRef (upper_of_sorted via arrow_ineq; imports PrefixFrame/ReflClass instead of ChainCore), CoxConj (rootQ moved), SmallWild (wild_coords D-free), WildSmall (new: slopeRef_exists', axis_of_window, wild_small), SmallSeed/DecideExp rewired, ChainFull import.
- 2026-11-14 USER: which axioms now? Checking all axiom decls + #print axioms on main theorems.
- 2026-11-14 USER: estimate work to remove calderoKeller, derivedModel_nonempty, clusterModel_exists. Checking corR2/gstar/theoremBp D-uses.
- 2026-11-14 PLAN (agreed with user, before /compact): remove non-speyerThomas axioms.
  STATE: decideMA_iff/decideMA'_iff: speyerThomas only (commit e50244c, 2b4e232). decideME_iff: + calderoKeller.
    derivedModel_nonempty used only by: TheoremBp.theoremBp/theoremBp_reject (D.slicechamber, exists_generic_s, walk_conclusion,
    prop_descent(_terminal), posSys_phiU_pset, phiU_generic, transport), ProperOrders.corR2 (prop_descent, transport, phiU_generic,
    descOK_of_transport, card_nongeneric_le), Gstar.gstar (slicechamber, heights), ChainFull.exists_normPair' (not on chain's path).
    clusterModel_exists: tauShift, signstable, select_exists'/perronNO' (+minus), chain, theoremB.
  STEP 1 (derivedModel_nonempty): formalize rest of docs/combinatorial-M/PROOF.md §3-4: general sections (IsSection, TArrow in Derived.lean;
    isSection_of_succClosed exists), Lemma 3.2 (sink move: Φ⁻¹x_k = Σ b x_l - x_k via mesh Lemma 3.1; dual basis γ'_k=-γ_k, γ'_l=γ_l+b γ_k = s_{γ_k}Γ;
    Gram = BGP reflection at sink — write out 3.2(b)), Theorem 2 for every generic u (f_k affine ≥0 at A_k,B_k using 3.2(c)), Cor 2.1/2.2/2.4,
    then D-free slicechamber/posSys/phiU_generic/heights, re-prove prop_descent, walk lemmas, theoremBp, corR2, gstar.
    Reuse: StdChamber (tu, phi_simple_ends = projective-section case), ArrowIneq (arrow_ineq), CoxConj/PrefixFrame frames, SlopeRef.
  STEP 2 (calderoKeller): decideME via certificates relative to a FIXED acyclic representative: bounded # source steps to slope reference
    (Perron ratio bound + rho_sub_one_ge), c-vector transport seedframe_prefix (ChainCore), BFS for finite/affine; doubly-exp bound OK.
  STEP 3 (optional): numerics for combinatorial τ-shift (cyclic rotation of reflection factorization applies Φ⁻¹ per vector; sign conditions are the obstacle).
  Import-cycle notes: SlopeRef must not import ChainCore; SevenCycles imports SmallSeed; WildSmall imports SlopeRef.
- 2026-11-14 (post-compact) STEP 1 start: reading TheoremBp.lean, Gstar.lean, ProperOrders corR2 and the D-lemmas they use (slicechamber, posSys_phiU_pset, phiU_generic, prop_descent, walk_conclusion, heights, transport) to design D-free general-section layer.
- 2026-11-14 STEP 1 DESIGN (D-free general sections, Lean conventions: x^k_a = tclass B (k a) a, S'_k = {x | x.1 ≤ k x.2}):
  (L1) mesh: tclass (m+1) i + tclass m i = Σ_{B l i>0} B l i • tclass (m+1) l + Σ_{B i j>0} B i j • tclass m j.
  (L2) moves: k ↦ k ± e_i, both sections. Then new x'_i = Σ_a c_a x_a - x_i (c_a = |B i a|) in BOTH directions (mesh).
       Reachability: any two sections connected by moves (measure Σ|k_a-k*_a|; A = argmax d, pick sink of Q_k|A by lex (k_a,a)).
  (L3) IH(k): ∃ w ∈ W, χ(x^k_a, w e_b) = δ_ab ∧ χ(w e_a, w e_b) = E_k a b, where Q_k: a→b iff (B a b>0 ∧ k_a=k_b) ∨ (B b a>0 ∧ k_b=k_a+1),
       E_k = I - (arrows of Q_k). Step: w' = w s_i (w s_i e_b = γ_b + c_b γ_i, γ'_i = -γ_i) — no Gram calc needed for duality;
       Gram step: i is source (adding) / sink (removing) of Q_k, BGP reversal formula. Base k=0: w=1 (χ(p_a,e_b)=δ), E_0 = companion.
  (L4) from IH: γ_a = Σ_b E_k a b x_b = x_a - Σ_{a→b} c x_b; γ_a = -Φx_a + Σ_{b→a} c Φx_b (pair with γ_c using χ(γ,Φx)=-χ(x,γ)).
       Slice chamber: order σ by lex (k_a, a); quiver mutation-equivalent via source/sink mutations.
  (L5) Theorem 2: generic u, k_u: f_a(t)=φ_t(γ_a) affine, f_a(A_a)≥0, f_a(ρ²A_a)≥0, not both 0 ⇒ φ_u>0 on Γ_{k_u} ⇒ PosSys φ_u = WPos w_{k_u}.
  (L6) tclass injective (generic u separates tu values; equal tu ⇒ both in section k_u, dual basis contradiction).
  (L7) PSetT S' := {tclass x : x∈S'} ∪ (Δ⁺ \ ±T) ∪ {-tclass x : x∉S'}. Part2 (non-T part of WPos w_k constant) anchored at k=0,
       Part1 (tclass x ∈ WPos w_k ↔ x ∈ S'_k) anchored at k_u via Thm 2; both propagate along moves (flip at source: γ_i = -tclass(Φx_i)).
       ⇒ slice_pset' D-free, preprojective positivity D-free, perron_regular' (density of generic u + Cor 2.3).
  Then port Walk/Intermediate/Slices/DescentSeed/Genericity/Q1Axis/TheoremBp/corR2/gstar to tu/tclass/PSetT (drop D).
- 2026-11-14: GenSection.lean part A compiles (companion_eq_pos, tclass_succ, mesh_proj, mesh, IsMove(+symm, levels, mesh)). Next: secQ/secE/SecFrame, frame_zero, frame_move, exists_move_toward, secFrame_exists.
- 2026-11-14: GenSection frames compile (secQ, secE, SecFrame, secFrame_zero, IsMove.euler, SecFrame.move). Next: exists_move_toward (reachability), section_induction, secFrame_exists.
- 2026-11-14: GenSection: exists_move_toward, section_induction, secFrame_exists (Lemma 3.2(a),(b) all sections) compile. Next: nondegeneracy, Lemma 3.2(c) formulas, tu_arrow (D-free), frame f-values, Theorem 2 (phi_frame_pos, PosSys = WPos).
- 2026-11-14: GenSection: gamma_eq/gamma_eq' (3.2(c)), nondegeneracy, tu_eq/tu_shift/tu_succ/ev_phiU_tclass/tlevel_lt/gt, tu_arrow (Cor 1.2) compile. Next: secQ_arrow, frame_ends, phi_frame_pos, posSys_eq_wPos_of_pos, exists_section_of_generic (Theorem 2).
- 2026-11-14: GenSection: secQ_skew, secQ_arrow, exists_nbr, SecFrame.ends, SecFrame.phi_pos (Theorem 2), posSys_eq_wPos_of_pos compile. Next: exists_section_of_generic/axis_chamber, mutate_sinkSource, secQ mutation-equivalent, topological σ, SecFrame.sliceChamber.
- 2026-11-14: GenSection: exists_section_of_u, axis_chamber (Thm 2 packaged), mutate_sinkSource, IsMove.secQ_mutate, secQ_mutEquiv compile. Next: topological sort σ, SecFrame.sliceChamber (IsSliceChamber), then PSet layer (tclass inj, Part1/Part2, slice_pset').
- 2026-11-14: GenSection: secKey, secKey_lt_of_secQ, SecFrame.sliceChamber (IsSliceChamber + quiverOfGram = relabel σ secQ) compile. GenSection DONE (Lemma 3.1, 3.2 all sections, Thm 2). Next file GenPSet.lean: SecFrame.unique, flip at moves (γ_i = -Φx_i at add, x_i at remove), finite_tu_Icc, exists_generic dense, tclass_inj, Part1/Part2, PSetT, slice_pset', posSys_phiU', nonvanishing (Cor 2.3), perron_regular'.
- 2026-11-14 MILESTONE: GenPSet.lean compiles; secFrame_exists, sliceChamber, axis_chamber, slice_pset', posSys_phiU', pq_ne_zero, perron_regular', tclass_inj all axiom-free (PROOF.md §3-4 core). Next: commit; then port Walk/Intermediate/Slices/DescentSeed/Genericity/Q1Axis/TheoremBp to tu/tclass/PSetT.
- 2026-11-14: porting Walk.lean -> WalkT.lean (namespace QuiverMutation.TF) by script: D.uT->tu, D.cls (D.tobj x)->tclass B x.1 x.2, D.PSet->PSetT B; manual: level_slice (exists_section_of_tail+tu_arrow+secFrame+slice_pset'), pset_standard (slice_pset' k=0), regular case -> perron_regular'.
- 2026-11-14: WalkT.lean (TF namespace) compiles first try, axiom-free (walk_inc_reaches, walk_dec_step, wstate_standard...). Next: DescentSeed/Genericity/Transport/Q1Axis ports, then TheoremBp.
- 2026-11-14: DescentT.lean (phiU_generic', invSet_phiU_finite', TF.transport, TF.exists_generic_s, TF.card_nongeneric_le, TF.prop_descent(_terminal)) compiles first try, axiom-free. Next: Q1Axis standard_axis port, TheoremBp port.
- 2026-11-14 MILESTONE: TheoremBpT.lean: TF.theoremBp, TF.theoremBp_reject depend only on speyerThomas (no D hypothesis). TF.standard_axis axiom-free. Next: corR2 (ProperOrders), gstar (Gstar), exists_normPair' (ChainFull).
- 2026-11-14: corR2 (ProperOrders, in place: AnyClass section D-free, TF.transport/prop_descent/card_nongeneric_le) now speyerThomas-only. Next: gstar (needs D-free heights + nu_lower_of for slice quiver).
- 2026-11-14: gstar (Gstar.lean in place, TF.heights via posSys_phiU'/perron_regular', nu_lower_of + pq_ne_zero for slice quiver) now AXIOM-FREE. Next: exists_normPair' (ChainFull).
- 2026-11-14 STEP 1 DONE (pending full build): exists_normPair' D-free; old DerivedModel.theoremBp/_reject removed from TheoremBp.lean; axiom derivedModel_nonempty DELETED from Derived.lean. Docs updated (AXIOMS, README, PROGRESS, Tests/Axioms). Next: STEP 2 calderoKeller (decideME_iff, cor_class).
- 2026-11-14: STEP 1 COMMITTED (full build OK, Tests/Axioms checked). Starting STEP 2 (calderoKeller).
- 2026-11-14 STEP 2 design: decideME_iff CK-free via RelOK(Q,B2): ∃ refl path p (len ≤ n²) from Q=c1.B0, π, Q1 = relabel π (mutateSeq p Q) upper; ∃ M ∈ BFS-reach(B2); ∃ cert (Q1,r,σ) valid for M, r bounded. Cases: wild conn (slopeRef ≤ n(n-1) source steps via arrow_ineq; M=B2), PSD conn (class ⊆ box2: M = relabel Q, p=[]), disconnected (glue). cor_class IS Caldero-Keller restated: plan to make it conditional (CK as hypothesis) unless CK provable.
- 2026-11-14: wild_small_at (given slope ref Q1, c.B0 = Q1) split out of wild_small; source_step now also returns B2 = relabel τ (mutate 0 B). Writing RelCert.lean: ReflWithin, reflPathOK_relabel/glue, pot_lt (gap lemma ⇒ ≤ m(m+1) source steps), slopeRef_within, RelData (+mono/relabel/glue), relSeed (conn PSD / conn wild / disconnected), relSearch, decideME CK-free.
- 2026-11-14: RelCert.lean part 2 DONE: decideME_iff (new def: cert for B1 + BFS reach of B2 + relSearch with ≤ n² reflections) depends ONLY on speyerThomas. Old decideME removed from DecideEquiv. Next: cor_class is CK itself -> make CK an explicit hypothesis (def CalderoKeller), delete axiom; docs.
- 2026-11-14: STEP 2 COMMITTED (full build OK, 8447 jobs). Literature axioms left: speyerThomas, clusterModel_exists. cor_class conditional on CalderoKeller n.
- 2026-11-14 USER RULE: never take unproven statements as hypotheses (smuggling); every unproven input must be an explicit axiom or absent. cor_class with CalderoKeller n hypothesis violates it. TODO: audit all headline theorems (Tests/Axioms, README, PROGRESS) for DerivedModel/ClusterModel/CalderoKeller hypotheses; fix (D-free restatement, obtain from explicit axiom, or remove). Then attack clusterModel_exists (what's used: tauShift via lemmaD, complement, tauC, cls_inj).
- 2026-11-14: audit done. Plan: PortsT.lean (TF ports of anyclass, depth_order, R1 lemmas: D-free, ST only); Discharged.lean (leaf: theoremM', theoremB', select_pass', select_unique', *_minus' from clusterModel_exists; axiom calderoKeller + cor_class'); then docs report only discharged/D-free versions.
- 2026-11-14: PortsT.lean (TF.anyclass ST; TF.depth_order, TF.lemR1, TF.generic_of_obtuse axiom-free) + Discharged.lean (theoremM', theoremB', select_*' from clusterModel_exists; axiom calderoKeller + cor_class') built; docs report only these. Next: full build (leaf files only -> fast), commit, then clusterModel_exists analysis.
- 2026-11-14 clusterModel_exists analysis: core = re-rooting lemma: dvec B0 (srcRound ++ ks) = τ̃(dvec B0 ks) (τ̃ d = Φ d unless d = -p_i ↦ p_i), from lemmaD + ctOf_srcRep. Plan: numerics first (Lean conventions), then combinatorial proof by induction on ks (sign-coherence from ST). Hand computation suggests exceptional case subtle.
- 2026-11-14 tau-shift numerics (docs/tau-shift/): round re-rooting formula on d-vectors TRUE (7260/7260); one-step c-vector version FALSE; sign flips along induction not explained by c_k=±p_i alone (57/343). Direct induction needs a combinatorial model of rigid objects (Reading–Speyer frameworks?). Reported to user; awaiting choice of route.
- 2026-11-14 USER: route 1 (Reading–Speyer Cambrian frameworks). Step: literature check — do RS frameworks prove the re-rooting formula (all seeds, wild acyclic) combinatorially? Search arXiv.
- 2026-11-14 PLAN (agreed, before /compact): replace clusterModel_exists by axioms that are FAITHFUL statements of published theorems only (user: "replace this axiom that seems quite sussy with only axioms from established papers"; numerics never count as justification; no unproven hypotheses ever).
  State: literature axioms = speyerThomas (ST Thm 1.4, iff), calderoKeller (CK II Thm 4; only cor_class' in Discharged.lean), clusterModel_exists (ClusterCat.lean; used by tauShift -> theoremB', select_*', perronNO', chain, theoremM').
  Steps: (1) replace ClusterModel field `lemmaD` (our derivation) by Fu–Keller's own theorem (FK Trans AMS 2010 Thm 6.3(a),(b), Prop 6.2: g-vector = index ind_T, compatible with mutation) + the standard index formula on the fundamental domain (ind = U0[-], ind(P'_i[1]) = -e_i); (2) PROVE our Lemma D from it in Lean (NZ duality gmat_transpose_mul_cmat already proved; model index + anti-equivalence Ψ = τ⁻¹D : C_{H'} → C_H as needed); (3) audit every remaining field (DerivedModel fields incl. dlPT caveat, slice, kronecker, cone; complement BMRRT Thm 5.1; tauC BMRRT Prop 1.3; cls_inj Kac/Happel–Ringel) against sources with theorem numbers + conventions, record in AXIOMS.md; also audit speyerThomas statement vs ST Thm 1.4.
  Build-time rule (user): avoid editing upstream files; new lemmas in new leaf files; module builds while working, one full build per milestone.
  Last commits: 8cfe0cd (no unproven hypotheses: PortsT.lean, Discharged.lean), 6038fe7 (docs/tau-shift numerics). Reading–Speyer route ruled out (Cambrian framework incomplete in wild type).
- 2026-11-14 (post-compact) USER REMINDER: (1) never hypotheses, only axioms; (2) axioms must be DIRECT translations from papers, with the paper on hand to check. Replace clusterModel_exists (sussy) by Fu–Keller's own theorem. Step now: read ClusterCat/FuKeller/GMat; download FK paper (arXiv 0710.3152) + BMRRT etc. into docs/papers/ (own dir), extract exact statements.
- 2026-11-14 FK READ (docs/papers/fu-keller-0710.3152/FuKellerClusterCoeff.tex, arXiv source; pdf alongside):
  * Thm 6.3 (label thm3): C ⊃ add T triangulated 2-CY realization of B (n×n), B^0 = first r cols, rank r; P = add(T_{r+1..n}), U = ⊥(ΣP).
    (a) M ↦ X'_M = X^T_{ΣM}: bijection {indec rigid of U, not in P, reachable from T} → cluster variables of A(B^0); reachable CT objects of U ↔ clusters.
    (b) M ↦ [ind_T M : T_i]_{i≤r} bijection onto g-vectors of cluster variables. Prop 6.2 (prop6): g_T(X'_M)(i) = [ind_T M : T_i]; (b) index in U/P.
  * g-vector def (§4.2, from FZ IV §7): z = R(ŷ) x^g, R primitive rational polynomial, ŷ_j = Π x_i^{b_ij}, rank B̃ = r.
  * §6.6: B acyclic, Q quiver of B, C_{Q̃} for Q̃ = Q + arrows r+i → i is a principal gluing; thm 6.3 holds for acyclic principal coefficients.
  * CONVENTIONS pinned by FK Example (§6.2, A4: 3→1→2←4, B(T)^0 given): b_ij = #(i→j) − #(j→i); AR quiver shows irreducible maps P_3→P_1→P_2←P_4, P_3,P_4 simple projective ⇒ FK's "kQ-modules" = representations of Q^op. Our DerivedModel B0 (Euler form = companion B0) = reps of Q_{B0} (TO VERIFY companion def). So FK applied to B0 lives in reps of Q^op (writeup's Ψ), or FK applied to -B0 lives in our category.
  * Labelled seed ↔ CT compatibility (T_t mutated along tree, ζ(ΣT_{t,i}) = x_{t,i}) appears only in the PROOF of Prop 2.x (ClusterCharacterProperties); statement = surjections. Derivable in Lean from 6.3(a) bijection + BMRRT exactly-two-complements + x'_s ≠ x_s.
  Idea: formalize principal-coefficient cluster algebra concretely (field ℚ(x,y)); g-vector of x_{l,t} = gmat column PROVABLE (torus-scaling homogeneity ⇒ x = F(ŷ)x^g; F primitive needs F(0)=1 via sign-coherence).
- 2026-11-14 DESIGN (FK route, derivation of lemmaD checked by hand):
  * FK applied to B := -B0 (quiver Q' of -B0; FK's kQ'-modules = reps of Q'^op = Q_{B0} = OUR DerivedModel B0; B(H) = -B0 computed independently in our category: arrow a→b gives irreducible P_b→P_a — consistent with FK).
  * Combinatorics (provable): round = [0..n-1]; (-B0, I) --round--> (-B0, -I), G = -I; (B,C) ↦ (-B,-C) commutes with mutation and sgnCol/rowE factor unchanged ⇒ C^{-B0}_{round++ks} = -C^{B0}_{ks}, G^{-B0}_{round++ks} = -G^{B0}_{ks}.
  * Category: ctOfFrom H round = H[1] (0 source, hom(P_a,P_b)=(p_b)_a=0 for a<b). FK ⇒ ind_H(ctOfFrom H p, l) = g^{-B0}_{l,p}; index formula ind_H X = U0ᵀ cls X on FD ⇒ U0ᵀ cls(ctOf ks l) = -gmat B0 ks col l = lemmaD.
  * FK g-vector def = FZ IV Def 7.10 (docs/papers/fomin-zelevinsky-IV-math0602259/ca4.tex l.3243): R primitive = ratio of polynomials not divisible by any u_i (NO Laurent phenomenon needed). Uniqueness FZ IV Prop 7.8: prove in Lean via exponent supports in L = AddMonoidAlgebra ℚ (Fin n ⊕ Fin n → ℤ), K = FractionRing L.
  * Lean pieces: (a) ClusterAlg.lean (K, x, y, ŷ, cluster pattern, HasGVec, uniqueness, HasGVec x_{l,p} (gmat col) under sign-coherence via G B_t = B^0 C_t); (b) combinatorics of -B0 pattern; (c) FK model of C_{Q̃} (Obj, ext, T : Fin n ⊕ Fin n → Obj, CT per FK def, cluster structure [BMRRT 5.1], 2n summands [BMRRT 3.3], ind, FK 6.3(a)(b)+6.2(a) with φ(T_i)=x_i) + transfer to C_Q (E, BIRS I.2.1 via FK §6.2, FK §6.6 equivalence with label perm σ ∈ Aut(B0), FK 6.2(b) index transport, index formula on FD [citation TBD]); (d) lemmaD as theorem.
- 2026-11-14 ROUTE CHOSEN (hybrid; supersedes C_{Q̃} design): papers on hand in docs/papers/{fu-keller-0710.3152, dehy-keller-0709.0882, palu-math0703540, fomin-zelevinsky-IV-math0602259, bmrrt-math0402054, keller-1202.4161, plamondon-1004.0830}.
  Axiom A (FK Thm 6.3(e) via §6.6, about the CONCRETE principal-coefficient cluster algebra of acyclic B): g-vectors of the same cluster variable w.r.t. t, t'=μ_l t satisfy g'_l=-g_l, g'_j=g_j+[b_jl]_+g_l - b_jl min(g_l,0).
  Model fields replacing lemmaD (all in C_Q): ind T X (index w.r.t. labelled CT T); ind_self [Palu Lemma 2.1(3)]; quiv T (B(T), FK §2.3 def); quiv H = -B0 [BMRRT Prop 1.5 Hom_C, ASS irreducible maps P_b→P_a for arrow a→b; consistent with FK §6.2 example]; quiv_mut [BIRS cluster structure (4), holds for C_Q per FK §2.3]; dk_transform [DK Thm 3.1 + DK §4/BIRS (3) multiplicities]; ind_H on FD = U0ᵀ cls [Palu def of index + projective resolution triangle].
  Lean: DK induction ⇒ ind_H(T_{p,l}) = backTo p e_l (= DK g†); FK axiom + existence + uniqueness at t0 ⇒ backTo p e_l = FZ g-vector at t0 = gmat (degree argument); round trick (-B0 pattern, ctOfFrom H round = H[1]) ⇒ lemmaD.
  Files: ClusterAlg.lean (cluster algebra, HasGVecAt, uniqueness t0, existence propagation, degree thm, axiom fuKeller_gvec), NegPattern.lean, ClusterIndex.lean (leaf, IndexModel + lemmaD proof), then rewire ClusterModel.
- 2026-11-14: ClusterAlg.lean COMPILES (axiom-free): LPoly/Amb, mon, CSeed (exchange relation per FK §2.1), clusOf, IsClusterVar, CSeed.yhat, Prim, HasGVecAt (FZ IV Def 7.10), hasGVecAt_init_unique (FZ IV Prop 7.8 at t0, support argument), hasGVecAt_self, Seed/CSeed.mutate_mutate. Next: Axioms/FuKeller.lean (gMut + axiom fuKeller_gvec_mutation = FK Thm 6.3(e) relational form), ClusterDegree.lean (RepAt invariant ⇒ HasGVecAt t0 x_{l,ks} (gmat col) under column sign-coherence + G B = B0 C).
- 2026-11-14: Axioms/FuKeller.lean (gMut, axiom fuKeller_gvec_mutation) and ClusterDegree.lean COMPILE. ClusterDegree (axiom-free except what CoherentPath hypotheses need — none): RepAt invariant, exch_div_rep (uniform in sign), repAt_of_coherent, hasGVecAt_init_gmat, exch_ne_zero_of_coherent. Next: NegPattern.lean — CoherentPath (-B0) (srcRound n ++ ks), gmat (-B0) (srcRound ++ ks) = -gmat B0 ks, IsAcyclic (-B0); then FK chain lemma (backTo) on the cluster side.
- 2026-11-14: NegPattern.lean COMPILES (axioms: speyerThomas via cvec_signCoherent): mutate_neg, Seed.mutate_neg, srcPrefix/srcRound/flipSign/flip_B_succ (DUPLICATES of ClusterRound — remove there at wiring), negPrefix_inv, seedOf_neg_round, gmat_neg_round, gmat_mul_B, coherent_neg_round, isAcyclic_neg. Next: FKChain.lean (backFrom + hasGVecAt_backFrom via FK axiom + involution; backFrom gMut (-B0) (srcRound++ks) e_l = -gmat B0 ks col l).
- 2026-11-14 MILESTONE (leaf files): FKChain.lean (backFrom, hasGVecAt_backFrom, backFrom_neg_round) and ClusterIndex.lean (dkPhi, IndexData {ind, ind_self, quiv, quiv_proj, quiv_mut, ind_mut, ind_proj}, isCT_P, roundCT, foldl_srcRound_P, ind_backFrom, lemmaD_of_index) COMPILE. Next: wire — ClusterModel field lemmaD → idx : IndexData; theorem ClusterModel.lemmaD; move srcPrefix etc. out of ClusterRound; full build; docs.
- 2026-11-14 WIRING: renamed ClusterAlg.xv → xinit (clash with LowerBound.xv). Plan: dkPhi + IndexData move to ClusterCat (before ClusterModel); field lemmaD → idx; theorem ClusterModel.lemmaD (C) (hskew) (hup) in ClusterIndex; call sites (ChainCore, ClusterRound, ClusterStab, PrefixRoot, SelectExists, SelectMinus, SelectPass) pass hskew hup; ClusterRound imports ClusterIndex and drops srcPrefix/srcPrefix_succ/srcRound/flipSign/flip_row_nonneg/flip_B_succ; SelectPass imports ClusterIndex.
- 2026-11-14: wiring done (ClusterCat: dkPhi, IndexData, field idx; ClusterIndex: ClusterModel.lemmaD; call sites updated; ClusterRound dupes removed; root imports). AXIOMS.md/README/PROGRESS/Tests updated. Full build 8 running. After it: check Tests/Axioms, commit. Then STEP 3 audit (complement BMRRT 5.1, tauC BMRRT 1.3, cls_inj, DerivedModel fields) with papers on hand.
- 2026-11-14 citation fix: Hom_C(P, Y) = Hom_{kQ}(P, Y) is [BMRRT, Prop 1.7(d)] (arXiv numbering: section-shared counter; Prop 1.3 = AR triangles/τ̃, 1.5 = fewnonzero, 1.6 = indecomposables = S, 1.7 = symm (b) Ext¹_C symmetric, (c) Ext¹_C of modules, (d) Hom from projectives; Thm 3.3 = n summands; Thm 5.1 = two complements). AXIOMS.md fixed; ClusterIndex.lean docstring still says "Prop. 1.5" — fix at next edit batch (avoid extra rebuild now).
- 2026-11-14 COMMITTED c2c8f05: Lemma D is a theorem (full build OK 8455 jobs; Tests/Axioms: ClusterModel.lemmaD/lemmaD_of_index use speyerThomas + fuKeller_gvec_mutation; theoremB', select_*', chain, tauShift add clusterModel_exists; cor_class' only calderoKeller; 56 axiom-free, 35 ST-only). Papers kept local (docs/papers/*/ git-ignored; README + fetch.sh committed). NEXT: STEP 3 audit of complement / tauC / cls_inj / DerivedModel fields against sources; fix ClusterIndex docstring "Prop. 1.5" → "Prop. 1.7(d)".
- 2026-11-14 STEP 3 START (user: "yes let's do those next"): audit clusterModel_exists fields (complement, tauC_*, cls_inj, idx) and DerivedModel fields against sources. Plan: (a) field usage analysis — delete fields used by nobody (an unused false field would still make the axiom false); (b) for each remaining field: exact published statement, theorem number, conventions, paper on hand in docs/papers/; restate/split if composite; record in AXIOMS.md.
- 2026-11-14 STEP 3 field analysis (meta closure of constants, scratchpad fields.lean/users.lean): theoremM' uses Obj..P + cls_sh,cls_tau,cls_P,hom_sh,hom_tau,serre,mod_decomp,mod_unique,hom_mod_vanish,cls_mod_nonneg,T_mod,T_shmod,hom_path,hom_preinj_preproj,hom_reg_preproj,hom_preinj_reg,kronecker,cone,dlPT±; theoremB' uses all but hom_self; tauShift uses only cls_sh,cls_tau,cls_P,sh_tau,hom_sh,serre,mod_unique,hom_mod_vanish,euler,P_mod,cls_mod_nonneg,T_mod,T_shmod,T_cls_inj,T_ne_sh (+cluster fields); select/chain add kac (only via DerivedModel.realRoot_cases) and dlPT± (only via DerivedModel.perron_regular). hom_self unused everywhere.
  SHRINK PLAN: P1 theoremM' from hom_path + tu_arrow (path ⇒ strict u decrease) — drops kronecker, cone, dlPT, preinj/reg vanishing from theoremM'. P2 theoremB' via TF ports (TF.transport, TF.exists_generic_s, phiU_generic', TF.prop_descent, pq_ne_zero) + signstable. P3 select/chain: ev_qF_ne_zero → pq_ne_zero; ellP_ne_zero_of_realRoot → pq_ne_zero; PrefixFrame realRoot_cases → case ±tclass else perron_regular'; ChainCore perron_regular on regular CT summands → perron_regular' + NEW lemma: dual basis of c-vectors (seed order, Gram unitriangular) = iterated reflections of c-vectors ⇒ ± real roots. P4 rerun analysis; split/delete unused fields; P5 audit remaining fields with sources (EuDML/e-periodica for Kac 1980, Happel 1987).
- 2026-11-14 STEP 3 refactor design: import cycle (CoxConj→PrefixRoot→ClusterStab; StdChamber→PsiBound→NuBound→SignStable) blocks importing GenPSet/ArrowIneq into SignStable/SelectPass/PrefixFrame. So: AxisFacts.lean (after Spectral): structure AxisFacts sd := {ellP_yp, pq_ne (real roots), perron (PosRoot ∉ ±T)} + split lemma; AxisFactsProof.lean (after GenPSet): axisFacts. PerronCT.lean: cT_rigid, perron_regular_ct (CT summands: lemmaD + dvec_isRealRoot (DualRoots.lean, done) + cls_inj), pF_cls_neg_ct. Phase A: on-path callers use these (new primed lemmas; old lemmas untouched). Phase B: unused fields → Prop class DerivedModel.Extra with same-named accessor theorems [D.Extra] (auto-included instance), old files declare variable [D.Extra]. Phase C: audit remaining fields.
- 2026-11-14 Phase A done (module builds OK through Discharged): DualRoots.lean (bil_reflSeq: iterated reflections = χ-dual basis for unitriangular Gram; dvec_isRealRoot), AxisFacts.lean (+split with ±T/sign info), AxisFactsProof.lean (axisFacts), PerronCT.lean (extC_cT via tauC_ext, perron_regular_ct, pF_cls_neg_ct), TheoremBT2.lean (TF.signstable, TF.theoremB). Edited: SignStable (signstable_of_cluster/signstable take hF), TheoremB (D.theoremB takes hF), SelectExists/SelectMinus/SelectPass (pq_ne_zero, ellP_yp_pos_comb, perron_regular_ct, select_pass/select_unique take hF), ChainCore (hperr, pF_liftP takes hpreg, phiU_generic'), PrefixFrame (prefix_coord_nonneg takes hF; vector split; Φ⁻¹β ≥ 0 via ev_qF_coxPow), Discharged (theoremM' from hom_path + tu_arrow via tu_lt_of_tpath; theoremB' := TF.theoremB). Next: full build, field analysis.
- 2026-11-14 Phase B: field analysis after Phase A: reported theorems use DM fields {Obj,cls,sh,tau,hom,P,IsMod,cls_sh,cls_tau,cls_P,sh_tau,hom_sh,serre,mod_unique,hom_mod_vanish,euler,P_mod,cls_mod_nonneg,T_mod,T_shmod,T_cls_inj,T_ne_sh} + hom_path (theoremM' only) + cluster {complement,tauC_fd,tauC_ext,cls_inj,idx.*}. Moved 12 fields (hom_tau, mod_decomp, arrow_hom, hom_preinj_preproj, hom_reg_preproj, hom_preinj_reg, kronecker, cone, kac, dlPT±, slice) into `class DerivedModel.Extra` (accessor theorems keep old names), deleted hom_self and ClusterModel.tauC_surj; 47 old internal decls (extra_users.tsv) got [D.Extra]. Backup of Derived.lean in scratchpad. Full build next.
- 2026-11-14 Phase A+B COMMITTED (full build 8460 OK; Tests/Axioms: 61 axiom-free, 38 ST, 18 ST+FK, 13 +clusterModel_exists, theoremM' only clusterModel_exists, cor_class' only calderoKeller). Next (Phase C): replace ClusterModel.cls_inj by DerivedModel field mod_rigid_inj (CB §3 Consequence (3), verbatim) + theorem cls_inj; Lean proofs that T_cls_inj, T_ne_sh are redundant (tclass_inj, pF_tclass_pos); AXIOMS.md audit table per field.
- 2026-11-14 Phase C edits: Derived field mod_rigid_inj (CB92 §3 Consequence (3) verbatim); ClusterModel.cls_inj now a THEOREM (field removed); FieldRedundancy.lean (T_cls_inj_of_classes, T_ne_sh_of_classes). CB notes on hand: docs/papers/crawley-boevey-quiver-lectures (pdftotext via nix poppler-utils). Full build next.
- 2026-11-14 Phase C: full build 11 OK (mod_rigid_inj, cls_inj theorem, FieldRedundancy). AXIOMS.md audit table written (per field: source, on hand?, verbatim/redundant/standard). Sources NOT on hand (asked user): Happel LMS LN 119 (cls_sh, sh_tau, hom_mod_vanish, hom_path), Ringel LNM 1099 (T_mod/T_shmod general wild, hom_path). AMS (Trans AMS 1982 preprojective partition) blocks bots; GDZ (Happel 1987) JS-only. Docstring fixes applied (BMRRT Prop 1.7(d), ClusterCat/Derived docs); full build 12 running; then commit.
- 2026-11-14 USER: "Easy cleanups + research try". Plan: (a) remove axiom calderoKeller + cor_class' (Corollary class = CK theorem itself; cited, not formalized); (b) hom_path → DerivedModel.Extra, drop theoremM' (arrow version tu_arrow stays, axiom-free); (c) redundant fields T_cls_inj/T_ne_sh: removing them syntactically needs threading wild hypotheses through tobj_injective's users (huge) — report as provably redundant instead; (d) research: signstable from Speyer–Thomas alone. Reduction: ST criterion is Φ-invariant except sign conditions (reflProd conjugates to Φ; form preserved; q(Φ^m v) = ρ^{-m} q(v)). signstable ⇐ Lemma Q: in every seed, ST's sign conditions hold with sign replaced by sign(q) (then v = Φ^{-K} c works by ST 'if'). Misfits (sign ≠ q-sign) = ±tclass(m≥1) (preinjective-type).
- 2026-11-14 cleanups: calderoKeller axiom + cor_class' removed; hom_path → Extra; theoremM' removed (tu_lt_of_tpath kept); ratio_bound/levels take [D.Extra]. Docs updated. Research findings: (1) Lemma Q (Φ^{-K} shift via ST 'if') FALSE in general — by Lemma D a CT summand at level ≥1 would need class = −(preprojective dim); (2) replacing FK by DK §2.4 sign-coherence + NZ duality fails: NZ's induction (Prop 1.4 & (1.12)) needs sign-coherence of C-patterns rooted at all seeds with both ±B_t; ST covers acyclic roots, DK covers roots T with matrix −quiv(T) only. Swap FK→DWZ (sign-coherence for all skew-symmetric) possible but count unchanged. Waiting for build 14.
