# MH moonshot — notes (started 2026-11-12)

Conjecture MH: every X in a mutation-acyclic class reaches an acyclic quiver through quivers Y with M(Y) <= M(X).
Equivalently: every connected component of every sublevel set {Y in class : M(Y) <= m} contains an acyclic quiver.

## Plan
1. Experiments (rank 4 box, rank 5 samples) on stronger statements:
   S2 (geodesic descent): some neighbour Y with M(Y) <= M(X) and d(Y) = d(X)-1 (d = distance to acyclic set).
   S1' geodesic within plateau; S1 monotone geodesic.
2. Literature: FN long cycles Sec 6 (global descent, vortex), Ervin–Neville reddening/forks.
3. Proof attempts: rank 4 / c-vector potential.

## Log
- read forks REPORT, fk.py, e7_box.py, e2b, journal (passes are between two quivers; MH weaker), writeup background.
- code/geo.py: BFS (non-forks only; forks reached from non-forks point back, Warkentin 2.5/2.8) to nearest acyclic layer.
  COMPUTED: S2 and even "ALL closer neighbours Y have M(Y) <= M(X)" hold on rank-4 box |b|<=5 (3317 YES non-fork
  non-acyclic, D<=7), rank-4 walks R=2 (400, D<=15), R=3 (400, D<=13), rank-5 walks R=1 (300, D<=13). 0 failures.
  => new CONJECTURE G (geodesic monotonicity): if Y=mu_k X and d(Y)=d(X)-1 (d = distance to acyclic set) then M(Y)<=M(X).
  G implies MH (every geodesic works). Unique closer neighbour in ~90% of cases.
- code/ball.py: exhaustive G test in balls around the labelled acyclic set. PITFALL found: labelled acyclic quivers of a
  class are NOT connected by sink/source mutations (relabelled copies, e.g. K4-minus-edge with the 0 at another pair;
  sections carry a label permutation). Fixed by fixpoint (BFS radius 2R, add closures of new acyclic quivers; distances
  <= R then exact). First (buggy) run gave spurious violations at acyclic X.
  COMPUTED: rank 4, all 401 acyclic seeds with entries <=2, radius 5: 656,244 non-fork nodes checked, 0 violations of G.
- COMPUTED: rank 4, all 2666 acyclic seeds entries <=3, radius 5: 3,007,508 non-fork nodes checked, 0 violations of G.
- PROVED: Lemma D1: A acyclic, Z = mu_k A  =>  M(mu_j Z) >= M(Z) for all j != k.  (all cyclic triangles of Z contain k;
  a max entry can only drop via a cyclic triangle u->j->k->u, and then b_uj >= b_uk*b_kj >= m stays in row j.)
  => G holds for all X with d(X) <= 2.
- FALSE: "same-distance neighbours have M >= M(X)" (e.g. (-5,0,4,-1,-1,-1), d=6, mu_3 gives M 4, d=6); weak-fork at the
  closer vertex fails ~15% (e.g. (2,-1,2,-2,19,-6)). So G needs a subtler mechanism.

## Proof notes (draft)
Setting: Gamma = labelled mutation graph of a connected mutation-acyclic class, Acyc = acyclic quivers in Gamma,
d(X) = dist(X, Acyc).  Conjecture G: d(mu_k X) = d(X)-1  =>  M(mu_k X) <= M(X).
- L0 (Warkentin 2.5 + Tree Lemma 2.8): if X non-fork, mu_k X fork, then por(mu_k X) = k and every non-backtracking
  continuation stays in forks. Hence geodesics from non-forks avoid forks; for a fork F with por r, mu_r F is the unique
  closer neighbour.
- G at forks: mu_r F is entrywise <= F (forks report U2/U4; BMR heredity + BBH give C>4 for all cyclic triangles of F).
- E0: A acyclic => mu_k A entrywise >= A.  => G at d=1.
- D1 + Cor: G at d=2 (see Log).
- Rank 3: non-acyclic non-forks of mutation-acyclic rank-3 classes are cyclic (1,b,c), b<=c (abundant non-forks have a
  repeated max, C-4=(a-2)(a+2-c^2)<=0 -> mutation-cyclic by BBH). Their acyclic neighbours: opposite c -> (1,b,c-b);
  opposite b only if b=c -> (1,c,0); opposite 1 only if b=c=1 -> (1,1,0). All have M<=c. With forks: G in rank 3.
- Abundant acyclic classes: every non-acyclic quiver is a fork (Ervin L2.15) => G, MH.
- G => MH, and G => M is minimised on Acyc (M(X) >= M_0 := M(any acyclic quiver of the class)).
- Data: max d at given M in rank-4 box: d = M+2 for (-M,-1,M,-1,-1,-1), M<=5 (linear); huge non-forks have d ~ log M.
- code/cpp/ballg.cpp: C++ port of ball.py (128-bit entries, overflow-depth tracking => exactness radius shrinks if
  overflow). Matches Python node counts. Driver code/run_ballg.sh (8 procs).
  COMPUTED: rank 5, all 267 acyclic seeds entries <=1, radius 4: 4,678,128 non-fork nodes, 0 violations of G.
- Theorem K (proof sketch, see REPORT): G (=> MH) for every class containing a key (Ervin 2306.07502 Def 4.1):
  pre-forkless part (Lem 4.21) has only d<=2 non-acyclic elements -> Cor D2; pre-fork subgraphs (Lem 4.23, Cor 4.25):
  away moves are M-non-decreasing (entrywise except mu_k' at wings, where the dropping entry a < b <= M by the wing
  inequality b >= a+2); root edge mu_r at pre-fork entrywise non-increasing (U4 on both forks, b_kk' fixed); forks: U.
  Ervin numbering checked from source: Def 4.1 key, Def 4.5 pre-fork, Def 4.14 wing, Def 4.18 tip, Cor 4.20,
  Lem 4.21 (key subgraph), Lem 4.23, Cor 4.25, Cor 5.3, Lem 2.15.
- (moved above two items from a stray docs/moonshots/NOTES.md created by a mis-scoped cd; stray file deleted.)
- New stronger forms, COMPUTED 0 failures:
  G'': every away move at Z keeps some maximal entry of Z (>= M(Z)). (mech.py: in rank-4 balls the mechanism is always
       "a max entry survives"; never "all max drop but another entry rises".)
  SK : K(Z) = non-away vertices; (1) Z restricted to away vertices is acyclic; (2) oriented 3-cycle (k,q,j), k in K,
       j away, |b_kq| = M  =>  |b_qj| = M.  SK => G'' => G (Lemma WF argument).
  ballg2/ballg3: rank 4 entries<=3 r5: 2,657,548 nodes, 2,672,052 away moves (G''), 1,350,160 SK checks, 0 fail.
                 rank 5 entries<=1 r4: 4,678,128 nodes, 5,315,860 away moves, 2,122,508 SK checks, 0 fail.
  geog (C++ walks, G at every geodesic node): rank 5: 2230+1936+2010 inputs; rank 4 R3: 2324; rank 6: 1097+1274+944;
       rank 7: 1351; 0 violations (inputs with BFS > limit or 2^124 overflow skipped: biased to d<=8).
- Lemma WF (PROVED): K pairwise non-adjacent, Z-K acyclic, each oriented 3-cycle has its edge opposite the K-vertex
  weakly largest => every mu_j (j not in K) keeps a max entry. Covers forks, mu_k A, mu_K A. But wF1' at the closer
  vertex fails for 7-40% of non-forks, already at d=2 (e.g. (10,-2,-2,2,2,0), closer {2,3}, b_23=0: covered by K={2,3}).
- sparse rank-6 walks (code/cpp/geog_f, seeds out/seeds_n6_sparse.txt: 3000 random trees/unicyclic/bicyclic, weights
  1-3): 1834 inputs completed (1366 over the 800k BFS limit), 8438 geodesic nodes, 0 violations of G.
- rank 5, seeds entries <=2 (25961), ballg3 radius 3: partial at report time: 8122 seeds, 71,383,570 nodes (G; d<=2
  part is proved), 70,621,365 away moves (G''), 21,550,777 SK checks: 0 failures. Run continues (timeout 2h);
  final totals -> out/bg3_n5_R2_r3.summary.

## REPORT
(MH moonshot, 2026-11-12. Labels: PROVED, COMPUTED, CONJECTURED, FALSE. Code in code/, outputs in out/.
M = max|b_ij|. Gamma = labelled mutation graph of a connected mutation-acyclic class; Acyc = its acyclic quivers;
d(X) = dist(X, Acyc). A neighbour Y = mu_k X is "closer" if d(Y) = d(X)-1, "away" if d(Y) = d(X)+1.)

### Question
MH: every X in a mutation-acyclic class reaches Acyc through quivers Y with M(Y) <= M(X). Prove, refute, or vary.

### Findings
1. CONJECTURE G (geodesic monotonicity; new, strictly stronger than MH). If Y is a closer neighbour of X then
   M(Y) <= M(X); equivalently, away moves never lower M. Then EVERY shortest path X -> Acyc has M non-increasing, so
   MH holds with path length exactly d(X). Stronger forms that also survived every test:
   - G'': for every away move mu_j at Z, some maximal entry of Z keeps absolute value >= M(Z) in mu_j Z.
   - SK: with K(Z) = {k : d(mu_k Z) <= d(Z)}: (1) the full subquiver on the away vertices V-K(Z) is acyclic; (2) in every
     oriented 3-cycle (k,q,j) with k in K(Z), j away and |b_kq| = M(Z), also |b_qj| = M(Z).  SK => G'' => G => MH.
   COMPUTED, 0 counterexamples: exact balls around Acyc (rank 4: all 2666 acyclic seeds with entries <=3, radius 5;
   rank 5: all 267 seeds entries <=1, radius 4, and 8122 of 25961 seeds entries <=2, radius 3; rank-5 key classes,
   3200 seeds, radius 4) and BFS geodesic DAGs from random-walk inputs in ranks 4-7 (d up to 15). Numbers below.
2. PROVED partial results (proofs below):
   (a) G at every fork.  (b) Lemma D1: A acyclic, Z = mu_k A => M(mu_j Z) >= M(Z) for all j != k; hence G for all X
   with d(X) <= 2.  (c) Lemma WF ("weak point-of-return sets"): if K is a set of pairwise non-adjacent vertices, Z-K is
   acyclic and in every oriented 3-cycle the edge opposite its K-vertex is weakly largest, then every mu_j, j notin K,
   keeps a maximal entry; covers forks, mu_k A and mu_K A.  (d) G (hence MH) in rank 3 and in abundant acyclic classes.
   (e) THEOREM K: G, hence MH, holds for every mutation class containing a key (Ervin, arXiv:2306.07502, Def 4.1:
   abundant acyclic except one edge kk' of weight 0 or 1, k,k' adjacent in the acyclic order), every rank n >= 3; this
   includes the rank-5 key families.  (f) Consequences of G: MH; M is minimised on Acyc (M(X) >= M_0, the common value
   on acyclic quivers of the class, which share a weighted graph up to relabelling by Caldero-Keller); the plateau BFS
   of forks/code/fdecide.py finds an acyclic quiver at depth exactly d(X).
3. FALSE stronger variants (all in mutation-acyclic classes):
   - away moves entrywise non-decreasing: ~10% of away moves fail, e.g. (2,-6,2,-2,1,-2) (d=1) -mu_1-> (-2,-6,4,2,-1,0)
     (d=2), b_23: 2 -> 0;
   - every non-closer neighbour has M >= M(X): (-5,0,4,-1,-1,-1), d=6, closer vertex 2, mu_3 gives M=4 at the same d
     (same-distance M-descents occur at square/pentagon partners of a closer vertex);
   - X is a weak fork at its closer vertex: fails for 7-40% of non-forks, already at d=2 ((10,-2,-2,2,2,0));
   - G with W or with the sorted |b|-vector in place of M (oriented 4-cycle, type D4);
   - "labelled acyclic quivers of a class are connected by sink/source moves": relabelled copies occur (K4 minus an
     edge with its 0 elsewhere). A first version of ball.py made this error and reported spurious violations.
4. COMPUTED structure. Every non-acyclic non-fork in a mutation-acyclic class had an entry 0 or 1 (rank-4 box |b|<=5,
   3317 quivers; all walks). CONJECTURED: abundant + mutation-acyclic => acyclic or fork. Local filters do not prove it
   (1040 rank-4 abundant non-fork non-acyclic classes with |b|<=6 pass triangle + Rem 2.2 filters; those with |b|<=5 are
   NO by forks e7). Growth: d = M+2 for (-M,-1,M,-1,-1,-1) (rank-4 box maximum, M<=5); non-forks with entries ~1e31
   have d ~ 15. The closer neighbour is unique ~90% of the time, but greedy "minimise M" misses it in 2/3317 cases.
   c-vectors relative to the geodesic's acyclic end A: geodesics from A are often not green (150/400 rank-4 walks had
   no green sampled geodesic); the closer vertex never carried the tallest c-vector (751/751). No rule extracted.

### Proofs
L0 (Warkentin thesis Lemma 2.5 and Tree Lemma 2.8). If X is a non-fork and mu_k X a fork, its por is k (else
mu_k(mu_k X) = X would be a fork by 2.5), and every non-backtracking continuation stays among forks. Hence geodesics
from non-forks avoid forks, and for a fork F with por r, mu_r F is the unique closer neighbour.
(a) Full subquivers are mutation-acyclic (BMR08 Cor 5.3), so cyclic triangles of the abundant F have C > 4 (BBH);
forks Prop U2/U4 give mu_r F <= F entrywise.
E0. A acyclic => mu_k A >= A entrywise (b_ij changes only along i->k->j, where b_ij >= 0 towards j). G at d=1.
Lemma D1. Fix a topological order of A; I, O = in-, out-neighbours of k. In Z = mu_k A the arrows at k reverse,
b^Z_uv = b^A_uv + b^A_uk b^A_kv >= 0 (u in I, v in O), other entries unchanged; so Z-{k} has only forward arrows and
every oriented 3-cycle of Z contains k. Let j != k, m = M(Z). Row j keeps absolute values; an entry b_pq (p,q != j)
decreases only if {p,q,j} is an oriented 3-cycle, which contains k, so the entry is some b_ku. The cycle is k->u->j->k
(u in I, j in O) or k->j->u->k (j in I, u in O); the u-j entry is b^A_uj + b^A_uk b^A_kj, resp. b^A_ju + b^A_jk b^A_ku,
>= |b_ku|. If |b_ku| = m this row-j entry is maximal and survives, so M(mu_j Z) >= m. Cor: if d(X)=2, a closer
neighbour is Z = mu_k A and X = mu_j Z with j != k.
Lemma WF. A maximal b_pq with p,q notin K can only be attacked by j notin K through an oriented 3-cycle avoiding K -
none. A maximal b_kq attacked by j lies in a cycle (k,q,j) whose edge q-j, opposite k, has weight >= M and lies in row
j. Instances: forks (Warkentin 2.3(a),(c)); mu_k A (as in D1); mu_K A, K pairwise non-adjacent (added terms forward and
>= b_uk b_kv). The same argument shows SK => G''.
Rank 3. Abundant cyclic non-forks have a repeated maximum (a,c,c) with C-4 = (a-2)(a+2-c^2) <= 0: mutation-cyclic (BBH).
Other non-acyclic non-forks are cyclic (1,b,c), b<=c, at d=1; mu_v gives an acyclic triangle iff the product of the
two edges at v is <= the opposite edge, so the acyclic neighbours are (1,b,c-b), (1,c,0) (b=c), (1,1,0) (b=c=1), all
with M <= c. With (a), G holds.  Abundant acyclic classes: only acyclic non-forks (Ervin Lemma 2.15); use (a).
Theorem K. Keys are acyclic (Ervin Cor 4.2). By Ervin Def 5.1, Cor 5.3, Lemma 4.21 every quiver of the class lies in
(i) the finite pre-forkless part: keys and R, R~ (acyclic), wings (adjacent to keys), tips (adjacent to wings) and,
for q = |b_kk'| = 1, four non-acyclic quivers each adjacent to a key - so all non-acyclic members have d <= 2 and Cor D2
applies; (ii) a fork tree - (a); (iii) a pre-fork component C (component of a pre-fork Q with vertices r,k,k' after
deleting the mu_r edges at Q and Q~; Lemma 4.23, Cor 4.25): members are tips, wings, pre-forks, forks, every path to
Acyc exits through those edges, d(P) = dist_C(P,{Q,Q~}) + d(Q). By the tree structure (4.23, proof of 4.25: the point
of return is the last mutated vertex, or k/k' for wings/tips) every away edge in C is a non-return move, so it suffices
that the exit is non-increasing and non-return moves are M-non-decreasing:
 - exit mu_r at a pre-fork: U4 on the forks P-{k}, P-{k'}; b_kk' fixed since r->k iff r->k' (Def 4.5(2));
 - pre-fork, mu_m (m notin {r,k,k'}): Warkentin 2.5 on both forks, b_kk' fixed: entrywise >=;
 - pre-fork, mu_k: 2.5 on P-{k'}; a pair (i,k') changes only along i->k->k' or k'->k->i, then the triangle is acyclic
   by Def 4.5(2) and the entry grows;
 - wing (por k), mu_m (m != k,k'): >= on W-{k'} (2.5) and W-{k} (E0); m lies on a k-k' path (W^k_{k'} = W_0-{k,k'}),
   so |b_kk'| goes from <= 1 to >= 3;
 - wing, mu_k': >= on W-{k} (E0); for q=1 an entry a = |b_ik| in an oriented 3-cycle (k,i,k') becomes b-a with
   b = |b_ik'| >= a+2 (Def 4.14); a < b <= M and b survives, so M does not drop;
 - tip (por k'), mu_m (m != k,k'): >= on T-{k} (2.5) and T-{k'} (2.5 or E0); b_kk' fixed if q=0; if q=1 and m in
   T^k_{k'} the triple k,m,k' is an oriented cycle and |b_kk'| grows to >= 3;
 - forks: 2.5.  This uses only Ervin's structural lemmas plus Warkentin 2.3/2.5, U2/U4, BMR, BBH.

### Experiments (0 violations everywhere)
Scripts: geo.py (BFS to nearest acyclic layer, closer-neighbour stats), gen_walk.py, ball.py and cpp/ballg.cpp ->
ballg2 (+G'') -> ballg3 (+SK) (exact balls; fixpoint over relabelled acyclic copies: BFS radius 2R, distances <= R
exact; 128-bit entries, exact radius shrinks on overflow), cpp/geog.cpp (walks; G at every geodesic node), run_ballg.sh,
diagnostics rules.py desc.py wfork.py wf2.py wfd.py wfk.py mech.py cvgeo.py cvrule.py green.py abund.py.
- geo.py: rank-4 box |b|<=3/4/5 (all YES non-fork non-acyclic from forks e7): 391/1305/3317, d<=7; walks rank 4 (R=2,3:
  400+400, d<=15), rank 5 (R=1: 300, d<=13): every closer neighbour has M <= M(X).
- ballg2/3 rank 4, entries <=3, radius 5 (exact r5 for 1688 seeds, r4 for 978): 2,657,548 nodes (G), 2,672,052 away
  moves (G''), 1,350,160 SK checks.  ball.py rank 4 entries <=2 r5: 656,244 nodes.
- ballg2/3 rank 5, entries <=1, radius 4 (r4 for 255 seeds, r3 for 12): 4,678,128 nodes, 5,315,860 away moves,
  2,122,508 SK checks.  Rank-5 keys (3200 seeds, weights {2,3}, special edge 0/1), r4: 1,381,120 nodes.
- ballg3 rank 5, entries <=2, radius 3 (partial, 8122/25961 seeds): 71,383,570 nodes, 70,621,365 away moves,
  21,550,777 SK checks.
- geog walks (inputs whose BFS exceeds the node limit or 2^124 are skipped, so samples favour d <= 8): rank 5 6176,
  rank 4 (R=3) 2324, rank 6 3315, sparse rank-6 (trees/unicyclic/bicyclic, weights 1-3) 1834, rank 7 1351 inputs.

### What is needed next
1. A proof of G (or G''/SK) beyond d <= 2. Induction on d fails as stated: same-distance neighbours can have smaller M,
   so the hypothesis must separate away moves from square/pentagon moves; SK(1) ("away vertices span an acyclic
   subquiver") is the cleanest target - it generalises Warkentin Lemma 2.3(a) with the por replaced by the non-away set.
   Seven's admissible cuts (cited in Warkentin Rem 2.2) and the cluster-category description of Acyc as the slices of
   the transjective component (labelled by a permutation) are the natural tools.
2. "Abundant + mutation-acyclic => acyclic or fork" (would confine plateaus to quivers with an entry <= 1).
3. Extend Theorem K to two small edges / mutation-finite "small parts" (Warkentin semi-forks), and to classes with
   finite forkless parts.
4. A bound d(X) <= C(n)(M(X)+1) (data: linear along affine directions). With G it would bound the plateau search
   depth; the plateau size (2M+1)^{n(n-1)/2} is unchanged.
