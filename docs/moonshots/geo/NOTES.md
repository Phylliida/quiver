# GEO moonshot — notes (started 2026-11-12)

Tasks: (1) audit Theorem K, Lemma D1, Lemma WF of mh/REPORT.md against Ervin arXiv:2306.07502;
(2) prove G / G'' / SK in general or for a larger family, or find a counterexample; (3) test lemma candidates on ball data.

## Log
- read mh/REPORT.md, mh/NOTES.md.
- fetched Ervin 2306.07502 source to scratchpad/ervin_src (main.tex). Theorem numbering (shared equation counter per
  section) checked: Def 2.5 fork, L2.6-2.8 (= Warkentin 2.4, 2.5, 2.8), L2.15, Def 4.1 key, Cor 4.2, Def 4.5 pre-fork,
  L4.6 (=W Cor 6.2), L4.7, L4.10, L4.11, Cor 4.12 (UNNUMBERED in source? it is \begin{Cor} without label -> 4.12),
  L4.13, Def 4.14 wing, Cor 4.15, L4.16, L4.17, Def 4.18 tip, Cor 4.19, Cor 4.20, L4.21, L4.23, Cor 4.24, Cor 4.25,
  Def 5.1, Cor 5.3.
- AUDIT (in progress): Theorem K structure = "cactus": pre-forkless part (Lemma 4.21 subgraph, all non-acyclic members
  at d<=1 (wings, 4 extras) or d<=2 (tips)) + branches. Branch at pre-fork Q: core cycle (4-cycle q=0: Q,W,T,W';
  10-cycle q=1: Q,W,T,T~,W~,Q~,W~',T~',T',W') + recursive branches at each core node via mu_m (m != k,k'), each a
  pre-fork component (attached by its exit edge(s)) or fork tree (Lemma 2.8). d inside: core Q,Q~: d_Q; wings d_Q+1;
  tips d_Q+2 (tip-tip edge same distance). Closer moves: pre-fork exit mu_r; wing -> its pre-fork; tip -> its wing(s);
  fork -> mu_por. So G in a key class <=> four local inequalities. All four verified by hand (see REPORT).
  Notational slip in mh report: for q=1 the acyclic pair is R and R~' (Ervin's R~ is non-acyclic).
- D1 and WF re-proved independently: correct.
- checked Warkentin thesis (forks/lit/warkentin/thesis.txt) Lemma 2.3, 2.5 proof: "|q_ij| cannot decrease" is in the
  proof. Rem 2.2 cites Seven [Seva, Cor 1.5] admissible cuts.
- Observation (PROVED, standard): d(X) = exchange-graph distance from any seed over X to the set of seeds with acyclic
  B (paths in the labelled quiver graph lift); in cluster-category terms, distance from T to the slices.
  Also M(X) = max_{i<j} |<c_i,c_j>_0| for the c-vectors relative to ANY acyclic initial seed (ST Thm 7.2/NZ:
  one of chi(c_i,c_j), chi(c_j,c_i) is 0 in noncrossing order).
- Plan: code/ballinfo.cpp = ballg3 + dump (quiver, d, neighbour d's) for offline lemma testing in Python.
- out/s42.*.dump: ballinfo rank 4, all 401 seeds entries<=2, radius 5 exact (331,640 nodes with 1<=d<=4 checked).
  test1.py COMPUTED: SK1 0 fails; Mlower AWAY 0. |C|=1 for 92.6%. K pairwise adjacent often (96,596) so WF's
  hypothesis fails; "no closer c with Z-c acyclic" 9,708.
  NEW COMPUTED: "V - C(Z) acyclic" (every oriented cycle meets a closer vertex) fails at exactly 2,132 nodes, and these
  are exactly the nodes having an M-lowering same-distance move (insp1.py: 2132 = 2132 = both). Examples: d=3,
  (−2,−1,15,0,−8,−2): C={1}, S={2}, b_12=0 (square), mu_2 lowers 15->13 in the 3-cycle (15,2,1).
- COMPUTED (d2.py on s43 r3 = rank 4 entries<=3, 219,012 d=2 nodes; s51 r3 = rank 5 entries<=1, 652,140 d=2 nodes;
  s42 r5): at d=2 every M-lowering move is a CLOSER move. d2alg2/3.py (random acyclic A, Z = mu_j mu_k A):
  i notin {j,k} never lowers M (even unconditionally, and always keeps a max entry); i=k lowers M only if
  |b^A_jk| <= 1, and then mu_j mu_k Z is acyclic.
- LEMMA D2 (proof drafted, see REPORT): A acyclic, b=|A_jk|, Z = mu_j mu_k A.
  Structure (j in Out_A(k), WLOG by duality): Z-{j,k} has only forward arrows; Out_Z(k) = {j}; so Z-j acyclic and
  every oriented cycle contains j; 3-cycles of Z: j->p->x->j (p in P=In_W(j), x in R=Out_A(j)) with opposite edge
  >= both; j->p->k->j with p in P\I (opposite edge >= both), p in I (opposite >= both iff b>=2; for b=1 the edge
  p->k equals A_pj < W_pj = A_pj + a_p).
  (a) i notin {j,k}: mu_i keeps a max entry. (b) b>=2, or b=1 and j not sink/source of A: mu_k keeps a max entry
  (for b=1 the unprotected entry (j,p) is dominated by Z_px >= W_pj W_jx, x in R nonempty, which mu_k fixes).
  (c) b=0: mu_k Z = mu_j A; b=1 & j sink/source: mu_j mu_k Z = sigma_jk(mu_j A) acyclic (pentagon).
  => THEOREM G3: G holds for all X with d(X) <= 3; G'' holds at all nodes with d <= 2.
- [RESUMED 2026-11-12 by new agent after rate-limit cut] Plan: (a) re-derive + write Lemma D2 / Thm G3 carefully,
  verify on ball data (d<=3 nodes: G; d=2 nodes: G''); (b) finish audit write-up (K, D1, WF) vs Ervin source;
  (c) d=3 / d=4 structure experiments, isolate missing lemma.
- AUDIT re-done by resumed agent (Ervin source = forks/lit/2306.07502/main.tex, identical to scratchpad copy):
  numbering Def 4.1 key, 4.5 pre-fork, 4.6 (W Cor 6.2), 4.7 (W L3.8), 4.10, 4.11, 4.12 (unlabelled Cor: b>=a+2),
  4.13 (k sink/source), 4.14 wing, 4.15, 4.16, 4.17, 4.18 tip, 4.19, 4.20, 4.21 key subgraph, 4.23, 4.24, 4.25;
  5.1, 5.3 (key count 4(n-2) / 10(n-2)); 2.6/2.7/2.8 = W 2.4/2.5/2.8; 2.15 abundant acyclic. q=1 diagram of 4.21:
  acyclic = R (=mu_k K0) and R~' (=mu_k K~^(n-2)); non-acyclic extras P~, R~, R', P' each adjacent to a key. Warkentin
  thesis L2.5 proof text: "|q_ij| cannot decrease" (checked). All local inequalities of Thm K re-verified by hand.
  Lemma 4.21/Cor 5.3 assume n>=4; n=3 is covered by the rank-3 argument. BMR "Cor 5.3" number NOT checked (no source).
- D2 re-derived independently (see REPORT); also gives SK(1) at d<=2 (Z-j acyclic, or Z-{j,k} acyclic if b=0).
- NEXT: code/d3alg.py random A, w=(k,j,l), Z=mu_w A with d(Z)=3 exactly; for i with no max entry kept: d(mu_i Z)<=3?
- COMPUTED (code/d3alg.py, d3class.py; out/d3alg_*, d3class_*; ~1.4M quivers Z with d(Z)=3 exactly, ranks 4-6,
  weights up to 30): Z = mu_l mu_j mu_k A. Moves i != l that keep NO maximal entry occur only for
  (i=j, |Z_jl|<=1) or (i=k!=l, (|A_jk|,|Z_kl|) in {(0,0),(0,1),(1,0)}); never for fresh i, never for w=kjk.
  Each exception has d(mu_i Z)<=3 by commutation/pentagon (exact distances 2 or 3 observed). => "Lemma D3" (CONJ).
- COMPUTED (fresh.py, fresh2.py): for ANY reduced word w (len<=12), S=supp(w), Z=mu_w A, i notin S:
  (T1) Z|_{V-S} has only forward arrows (A's topological order) with Z_uv <= #paths_A(u->v);
  (T2) in every oriented 3-cycle through i the edge opposite i is not a strict maximum  => mu_i keeps a max entry.
  T1 PROVED via cluster category (Hom_C(P_u[1],P_v[1]) = Hom_A(P_u,P_v)); T2 = "strong fresh vertex" CONJ.
- NEXT: d4class.py: |w|=4, d(Z)=4, non-keep i: position/last occurrence + |b_{i,w_s}| before each later step.
- CONJ H (rank-2 explanation): w geodesic (d(mu_w A)=|w|), Z=mu_w A, i != w_last, mu_i keeps no max entry =>
  i in w and, t = last occurrence, profile (|b_{i,w_s}| just before step s, s>t) has entries <=1, at most one =1.
  PROVED: H => d(mu_i Z) <= |w| (commute across 0s, one pentagon (i,v,i)=sigma(v,i)) => G'' => G.  D1, D2 = H for |w|<=2.
  FALSE (hloc.py, out/hloc_first.txt): local version H_loc (every 'por' vertex of a strict-max 3-cycle satisfies the
  profile rule) - fails at geodesic d=3 with profile (1,1), e.g. A=[[0,3,1,3],[-3,0,1,3],[-1,-1,0,0],[-3,-3,0,0]],
  w=(1,2,0), triangle (0,2,1).  FALSE: H for non-geodesic words (e.g. A=[[0,1,0,0],[-1,0,2,1],[0,-2,0,1],[0,-1,-1,0]],
  w=(2,3,1), i=2, profile (1,1)).  So geodesicity is essential; no naive induction on words.
- PROVED (d3proofcheck.py on s42, out/d3proofcheck_s42.txt): G3 proof logic on all 87,478 d=3 nodes (92,626 closer
  pairs, 107,844 decompositions): case (a) 88,928, case (b) 18,916, case (c)/i=j never; keep never fails.
  d<=2: 167,802 (s42) + 840,684 (s43) away moves keep a max; SK(1) holds; every d=2 node has a decomposition.
- COMPUTED (hball.py; exact ball data s42, ALL geodesic words): strong H holds at d=3 (6 dumps, 62,120 nodes,
  60,590 non-keep moves: 59,932 closer, 658 same-distance, 0 away) and d=4 (see hball4_*).
- COMPUTED (d4class.py, out/d4class_*): H for random geodesic words L=4 (~290k Z) and L=5 (~54k Z), ranks 4-6.
- Reduction of T2 (PROVED): statement is over all words in S, so WLOG i is a source of A|_{S+i} (prepend source
  mutations inside S); then row_i(t) = r . C_t (r=row_i(0)>=0; separation formula, F-polys have constant term 1)
  (checked numerically: cvec.py 'frozen row = r.C' 0 fails).  For p,q in S, T2 then follows from
  CONJ CV: positive c-vector beta=c_p, negative c_q=-gamma, b_pq>0, s in supp(beta) cap supp(gamma) =>
  b_pq <= max(beta_s, gamma_s).  COMPUTED 0 fails on ~174k triples (cvec.py, n=3..5, |w|<=20).
- TOTALS: hball d=3: 87,478 nodes (all s42 d=3), 85,422 non-keep moves (84,510 closer, 912 same, 0 away), strong H 0
  fails; hball d=4: 168,350 nodes, 167,618 non-keep (166,398 closer, 1,220 same, 0 away), strong H 0 fails.
  d3class: 679,609 Z (d=3), 48,796 non-keep (46,540 at d 2, 2,256 at d 3), H 0 fails; d3alg 912,965 Z (G'' 0 fails).
  d4class: 288,779 Z (L=4) + 54,186 (L=5); 20,935 non-keep, none away; H 0 fails. Fresh moves 1,427,394 keep.
  s51 d3proofcheck: 1,056,060 nodes d<=2, 2,437,440 away moves keep, SK(1) holds.
  checked numerically: B_t = C_t^T B_0 C_t (83,581 entries) and one Euler pairing of |c_p|,|c_q| always 0.
- Writing REPORT now.

## REPORT
(GEO moonshot, resumed after a rate-limit cut, 2026-11-12. Labels: PROVED, COMPUTED, CONJECTURED, FALSE. Notation as
in mh/REPORT.md: Gamma = labelled mutation graph of a mutation-acyclic class, d = distance to its acyclic quivers,
M = max|b_ij|. "mu_i keeps a max of Z": some z_pq with |z_pq| = M(Z) has |(mu_i Z)_pq| >= M(Z). G'' = every away move
keeps a max. Code in geo/code, outputs in geo/out.)

### 1. Audit verdict: Theorem K, Lemma D1, Lemma WF are CORRECT (four small fixes)
Source: arXiv:2306.07502 main.tex (forks/lit/2306.07502; a fresh copy in the scratchpad is byte-identical). Numbers
recomputed from the shared counter: Def 4.1 key, Cor 4.2, Def 4.5 pre-fork, L4.6 (= Warkentin Cor 6.2), L4.7, L4.10,
L4.11, Cor 4.12 (unlabelled: b >= a+2), L4.13, Def 4.14 wing, Cor 4.15, L4.16, L4.17, Def 4.18 tip, Cor 4.19,
Cor 4.20, L4.21, L4.23, Cor 4.24, Cor 4.25, Def 5.1, Cor 5.3; L2.6/2.7/2.8 = Warkentin 2.4/2.5/2.8; L2.15. The
thesis proof of Warkentin L2.5 does say "|q_ij| cannot decrease" (with q~_ij > q_ik > q_ji in the cyclic case).
- Theorem K: all local inequalities re-derived by hand: exit mu_r at a pre-fork (entrywise <= by U2/U4 on Q-k,
  Q-k', with b_kk' fixed by Q^k_k' = empty); pre-fork mu_m and mu_k; wing mu_m and mu_k'; tip mu_m; forks. The
  structure used is what Ervin proves: pre-forkless part = the L4.21 subgraph; pre-fork components attached by
  their mu_r edge(s) (Cor 4.25); closer moves are return moves (property (2) in the proof of Cor 4.25).
  Fixes: (i) for q = 1 the acyclic pair in L4.21 is R = mu_k K^(0) and R~' = mu_k K~^(n-2); R~, R', P', P~ are the
  four non-acyclic extras (mh wrote "R, R~"). (ii) Cor 5.3 states n >= 4, and the L4.21 diagrams presuppose it; n = 3 needs mh's
  rank-3 argument. (iii) d(Q) = d(Q~) needs a line: if sigma Q in Gamma for some Q in Gamma, the relabelling sigma is an
  automorphism of Gamma preserving Acyc. (iv) The BMR08 corollary number was not checked (no source here); the
  statement (full subquivers of mutation-acyclic quivers are mutation-acyclic) is standard.
- D1 is WF with K = {k}. WF and "SK => G''" re-proved: correct.

### 2. Findings
F1 (PROVED) Lemma D2 and THEOREM G3: G holds at every X with d(X) <= 3, and G'' and SK(1) hold at every Z with
   d(Z) <= 2 (proof in section 3). The proof's case split was checked node by node on exact ball data (section 4).
F2 (PROVED, standard cluster-category input) Lemma T1. Let A be acyclic with topological order <, w any mutation
   sequence, S = supp(w), Z = mu_w A. For u < v outside S: 0 <= z_uv <= #paths u -> v in A. So Z - S is acyclic: the
   vertices a geodesic word never uses span an acyclic subquiver (a weak SK(1)). Also COMPUTED: fresh2, 0 failures.
F3 (PROVED) Shortcut lemma, and (CONJECTURED) CONJECTURE H. Let w = (w_1..w_L) be reduced with d(mu_w A) = L,
   Z = mu_w A, and i != w_L. If mu_i keeps no max of Z, then i occurs in w; and for t its last occurrence, the profile
   pi_s = |b_{i,w_s}| measured just before mutating w_s (t < s <= L) has all pi_s <= 1 and at most one pi_s = 1.
   Shortcut lemma: under this profile condition d(mu_i Z) <= L. Hence H => G'' => G => MH. For |w| <= 2, H is
   exactly D1 and D2(a),(b). "Lemma D3" := H for |w| = 3 would give G at d <= 4.
F4 (COMPUTED, 0 counterexamples to H) Exact rank-4 balls (all 401 acyclic seeds with entries <= 2, radius 5), using
   EVERY geodesic word: all 87,478 nodes at d = 3 and all 168,350 at d = 4. Their 85,422 + 167,618 non-keep moves
   are 84,510 + 166,398 closer and 912 + 1,220 same-distance, never away. Random acyclic A (ranks 4-6, weights up to
   30), random geodesic words with exact d(Z) = L: L = 3, 679,609 Z; L = 4, 288,779; L = 5, 54,186. At d = 3 the data
   pin the exceptions down exactly: i = w_2 with |z_{w2 w3}| <= 1, or i = w_1 != w_3 with profile
   (0,0), (0,1) or (1,0). There are never exceptions for fresh i or for w = kjk.
F5 (CONJECTURED) Strong fresh-vertex conjecture SFV: for every reduced word w (geodesic or not) and i notin supp(w),
   no oriented 3-cycle through i has the edge opposite i as its strict maximum. SFV implies the fresh case of H.
   Reduction (PROVED): SFV quantifies over all words in S, so we may assume i is a source of A|_{S+i} (prepend
   source mutations inside S). Then i's row at every seed is r.C_t, where r = row of i in A (>= 0): the separation
   formula, with F-polynomials having constant term 1. For triangles with p, q in S, SFV then follows from
   CONJECTURE CV: if c_p > 0 > c_q (c-vectors relative to A|_S) and b_pq > 0, then b_pq <= max((c_p)_s, |(c_q)_s|)
   for every s in both supports. Since B_t = C_t^T B_0 C_t and one Euler pairing of |c_p|, |c_q| vanishes, b_pq is
   +-dim Hom or +-dim Ext^1 of the exceptional pair with dimension vectors |c_p|, |c_q|.
   COMPUTED: SFV, 0 failures (fresh2: 30,000 random words of length <= 12, ranks 5-6; 1,427,394 fresh moves in the
   d3/d4 runs; 61,750 cycles through a frozen source); CV, 0 failures on 173,679 triples (ranks 3-5, |w| <= 20).
   Both identities used above were checked numerically.
F6 (FALSE) (a) The local form of H (every vertex opposite a strict maximum in some oriented 3-cycle satisfies the
   profile rule) fails at geodesic d = 3 with profile (1,1): A = [[0,3,1,3],[-3,0,1,3],[-1,-1,0,0],[-3,-3,0,0]],
   w = (1,2,0), triangle (0,2,1). Some other max survives there. (b) H fails for non-geodesic words, e.g.
   A = [[0,1,0,0],[-1,0,2,1],[0,-2,0,1],[0,-1,-1,0]], w = (2,3,1), i = 2, profile (1,1). So any proof of H must use
   d(Z) = |w|; a naive induction on words cannot work.
F7 Bound d(X) <= C(n)(M(X)+1): open; data (mh: worst rank-4 box case d = M+2) supports it (CONJECTURED).
   PROVED: (a) MH => d(X) < (2M(X)+1)^{n(n-1)/2} (path inside the sublevel set). (b) Forks reduce to their
   non-fork root at cost linear in W (forks report U3). (c) C(n) must grow with n: type A_n quivers have M <= 1, and
   oriented 3-cycles are the internal triangles of the triangulation; a flip changes only two triangles, and a
   triangulation of an (n+3)-gon with e ears has e-2 internal triangles, and e = floor((n+3)/2) is attained (cut
   alternate ears). Hence some type A_n quiver has d >= floor((n-1)/2)/2, so C(n) >= (n-3)/8.

### 3. Proofs
Fact (K). mu_i changes |z_pq| only for p, q != i, and lowers it only if {p,q,i} is an oriented 3-cycle. So mu_i keeps
a max if every max entry it attacks is dominated by an unattacked entry (for example one in row i).
LEMMA D2. A acyclic, j != k, b = |a_jk|, W = mu_k A, Z = mu_j W. (a) Every mu_i with i notin {j,k} keeps a max of Z.
(b) mu_k keeps a max of Z if b >= 2, or if b = 1 and j is neither a sink nor a source of A. (c) If b = 0 then
mu_k Z = mu_j A. If b = 1 and j is a sink or source of A, then mu_j mu_k Z = sigma_jk(mu_j A) is acyclic.
Proof. b = 0: Z = mu_k mu_j A = mu_K A with K = {j,k} independent. This is an instance of WF, giving (a); (c) is
commutation. b >= 1: by duality (B -> -B), assume k -> j. Fix a topological order of A and set I = In_A(k),
O = Out_A(k) (j in O), R = Out_A(j), P = (In_A(j) - k) u I.
(i) W reverses the arrows at k and sets w_uv = a_uv + a_uk a_kv for u in I, v in O; W - k has forward arrows only.
(ii) In_W(j) = P, since w_pj = a_pj + b a_pk > 0 for p in I. Out_W(j) = {k} u R, with w_jk = b and w_jx = a_jx.
   Hence Out_Z(j) = P and In_Z(j) = {k} u R.
(iii) Z - {j,k} is forward: the new entries are z_px = w_px + w_pj a_jx with p < j < x.
(iv) Out_Z(k) = {j}. For y != j: if y in P - I then z_yk = w_yk + b a_yj > 0; if y in I then
   z_yk = b a_yj + (b^2-1) a_yk >= 0; if y notin P then z_yk = w_yk >= 0. So Z - j is acyclic and every oriented
   cycle of Z passes through j.
(v) The oriented 3-cycles are of two kinds. Kind (j,p,x), with j->p->x->j, p in P, x in R: here
   z_px >= w_pj a_jx >= max(z_jp, z_xj). Kind (j,p,k), with p in P and z_pk > 0. If p notin I or b >= 2, then
   z_pk >= max(z_jp, b): for p in I, z_pk - w_pj = (b-1)a_pj + (b^2-b-1)a_pk >= 0 and z_pk >= b^2 - 1 >= b. Call these
   triangles good: the edge opposite j is weakly largest. The bad case is p in I and b = 1. Then z_pk = a_pj
   < z_jp = a_pj + a_pk, and z_jk = 1 < 2 <= z_jp.
(a) i notin {j,k}. A max entry e attacked by mu_i lies in a 3-cycle with i. That cycle contains j, so j is in e. If
   the triangle is good, the edge opposite j is in row i and is maximal. If it is bad, then i = p and e = jk, which
   has weight 1 < z_jp, so e is not a max.
(b) i = k. The attacked entries are jp from triangles (j,p,k). A good triangle is dominated by z_pk in row k. In the
   bad case (p in I, b = 1): k -> j, so j is not a source; by hypothesis j is not a sink, so pick x in R. Then z_px >= w_pj a_jx >= z_jp, and mu_k does not
   attack px, because a cycle through k contains j.
(c) Pentagon (Ervin Rmk 2.4, citing Lee): applying k,j,k,j,k to A gives sigma_jk A; hence applying k,j,k,j gives
   sigma_jk(mu_j A). QED
THEOREM G3. Let d(X) = 3 and Y = mu_i X with d(Y) = 2. Pick j with d(mu_j Y) = 1 and k with A = mu_k mu_j Y acyclic,
so Y = mu_j mu_k A. Then i != j. If i notin {j,k}, use D2(a). If i = k, both cases of D2(c) would give d(X) <= 1
(X = mu_j A, or mu_j X acyclic), so the hypothesis of D2(b) holds. Either way a max of Y survives in X. Together with E0 (d = 1) and D1 (d = 2) this proves G at d <= 3; the
same argument gives G'' at d(Y) <= 2. SK(1) at d = 2 follows from (iv): for b >= 1 the away set is inside V - j;
for b = 0 it is inside V - {j,k}, and Z - {j,k} is forward. QED
LEMMA T1. By BMRRT and BMR08, the seeds mu_w A correspond to cluster-tilting objects T_w in the cluster category of
kA, with T_0 = (+)_v P_v[1]. Mutation at x replaces only the x-th summand, and the quiver of mu_w A is that of
End(T_w), with one uniform orientation convention. For u notin S, T_w still contains P_u[1], and
Hom_C(P_u[1], P_v[1]) = Hom(P_u, P_v) + Ext^1(P_u, tau^-1 P_v) = Hom(P_u, P_v), whose dimension is the number of
paths in A between u and v, in one fixed direction. So arrows between u and v in End(T_w) all point the way they do
at T_0, i.e. along <, and there are at most that many of them (irreducible maps <= dim Hom). QED
SHORTCUT LEMMA. Write w = u.i.v, with v = (v_1..v_m) avoiding i, and let Y_s be mu_u A mutated at v_1,...,v_s in
turn. If pi_1 = ... = pi_r = 0, induction on r shows: mutating mu_u A at i, v_1, ..., v_r gives mu_i Y_r. Each step
uses that row i only flips sign under mu_i, so b_{i,v_s}(Y_{s-1}) = 0, and that mutations at non-adjacent vertices
commute. If all pi = 0, then mu_i Z = Y_m has length L-1. If only pi_s0 = 1,
commute the first i rightwards up to v_s0 and the final i leftwards past v_m..v_{s0+1}; then the pentagon
(i,v,i) = sigma_iv(v,i) gives mu_i Z = sigma(mu_{w''} A) with |w''| = L, and d(sigma Q) = d(Q) as in fix (iii). QED

### 4. Experiments (code/, out/; at most 8 processes, all with timeouts)
- d3proofcheck.py on exact balls: rank 4 entries <= 2 radius 5 (s42). All 87,478 d = 3 nodes, 92,626 closer pairs,
  107,844 decompositions: case (a) 88,928 times, case (b) 18,916, case (c) and i = j never; a max kept every time.
  At d <= 2, away moves keeping a max: 167,802 (s42) + 840,684 (rank 4 entries <= 3, s43) + 2,437,440 (rank 5
  entries <= 1, s51). SK(1) never fails, and every d = 2 node has a decomposition.
- d2verify.py: D2 structure claims (iv) and (a)-(c) on 330,000 random cases (n = 4 weights <= 6; n = 6 weights <= 3), 0 failures.
- hball.py (strong H, all geodesic words, d = 3, 4), d3alg.py, d3class.py, d4class.py (random geodesic words), hloc.py (F6),
  fresh.py and fresh2.py (T1, SFV), cvec.py (CV, frozen-row linearity), depthstat.py.

### 5. What is needed next
1. Prove H. The first target is D3, which gives G at d <= 4. Section 2 F4 lists exactly which moves need handling.
   A D2-style analysis of mu_l applied to the D2 normal form (Out(k) = {j}, Z - {j,k} forward, 3-cycles through j)
   seems feasible but long; the b = 0 branch is "mu_l mu_K A with K independent".
2. SFV, the fresh half of H, for all d. A promising route is CV, a statement about exceptional pairs. T1 shows the
   fixed summands P_u[1] control fresh vertices.
3. H fails for non-geodesic words, so an inductive proof needs an invariant that encodes geodesicity.
4. The bound d <= C(n)(M+1) remains open; with G or MH only the polynomial bound F7(a) is available.
