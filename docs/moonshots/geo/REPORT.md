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
