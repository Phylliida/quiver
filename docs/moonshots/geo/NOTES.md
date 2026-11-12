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
