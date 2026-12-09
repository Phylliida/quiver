# FPDEC journal

## Goal
Lean (dir `lean/QuiverMutation/FPSTDec/`, docs `docs/formalization-survey/fpdec/`), std axioms, unconditional:
for Lissajous/wiring divide quivers `D, D'` of `x^a+y^b`, `x^{a'}+y^{b'}` (`FPSTConj.QHDivide`):
`QEquiv D.quiver D'.quiver ↔ {a,b} = {a',b'}` (+ degenerate cases), plus a computable decider.
(⇐ same {a,b}) is done: `FPSTConj.qh_qequiv`. (⇒) DONE by FPDEC2: `FPSTDec.qh_classify` (see HANDOFF).

## Current state (2026-12-08)
- Read COMMON, DECIDABILITY-NOTE, FPCONJ2 journal, Wiring.lean, Casals §3.5 (canonically graded) + §4 (Thm 4.1,
  Lemma 4.7 = prop:P, Prop gauge-unique, Prop straighten).
- ASSESSMENT: step (1) is research-level (see BLUEPRINT §1). Message to coordinator sent (2026-12-08).
- Meanwhile: steps (2)/(3) as standalone unconditional results (graded version of the decision).

## NEW PRIORITY (coordinator, 2026-12-08, later): step (1) SOLVED elementarily by external prover.
Read docs/prover-prompts-2026-12-08/P1-RESPONSE.md, P1-SEPARATION.md, checks/p1_check.py. Invariant o(B) =
order of a loop whose tropical map is -I on the positive orthant mod loops that are I on it; mutation-invariant
via sign-coherence (SignCoh.rootSC_of_isSkew). o(F_{a,b}) = 2(a+b)/g (b>=3), a+2 (b=2). Goal: formalize Theorem S
(tropical maps, conjugation lemma, invariance of o, square-grid mutation sequence, stage computations, order
formula, recovery lemma), then ungraded iff `QEquiv <-> ({a,b}={a',b'} or (a-1)(b-1)=0=(a'-1)(b'-1))` + decider.
GRADED WORK PARKED: LissArith.lean retired to lean/old/FPSTDec/ (grid_arith: 20 omega failures left after
relative-position split; identity verified numerically, scripts/grid_arith_check.py). LissGrid/DivideE/GQE*
compile but liss det (E = kronE) not yet assembled.

## Theorem S progress (plan: docs/formalization-survey/fpdec/THEOREM-S-PLAN.md; full proof P1-PROOF.md)
- DONE FPSTDec/Trop.lean: trop, tropSeq (+append, reverse, fix, neg, relabel), tropSeq_linear (C^T x on P),
  emat, mutate_C_eq_mul', det_seedOf_C = (-1)^|ks|.
- DONE Loops.lean: NN, PathMap B B' φ ε, matP, refl/mu/relabel_to/comp/inv/neg/linear/matP_apply/row_sc/det.
- DONE Order.lean: SigP σ g, conj_mu (conjugation lemma), conj_seq, conj_path, HasOrd B k, PathMap.iterate,
  iff_of_negLoops, HasOrd.unique, HasOrd.of_pathMap, HasOrd.of_mutEquiv (std axioms checked).
- DONE ChainE.lean: chainE (element at position, odd-even transposition sort), zero/a/bounds/swap/stay/lt.
- DONE GridDyn.lean: GV, InBox, fh, bat p q c hs, fwd p q c0 G m, Zr, **fwd_formula** (row decoupling),
  **fwd_end** (after p+1 batches G ↦ -G∘R_i on box), **fwd_neg** (negative coordinate, strictly pos G).
- DONE GridSym.lean: tr, bat_transpose, bwd (classes 1,2,.., hs=false), bwd_eq, **bwd_end** (-R_j),
  bwd_neg, Ri, Rj, **bat_Ri/bat_Rj** (class shift p+1 / q+1).
- DONE Batch.lean: batchMap, **tropSeq_batch** (non-adjacent nodup list = simultaneous update).
- ALL headline lemmas: std axioms (CheckAxioms.lean). FPSTDec total ~2800 lines.

## REMAINING for Theorem S (precise, for a successor)
1. GridQuiver.lean: box ≃ Fin (p*q) (finProdFinEquiv, (i,j) ↦ (i+1,j+1)), toG/ofG; B0 : Mat (p*q):
   horizontal (i,j)-(i±1,j): +1 from the vertex with i+j even; vertical (i,j)-(i,j±1): +1 from i+j odd.
   B_t = (-1)^t•B0; cls t = nodup list of parity-t vertices (non-adjacent). Stage lemma via tropSeq_batch:
   tropSeq B_t (cls t) x = ofG (bat p q t true (toG x)); backward: tropSeq B0 (cls 1) = bat 1 false.
   mutateSeq (cls t) B_t = -B_t (the two class corners of each square cancel the diagonal; both corners
   always in the box). relabel R_i B0 = (-1)^(p+1) B0, R_j similarly.
2. Order: f = R_i ∘ M_{0,a} (PathMap B0 B0, π = R_i), SigP (-1) f by fwd_end; f^k = R_i^k M_{0,ka}
   (bat_Ri); M_{0,a} = R M_{0,-b} on P (fwd_end, bwd_end); M_{0,n} = R on P (needs
   bat c true ∘ bat c false = id on box-supported G, from trop_trop via stage lemma, and bat_Ri∘bat_Rj
   shift by n); 0<r<n ⇒ negative coordinate (fwd_neg; bwd_neg with M_{0,n-t} = R M_{0,-t}); arithmetic
   ⇒ HasOrd B0 (2(a+b)/g for b ≥ 3; a+2 for b = 2) (P1-PROOF §3 last paragraph).
3. Rank: FPST.rankQ B0 = μ - g + 1 (P1-PROOF §4: B0 = D·(H⊗I - I⊗H'); kernel of X ↦ HX - XH' has dim
   deg gcd(Q_a,Q_b) = g-1; alternative: diagonalize H over ℂ with eigenvectors v_i = ζ^{ki} - ζ^{-ki},
   ζ primitive 2a-th root, reuse exists_diag/Kronecker tricks of KronDet.lean).
4. Fence F_{a,b} = FQ(σL(alt b 0 (2a))) explicit (P1-PROOF §2), orientation family + source/sink flip
   batches + parity mutation ⇒ QEquiv F_{a,b} B0(a,b); B0(a,b) ≅ -B0(b,a) = μ_cls B0(b,a).
5. Divide quivers ~ F_{a,b}: FPSTConj.quiver_qequiv_beta, liss_beta_qequiv (+ qh_qequiv).
6. Recovery lemma (P1-PROOF §4 last paragraph) and assembly; decider = decidable_of_iff.
OPEN GOAL (correct statement): for a,b,a',b' ≥ 1, D ∈ QHDivide a b, D' ∈ QHDivide a' b':
  QEquiv D.quiver D'.quiver ↔ ({a,b} = {a',b'} ∨ (a-1)(b-1) = 0 ∧ (a'-1)(b'-1) = 0).

## FPDEC2 (successor, started 2026-12-08)
HANDOFF (2026-12-08, FPDEC2 FINISHED): goal complete. Headline `QuiverMutation.FPSTDec.qh_classify`
(Classify.lean): for a,b,a',b' >= 1, QHDivide a b D, QHDivide a' b' D':
QEquiv D.quiver D'.quiver <-> ((a=a' ∧ b=b') ∨ (a=b' ∧ b=a')) ∨ ((a-1)(b-1)=0 ∧ (a'-1)(b'-1)=0);
decider `qhDec` + `qhDec_correct`. All std axioms (CheckAxioms.lean). Build:
`lake build QuiverMutation.FPSTDec.CheckAxioms`. Scratch files retired to lean/old/FPSTDec/scratch/.
Files written by FPDEC2 are listed under "FPDEC2 files".
### FPDEC2 plan (decided after reading P1-PROOF)
(1) GridQuiver.lean: crd : Fin (p*q) -> box (finProdFinEquiv, +1), ofBox, toG/ofG, gB c u v (parity-c vertices
    horizontal sources), gridBs c, cls c (filter finRange by parity), mutateSeq_filter/tropSeq_filter (batch formulas
    for a non-adjacent predicate), stage lemmas tropSeq (gridBs c) (cls c) = ofG o bat c true o toG,
    mutateSeq (cls c) (gridBs c) = gridBs (c+1), relabel piRi (gridBs c) = gridBs (c+p+1) (and Rj).
(2) GridOrder.lean: run c0 hs G m (general batch runs; fwd = run c0 true, bwd = run 1 false), run_add, run_neg,
    run_Ri/run_Rj (shift), run_mod2, run_undo (bat c false o bat c true = id), M_{0,n} = G o Rj o Ri on P,
    iterate formula fG^[k] G = run 0 true G (k a) o Ri^[k], negative coordinate for 0<r<n, cond k criterion,
    number theory => HasOrd B0 (ord a b), ord a b = b+2 (a=2), a+2 (b=2), 2(a+b)/g else.
(3) Rank: nullity of the wave operator = g-1 via d'Alembert: u(i,j) = F(i+j) - F(i-j), F even, 2g-periodic,
    F(0)=F(1)=0 (injections both ways with Fin (g-1) -> Q).
(4) Fence: positions of (P0P1)^a: pos(k,l) = k(b-1) + [l odd]E + (l-1)/2, E = (b-1)/2; faces (k,l), k in [1,a-1].
    Rule quiver RQ(s) with horizontal orientation s; source flips only: for m = M downto 1, flip 1,2,..,2m
    (each is a source flip when the prefix is all +) takes forward -> bipartite; then parity mutation -> B0.
(5) QEquiv bridge (QEquiv on Fin n, Fin n' => n = n' and MutEquiv), recovery arithmetic, iff + decider.

### FPDEC2 files (lake build OK, std axioms)
- GridQuiver.lean (~370 l): mutateSeq_batch, flt/sum_flt, crd/ofBox/toG/ofG/sum_crd_ite, HN/VN/gB/gridBs/Par/cls,
  **trop_stage**, **mut_stage**, gB_Ri, RiP, **relabel_Ri**.
- GridOrder.lean (~540 l): run (general batch runs), run_add/neg/congr/undo/tr, run_fwd_end/run_bwd_end (any c0),
  run_Ri/Rj/Ri_iter, **run_n** (M_{0,n} = R on P), run_ln, **run_neg_coord**, Tm/boxmap, stages, floop
  (= R_i M_{0,a}), floop_pathMap, floop_neg, **sigP_one_iff** (f^k = id on P <-> condAB), condAB_iff
  (<-> ordAB | k), **hasOrd_grid : HasOrd (gridBs p q 0) (ordAB (p+1) (q+1))** (1<=p,q, 2<=pq).
  ordAB a b = b+2 (a=2), a+2 (b=2), 2*((a+b)/gcd a b) else.
STEP (2) DONE 2026-12-08. NEXT: (4) fence -> grid, then (3) rank, (5) assembly.
- RuleQuiver.lean (~300 l): hv/vv/dd/rq, RQ, IsSrc/IsSnk/flipO, rq_src_row/rq_snk_row, batch1 (Q1, al), batch2
  (al2, fin2), **flip_mutEquiv** (source flip = MutEquiv RQ o ~ RQ (flipO o x)).
- RuleSeq.lean (~200 l): bipO, Ofam, stage_seq/all_seq, fwd_bip, cp/batchP (parity batch -> gridBs 0),
  **rq_fwd_grid : MutEquiv (RQ p q (fun _ => 1)) (gridBs p q 0)**.
  NOTE tactic pattern for big case splits: `split_ifs <;> (try simp only [false_and, and_false, and_true, true_and,
  not_false_eq_true, not_true_eq_false, false_or, or_false] at *) <;> omega` (split_ifs leaves `False ∧ False`,
  `¬(c ∧ True)` which omega ignores). Pre-instantiate o-facts as implications before split_ifs.
- FenceGrid.lean (~370 l): lev/idx, P0_eq/P1_eq, alt_getD, toW_fw (letter of (P0P1)^a at x = lev m (x%m)),
  pos_lt/le/eq (lex), W_pos, prv_pos, hasPrev_pos, face_ge, hor_val, adjT_core, fq_arith, fq_core, fe (Face ~
  Fin ((a-1)(b-1))), **fence_eq_rq**, **fence_grid : QEquiv (FQ (fw a b)) (gridBs (a-1) (b-1) 0)** (b >= 2).
STEP (3) design (2026-12-08, replaces d'Alembert): Rank.lean. Hq q = path adjacency on Fin q (over Q),
  Pm q 0 = 0, Pm q 1 = 1, Pm q (i+2) = Hq * Pm q (i+1) - Pm q i (strip propagation = Chebyshev).
  (R3) column 0 of Pm (k+1) = e_k (k<q) => Pm q (q+1) = 0 (via Pm commute); Pm (q+1+i) = Pm i * (-Pm q);
  Pm q injective (downward propagation) => rank Pm (q+1+i) = rank Pm i (rank_mul_eq_left_of_isUnit_det).
  (R1) ker(grid p q over Q) ≃ ker(Pm q (p+1)) via first row / propagation (rowv x i = Pm i *ᵥ rowv x 1).
  (R2) transpose: gridBs q p 0 = -(gridBs p q 0).submatrix tau tau => equal rank.
  (R4) nP a b := (b-1) - rank Pm (b-1) a: symmetric (R1+R2), nP a b = nP (a-b) b, nP b b = b-1 => gcd-1.
- Rank.lean (~420 l): Hq, Pm (strip propagation), Pm_comm, Pm_col0, **Pm_top** (Cayley-Hamilton for the path),
  Pm_shift, Pm_ker/Pm_inj, rank_Pm_shift; BQ, toGQ, rowv, BQ_mulVec(_row), Hq_rowv, ker_rows, xOf, kerEquiv
  (ker grid ≃ ker Pm q (p+1)), rank_BQ; tau, gridBs_tr, rank_BQ_swap; fN, fN_swap/shift/self, fN_gcd;
  **rankQ_grid : FPST.rankQ (gridBs p q 0) = p*q + 1 - gcd (p+1) (q+1)**.
STEP (3) DONE 2026-12-08.
- Recovery.lean (~125 l): ordAB_gen/two_left/two_right, pair_of_sum_prod, mixed_impossible, **recovery**.
- Classify.lean (~140 l): qequiv_inv, qequiv_of_empty, divide_fence, card_face, card_V, **divide_grid**,
  **grid_swap**, **qh_classify**, qhDec, **qhDec_correct**.
STEP (5) DONE 2026-12-08. ALL DONE. (Rank.lean's grid function renamed gvQ: `toGQ` clashed with GQE.lean.)
(5) plan: Classify.lean: qequiv_inv (QEquiv on Fin n, Fin n' => n = n', rankQ equal, HasOrd transfer, via subst),
  recovery (pure arithmetic; cases general/mixed/both-2 as P1-PROOF §4), divide_fence/divide_grid/card_V, empty case
  (card 0 => QEquiv), swap (gridBs q p 0 = (gridBs p q 1).submatrix tau tau, mut_stage), main iff qh_classify,
  decider qhDec + qhDec_correct.
STEP (4) DONE 2026-12-08. (5) assembly notes:
  D.quiver ~ FQ (fw a b): qh_to_liss0 ha hD, (liss a b 0).quiver_qequiv_beta (liss_valid a b 0),
  liss_beta_qequiv a b 0 ha.
STEP (4) design (2026-12-08): RuleQuiver.lean: hv o a b (o : N -> Z, o e = 1 means e -> e+1), vv (odd->even),
  dd h v, rq o u v = [row] hv + [col] vv + dd(hv,vv); RQ p q o. Source flip at x = batch c1 (col x, even levels)
  giving Q1 (q1 = -rq on batch, else rq + al(u,v) - al(v,u)), then batch c2 (col x, odd levels) giving
  RQ (flipO o x). Orientation family O m j e = if e<j then 1 elif e=j then -1 elif e<=2m then 1 else bipO e;
  flip at j+1 maps O m j -> O m (j+1); O m (2m) = O (m-1) 0 on edges >= 1; M = p/2. Then parity batch
  (i odd, j even) on RQ bipO gives gridBs 0. Fence: FenceGrid.lean, w x = lev m (x % m), m = b-1.

## Plan (graded, PARKED)
COORDINATOR DECISION (2026-12-08): do NOT pursue (1) (sent to external prover). Do:
(2) det E_{d_D}(t) = (t^L-1)^d(t-1)/((t^a-1)(t^b-1)) for all Lissajous and wiring divides;
(3) Lemma B + computable extraction; (4) complete GRADED decision theorem, both directions (graded lifts of
FPCONJ2 braid/Markov chains, balanced); docstrings must say "graded mutation"; cheap ungraded NO-certificates
(mu, gcd via rank); record ungraded target (with (a-1)(b-1)=0 case) as OPEN goal in notes.

Math for (2) (worked out 2026-12-08):
- For ANY divide quiver, d_D = descent grading of a block order (minus regions) < nodes < (plus regions)
  (arrows only P->M (deg 1), M->N, N->P (deg 0)). So E = U^T - tU, U = I - (B restricted to i<j in that order).
- Liss(a,b,c) quiver = grid: squares (l,j), l in [1,b-1] (level), j in [0,a-2] (column); node iff j = l+c+1 mod 2;
  region sign + iff l even; edges: horiz/vert node-region, diagonal region-region; node->(+)->(-)->node.
  (events at level l sit at extended columns J in [-1,a-1], J = l+c+1 mod 2; region = middle column.)
- Grid = tensor: B = X^T - X, X = U_a (x) U_b, U_n = I - (adjacency from sources to sinks) of bipartite path;
  rows: sources = odd l; columns: sources = j = c+1 mod 2. Block order (S,S)<(S,T),(T,S)<(T,T) is a linear
  extension of supp(X), so E_{d_D} = X^T - tX.
- det(X^T - tX): left-multiply block rows by U_b^{-T}: blocks are polynomials in G = U_b^{-T}U_b (commute);
  formal det = continuant q_{a-1}(tG), q_k(x) = sum_{i<=k} (-x)^i = (1-(-x)^{k+1})/(1+x);
  det(I - sG) = q_{b-1}(s). Roots of unity: det q_{a-1}(tG) = prod_k (1-t^b z^{-kb})/(1-t z^{-k}) = Delta_{a,b}.
- Liss(a,b,c) ~ Liss(b,a,c') by Kronecker swap (needed for {a,b}={b,a} in (4) (<=)).
- Wiring det: via graded equivalence with Lissajous (graded lift of wiring_qequiv) + GradedEquiv.invariance.

Graded lifting design (numerically verified, scripts/explore1.py: 2382 square + 2276 braid moves OK):
- LEVEL GRADING: for a quiver with level function lam (arrows join levels differing <= 1), d_lam(x->y) =
  [lam y < lam x]. Fence quivers FQ w: lam = lvl of the face's right letter; for sigma-words d_lam = Casals'
  lex-descent grading d_G exactly. Divide d_D = [lam x even and lam y odd] is gauge-equivalent to d_lam via
  level gauge (any phi(l,l')=..., phi(l,l)=0, phi(l,l+1)+phi(l+1,l)=1 works). phi_qequiv's relabel
  (node x -> 2x+1, region e -> 2e) preserves levels.
- Relabel moves preserving levels (tsw, last/first, emb, congr, delete) preserve d_lam exactly.
- GENERAL MUTATION LEMMA (to prove): B simply-laced (entries in {-1,0,1}), B' = mu_k B simply-laced,
  lam-adjacent / lam'-adjacent (lam' = lam off k), and
  (H3) for i->k->j: lam i = lam j -> (B j i = 1 <-> lam i != lam k);
  (H4) if lam' k = lam k: (in-nbrs at level lam k and out-nbrs at lam k +-1) or (in at +-1, out at lam k).
  Then left graded mutation of d_lam at k is balanced, and after gauge c*delta_k equals d_lam' on B'
  (c = 0 if lam'k = lamk+1; c = 1 if lam'k = lamk-1; if equal: c = 1 in first H4 case, 0 in second).
  Braid (fq_colK): in = {p, x: prv x = p+1}, out = {p+1, x: prv x = p+2}; H3: E,A same level i no arrow;
  D=p+1 -> C consecutive at level j (sigma) arrow D->C. Square: c by sig pattern.
- Then copy higher-level proofs (Words push/bww/cyclic, Lissajous revBlocks/rotate, BraidMonoid,
  Braid list, Wiring) with graded primitives. Delta.lean / alt_braidEq are pure BraidEq (reuse as is).

PHASES: 1 Lemma B (exponent uniqueness: prod(1-t^m) over multisets M = M' ; then case analysis
d{L}+{a',b'} = d'{L'}+{a,b} => equal). 2 tensor det (Kronecker evaluation hom M_p(Z[s]) -> M_pq; elementary
ops reduce path pencil U^T - sU to diag(1,..,1,f_p(s)), f_p(s) = sum_{i<=p} (-s)^i; roots of unity in C).
3 grid identification of liss quiver. 4 graded framework + (=>) for Lissajous. 5 graded lifting (wiring,
liss 0~1). 6 assemble iff, decider, mu certificate.

## Done files (lake build OK, std axioms)
- FPSTDec/LemmaB.lean: oneSub, oneSub_inj (exponent uniqueness), IsBrieskorn a b P
  (P*(1-X^a)(1-X^b) = (1-X^lcm)^gcd (1-X) in Z[X]), exps_eq, **lemmaB** (a,b,a',b' >= 2).
- FPSTDec/PathDet.lean: Src, pathN, pathU (=1-N, N^2=0), pe, pencil n eps s = U^T - sU, fp n s = sum (-s)^i,
  **det_pencil**.
- FPSTDec/KronDet.lean: exists_diag (distinct eigenvalues => H Q = Q diag), det_one_sub_kron.
- FPSTDec/Brieskorn.lean: matU/matN/matH S n eps, kronX S p q eps eps' = U_p (x) U_q,
  kronE S p q eps eps' t = X^T - t X, **isBrieskorn_kronE** : IsBrieskorn (p+1) (q+1) (kronE Z[X] .. X).det.
- FPSTDec/CheckAxioms.lean (scratch).
- FPSTDec/GQE.lean: GEquiv (EqvGen of FPST.GradedStep), GEquiv.det_euler, toGQ B hB d e (Tang.GIsSkew),
  GQE B d B' d' (index types may differ), refl/symm/trans, det_euler, of_iso, of_gauge, of_deg_eq.
- FPSTDec/GQEMut.lean: ldeg lam x y = [lam y < lam x], SL, LAdj, **GQE.of_mut_level** (H3/H4 as in plan).
- FPSTDec/LissEvents.lean: colL, off, col, liss_events/N/lvl, lvl_bounds, node_iff, lex_of_lt, exists_pos.
- FPSTDec/DivideE.lean: Div.lv/IsReg/dD (Casals grading)/blk, quiver_skew, quiver_SL, arrow_blk, dD_eq_blk,
  dD_eq_level, canonGQ D e := toGQ D.quiver _ (Div.dD D) e, Div.XD, **euler_canonGQ** (E = XD^T - t XD),
  gqe_dD_ldeg (needs LAdj D.quiver lv).
- FPSTDec/LissGrid.lean: pos_inj, lt_iff_lex, hasPrev_iff, prv_coords, gx, gl, gmap, gridEquiv (ofBijective).
NEXT: LissE.lean: NR/RR in coords, quiver_coords (gq), grid_arith (XD = Xt), det = toLaurent det kronE.
OLD NOTE: Phase 3 LissEvents.lean (col/off/E1-E4 for liss event word), LissGrid.lean (D.V ≃ Fin(a-1) x Fin(b-1),
  D.quiver = Xt^T - Xt (tensor), E(canon) = kronE). Grid: blk(x)=0 region odd lvl (S,S), 1 node, 2 region even.
  Column parity eps = c+1, rows eps' = 0 (row index i = lvl-1).

## Log
- 2026-12-08: journal created. Key facts: `FPST.GradedEquiv` (Graded.lean:419) = ReflTransGen of graded
  mutation steps with arbitrary balanced cancellation (`CancelsTo`), gauge, relabel; `GradedEquiv.invariance`
  gives det/coker of `gEuler`. Casals' route needs CasalsGao Prop 3.7/3.11 (non-degeneracy of plabic-fence QP),
  Ladkani Thm 4.6, CasalsGao Lemma 3.13, graded straightening (Gm-torsors). None in the library; QP library has
  DWZ splitting/mutation/involutivity but no non-degeneracy or rigidity.
- Why no ungraded invariant: for gcd(a,b)=1, det B = Δ(1) = ±1, so all integral-congruence invariants of B
  (rank, det, coker) agree for e.g. (7,3) vs (5,4) (μ=12); separating these mutation classes was open before
  Casals 2608.12484.

- 2026-12-08 (FPDEC2): steps (1)-(5) done: GridQuiver, GridOrder, RuleQuiver, RuleSeq, FenceGrid, Rank, Recovery, Classify; qh_classify proven, std axioms.
