# FPC journal

## Goal
FPST items 2+3 (see PROMPTS-NEXT.md, FPC section; COMMON.md rules):
1. Python (exact ints) in docs/formalization-survey/fpst/scripts/: divide -> quiver Q(D) (skew matrix + colouring)
   for FPST explicit families + figures, ADE, Casals plabic fences + §7. Test mu = n, r = n - rk B + 1,
   delta = n - rk B/2 against known values.
2. Deciders: mutation_acyclic.py (+ bounded) on all; DATA.md with acyclic reps; ME between morsifications of the
   same singularity / NO between different singularities.
3. Lean in lean/QuiverMutation/FPSTData/: MutEquiv instances via decide; NOT MutEquiv via Inv.* invariants;
   mutation-acyclicity of ADE quivers; family-level theorem if possible.
4. DECIDABILITY-NOTE.md. Plus: random graded mutation walks testing det E(t), coker E(t) on plabic fences.
Rules: no git writes, zero axioms, no hypotheses, only my dirs, no transcripts.

## Current state (2026-12-07 ~21:10)
- DONE: scripts (divides, pictures, generators, fences, euler, catalogue, check_catalogue, run_deciders,
  no_cert_search, walks, qh_pairs, lean_instances, gen_instances_lean, make_data_md, dfamily_check);
  DATA.md; DECIDABILITY-NOTE.md; Lean FPSTData/{CartanInv,Dynkin,DFamily,DTree,EInstances,ADE,QHInstances,
  CheckAxioms} all build, std axioms; FPST numbering fixed (Prop 4.7, Prop 18.7, Def 16.1/16.3, Fig numbers).
- PENDING: qh_pairs mid-range (mu 11..16: (5,5), (6,4)) -> if found, append to QHInstances.lean + DATA §4 +
  note Thm Q range; final CheckAxioms rebuild; final report.

## Rule change (coordinator, 2026-12-07; COMMON rule 4)
No results relative to conjectures, in Lean OR notes. DECIDABILITY-NOTE: only proved statements. Where a family
can be settled completely (ADE: all morsification divides classified by Callahan/Chislenko = FPST Prop 18.5;
quasi-homog x^a+y^b restricted to the divides I construct) PROVE the Main Conjecture there (both directions) +
decidability, formalize the combinatorial part. Record partial structure for the full conjecture (explicit
mutation sequences between morsifications, separating invariants).

## Plan
A. Python scripts (fpst/scripts/):
  - divide.py: exact PL planar arrangement (Fractions) -> nodes/regions/1-cells -> AG diagram (region-node edge
    multiplicity = corners) -> quiver B + colouring (node->plus->minus->node). Disk boundary: free ends.
  - generators: Lissajous (a,b) both checkerboards [divide = black-square diagonals + white squares' outer sides],
    alternating wiring (bc,b), ADE list (FPST Prop 18.5: A_n (i)(ii)(iii), D_n floor(n/2) = A_{n-3} + vertical
    line, E6 x2, E7 x2, E8 x3 from figures), figure parser for FPST LaTeX pictures (qbezier/line/circle +
    circle* + vector) for drawn divides AND drawn quivers.
  - Casals fence quiver from braid word (Def quiver_plabicfence: F_d->F_e, F_e->F_{d^up}, F_e->F_{d^down},
    interleaving), descent grading d_G; divide grading d_D (plus->minus arrows degree 1, Casals §6.4).
  - E(t) = (1-t)I - A^T + t bar(A); det; Smith-type invariants (Fitting ideals / elementary divisors over Q[t]
    and mod p); compare det E with Alexander poly (Casals Table tab:main).
B. Deciders: mutation_acyclic.py on all quivers; DATA.md.
C. Lean FPSTData/: explicit ADE divide quivers (families in n for A, D); MutEquiv to Dynkin; acyclicity;
   NEW invariant theorem: det(cartan Q0) = det(cartan Q1) for MutEquiv acyclic Q0,Q1 (from cGram_admissible
   [UnitAdmissible], admissible_unique [UnitUnique], cvec_signCoherent' [ST/OnlyIf] -> det C unit
   [FK/RootNZ cmat_det_isUnit with RootSC]); cartan dets A_n=n+1, D_n=4, E6=3, E7=2, E8=1 separate all ADE
   types with equal mu (A3=D3 aside). => Main Conjecture for simple-vs-simple fully in Lean (given the list).
   Note: FPST quivers are up to global reversal: state FPSTEquiv B B' := MutEquiv B B' or MutEquiv B (-B').
D. Note + random graded walks (det E, coker E) on fences.

## Log
- 2026-12-07: divides.py (exact arrangement -> AG -> quiver) + generators.py (lissajous, wiring, chain, A_divides,
  D_divides) written. Lissajous(a,b;c) for 2<=b<=a<=6, both c: mu, r=gcd, delta and FPST Prop 4.8 all OK.
  A_n (i)(ii)(iii) and D_n (floor(n/2): bigon/cap-region positions up to symmetry + 'tails' crossing at an open
  end) all OK (mu, r, delta). Idea: to be robust w.r.t. the exact Callahan-Chislenko list, enumerate ALL
  overlays of an A_{n-3} chain with a line crossing it twice (incl. 'dipping' through one arc) and prove all
  are D_n-type. Next: LaTeX picture interpreter for FPST figures (divides from qbezier/line/circle/usebox
  tiles; quivers from vector + circle*).
- pictures.py (LaTeX picture interpreter: qbezier/line/circle/usebox tiles/makebox centring; dots with %nodes
  %regions markers; vectors) + qutil.py + euler.py written. FIGURE TESTS: fig:E6-morsifications (2) and
  fig:4-lines-quivers (4): computed Q(D) == drawn quiver (up to global reversal, FPST convention) for 5/6, with
  node/region markers matching colours. FINDING: fig:4-lines-quivers 3rd quiver (divide (x^2-(y-1.2t)^2)(x^2+y^2-t^2))
  has the arrow between top node (60,120) and region (60,90) drawn reversed w.r.t. FPST Def 4.2 (all other
  arrows agree); it is a leaf arrow so the mutation class is unaffected.
  All divide figures parse to valid divides (mu,r,delta OK) except AG figures (lines = AG edges) and
  main-conjecture (parse error). det E(t) (Casals grading d_D: plus->minus deg 1) == Brieskorn polynomial for
  all Lissajous (a,b) tested; Q[t]-invariant factors of coker E match monodromy structure.
- catalogue.py + check_catalogue.py + singularities.py + fences.py: 264 entries (Lissajous/wiring mu<=30, A1-A12,
  D4-D12 divides, all figure divides, Casals Fig 1, Casals fences torus/D11/Z11/D12/Z12/Kalman). ALL 260 with
  known singularity pass mu, r, delta AND det E(t) == monodromy char poly (Casals grading). Drawn quivers:
  E6-morsifications 2/2, 4-lines-quivers 3/4 exact + 1 typo arrow, link-equivalent 2/2 iso, Balke-Kaenders
  Q(D1)~=Q(D2) holds, Casals Fig1 exact; AG figs A3/E6-ACGZ exact, AG-multiple-edges iso (double edges).
  Output: fpst/data/catalogue.json. NEXT: deciders (run_deciders.py), then Lean.
- LEAN: FPSTData/CartanInv.lean BUILT: cartan_det_eq_of_mutEquiv (IsSkew, IsAcyclic both, MutEquiv ->
  det cartan equal), via cGram_admissible + admissible_unique + cvec_signCoherent' + cmat_det_isUnit.
- D_n divide quivers: structure = double-triangle core {L(+),R(-),p,q} (p,q->L->R->p,q) + left arm at L + right
  arm at R (alternating paths); 'tails' type = bipartite D_n tree. FOUND uniform sequence: mutate at L, then
  walk the left arm outward (each step slides a triangle one step); result = acyclic D_n-shaped tree for ALL
  D5..D10 divides. (Line slides are NOT single mutations: YB moves with boundary faces need 4-5 mutations.)
- LEAN: FPSTData/Dynkin.lean BUILT: dynA/dynD/dynE (families), det_prepend (Laplace), det cartan:
  A_n = n+1, D_n = 4 (n>=4), E_n = 9-n (n>=5).
- D_n FAMILY (validated m<=15): every non-tails D_n divide quiver ~= Dq(m,c) (n=m+2, p=0,q=1,P(u)=u+2; main path
  alternating "P(u)->P(u+1) iff u = c or u = c+1 mod 2", p,q -> P(c), P(c+1) -> p,q); tails divide = bipartite
  D_n tree. Closed form Slide(m,c,t), t in [-1,c-1] (A1 fork L->p,q; A2 arm cons edges u<=t-1 generic;
  A3 right arm generic; A4 (t,t+1) reversed generic; A5 (t+1,t+2) generic; A6 skip (t,t+2) opposite chain rule;
  A7 skip (u,u+2) t+1<=u<=c-1 chain rule "P(u)->P(u+2) iff u = c mod 2"); EXACT identities:
  mutate P(c) Dq = Slide(t=c-1); mutate P(t) Slide(t) = Slide(t-1); Slide(-1) acyclic (linear path R..L, fork).
  Python: /tmp/fpc_t17.py (to be copied into scripts/dfamily_check.py). Plan: Lean DFamily.lean with tau=t+1.
- CKFin/ (other agent, UNTRACKED) has bgp, Ranked.isAcyclic: do NOT import; write own ranking->acyclic lemma
  (Tuple.sort). ReflEquiv.mutEquiv exists in DecideEquiv.lean (committed).
- Coordinator: CKFin committed (ff0cc6d0) -> import QuiverMutation.CKFin.Flip OK. Asked: record the fig:4-lines-quivers
  typo in DATA.md with exact arrow + verify it's not a global-reversal artefact. VERIFIED: drawn quiver agrees with
  computed Q(D) in FPST orientation on all arrows but one; in the drawn quiver region (60,90) receives from nodes
  (50.4,81.6),(69.6,81.6) and sends to node (60,120): violates Def 4.2 in ANY global orientation => typo.
  Source: \put(60,93){\red{\vector(0,1){22}}} should be \put(60,117){\red{\vector(0,-1){22}}}.
- Local-step search: Dq(m,c) -> +-Dq(m,c+1) has NO window-local sequence (len<=6) for interior c (only at arm
  ends) => line slides are non-local; use sliding sequence + CKFin flips for reorientation.
- DFamily.lean rewritten in functional form (gs/ks/consV/skipV/sl/dl): entry lemmas with split_ifs+omega are
  fast (~25s) when gs/ks are kept opaque.
- LEAN: DFamily.lean `mutate_slide` (one sliding step, all m c tau) BUILT (~45s). Lessons: keep gs/ks opaque;
  pos via pos_ite; near-cases via explicit value lemmas (sl_v*, sl_w*) + gs_rel1/2; tau=1 => label tau is q
  (not a neighbour): near set = {tau (only if tau>=2), tau+2, tau+3}.
  NEXT: mutate_dq (first step), seq assembly, rank function for slide m c 0 (r(p,q)=c+2; right arm: 0 if
  u = c+1 mod 2 else 1; R: 0; u<=c: chain_R (u = c+1 mod 2): (c+1-u)/2, chain_L: c+1-(c-u)/2), acyclicity via
  CKFin.Ranked.isAcyclic, MutationAcyclic (dq m c).
- LEAN DONE: DFamily.lean: mutate_dq, mutate_slide, mutateSeq_dq, slide_zero_isAcyclic (rank slRank +
  CKFin.Ranked.isAcyclic), dq_mutationAcyclic: ALL D_n region-divide quivers mutation-acyclic, axioms std (4 min build).
  NEXT: DTree.lean: orient family in dynD labels + prefix flips (CKFin.reflTransGen_flipAcross) -> MutEquiv
  slide m c 0 ~ dynD and tails ~ dynD (relabel pi explicit); A: pathAlt (i),(ii) = negatives (FPSTEquiv trivial);
  E: decide instances; main theorem; QH instances.
- LEAN DONE: DTree.lean: orD orientations, flip_pre/flip_last/flip_fork (explicit edge lemmas odl_edge/odl_zero/
  odl_update; avoid simp_all loops), reflTransGen_orD, orD_mutEquiv_dynD, dtails_mutEquiv_dynD. Building:
  piD relabel (classes via piD_cls), slide_zero_eq_relabel, dq_mutEquiv_dynD.
  NEXT: Python lean_instances.py -> E6/E7/E8 divide quivers ~ dynE (decide +kernel, perms as swap products),
  QH instance pairs; ADE.lean main theorem; QH.lean.
- LEAN DONE: DTree.lean BUILT (4 min): dq_mutEquiv_dynD (all m,c), dtails_mutEquiv_dynD, reflTransGen_orD.
  LESSON: omega ignores hypotheses that are literally `False` (from simp-normalized if-conditions): always use
  `first | contradiction | omega`; avoid ℕ-subtraction inside % and / (substitute m = c+2+w, x = x'+2).
- EInstances.lean generated (gen_instances_lean.py): e6div1/2, e7div1/2, e8div1/2/3 ~ dynE via decide +kernel.
- ADE.lean drafted (FPSTEquiv, pathAlt, IsSimpleDivideQuiver, simple_rep); rewriting main theorem with ADE.rep.
- LEAN DONE: ADE.lean BUILT: FPSTEquiv (+neg/trans lemmas), pathAlt (A_n divides), IsSimpleDivideQuiver,
  ADE.rep/det, simple_rep (=>), fpst_main_simple (iff), fpst_simple_decide, simple_mutationAcyclic.
  NEXT: QH instances (Lissajous c=0 vs c=1, wiring, figures; NOT-equiv via rank/cartan), CheckAxioms.lean,
  graded walks script, DATA.md, DECIDABILITY-NOTE.md, final report.
- walks.py: graded walks (fences T(p,q), D11/Z11/D12/Z12, Lissajous divides with d_D): so far ALL 2-cycles cancel
  balanced, det E and Q/F2/F3 invariant factors constant (data/walks.out).
- qh_pairs.py running (bidirectional BFS, writes data/qh_pairs.json + FPSTData/QHInstances.lean).
- DATA.md written (sections 1-3 + per-quiver table; §4 QH pairs, §5 Lean to add). walks: 4800 graded steps, all
  balanced, invariants constant. qh_pairs (deeper BFS) running for mu<=10 and 11..16 (data/qh_pairs_*.out).
  Mirror symmetry: Lissajous(a,b,0) vs (a,b,1) mirror images iff a or b odd (left-right reflection swaps colours
  iff a odd; up-down iff b odd) => same quiver up to reversal; both even: different real forms.
  NEXT: DECIDABILITY-NOTE.md; QHInstances.lean; CheckAxioms.lean; final report.
- DECIDABILITY-NOTE.md written (Thm S simple singularities, Thm Q quasi-homog on our divides, Lemmas A/D/E/M/B,
  unconditional facts, open status of decidability, structure). Pending: QH pair results -> DATA.md §4/§5,
  QHInstances.lean, CheckAxioms.lean.
- 21:2x: final Lean build OK (CheckAxioms: 25 headline theorems, all [propext, Classical.choice, Quot.sound]).
  Note Thm Q range stated precisely; DATA §4 mu>10 status. Waiting for qh mid search ((5,5),(6,4)); if nothing,
  report as "not established".
- qh mid search (mu 11..16) stopped after 30 min with no pair found (first pair (5,5) Liss vs wiring); documented
  as "not established". DONE: final report next.
