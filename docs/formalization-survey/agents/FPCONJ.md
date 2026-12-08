# FPCONJ journal

## Goal
Prove the FPST Main Conjecture (real morsifications of isolated real plane curve singularities:
same complex topological type <=> mutation-equivalent quivers). Order:
1. divide quiver as a Lean object (AGamma-diagrams, Lissajous/Chebyshev, wiring/plabic fences), prove FPSTData
   matrices equal these quivers (FPC Lemmas A, D, E, M).
2. (=>): QH open pairs (5,5),(6,4),(6,6),(8,4),(9,3),(10,4),(12,3); uniform proof; general singularities.
3. (<=): beyond Casals malleable irreducible.
4. decidability restricted to morsification quivers.
Lean dir: lean/QuiverMutation/FPSTConj/ ; docs: docs/formalization-survey/fpst-conj/ (PROOF.md).

## Current state
- 2026-12-07: started; reading background.

## Plan (2026-12-07)
KEY INSIGHT: scannable divides = event words (k strands; left caps, bulk crossings = positive braid word, right
caps). AG-diagram of a scan divide is a closed form in the word (regions = intervals between consecutive level-l
events, sign (-1)^l; node x at level l adjacent to level-l intervals left/right of x and the level l+-1 intervals
containing x; regions at levels l, l+1 adjacent iff intervals overlap).
FPST fence route (published, combinatorial): Phi(D) = double word (cap -> sigma, node -> sigma tau), Q(Phi(D)) =
Q(D) [FPST Rem 12.4 rem:P(D)==Phi(D)]; tau-pushing: tau_i sigma_i -> sigma_i tau_i = mutation (square move),
tau_{i+-1} sigma_i flip = relabel, far = relabel; end letter tau<->sigma = identity; braid move = 1 mutation;
cyclic shift via tau; Markov = identity. => FPST Cor 13.7 (scannable + positive-isotopic braids => MutEquiv).
QH: beta(Liss(a,b;c)) = (P_c P_{c+1})^a exactly (P_q = prod of sigma_l, l = q mod 2): c=0 vs c=1 by CYCLIC SHIFT
(all a,b!). Wiring(a,b;c), b|a: beta = A(c+1,a) A(c+a,a) (A(p,n) = alternating n blocks); needs K(b): A(0,b) ==
A(1,b) (bipartite words of Delta); then klub shifted by m applications => beta(W(a,b;c)) == beta(L(a,b;c+1)).
Steps:
 P1. Python prototype scripts in docs/formalization-survey/fpst-conj/scripts/: scan.py (event word -> polylines
     -> divides.py ground truth; combinatorial AG; double fence quiver; Phi; moves). Validate.
 P2. Lean AG.lean, Scan.lean (general index type), families + Lemma A/D/E/M.
 P3. Lean Fence.lean (double fence quiver, Q(D)=Q(Phi(D))), Moves.lean, PosIso.lean (Cor 13.7).
 P4. QH.lean: Lissajous c=0~c=1 all (a,b); wiring~Lissajous for b|a (K(b) general or certificates b<=B0).
 P5. PROOF.md. Then (<=) and decidability.

## Log
- 2026-12-07: created journal and dirs.
- Python fpst-conj/scripts/scan.py: combinatorial AG quiver of scan divides == divides.py ground truth on 717
  random valid scannable divides (k<=6). fence2.py: double-fence closed form == Casals fences.py (500/500).
- FINDING (FPST Rem 12.4 is imprecise): with FPST's Phi(D) (every node -> sigma tau), Q(Phi(D)) != Q(D) in general
  (281/500 fail). Correct: Phi_1(D) with node at level l -> (sigma tau) if l odd, (tau sigma) if l even, caps ->
  sigma: Q(Phi_1(D)) = Q(D) EXACTLY (1000/1000; sign convention + regions at even levels), vertex map node x ->
  face (first,second letter of x), region ending at event x -> face ending at first letter of x. FPST's Phi(D)
  differs by square moves at even-level node faces (FPST Prop 6.12 only claims mutation equivalence; Rem 12.4
  overstates). beta(Phi_1 D) = beta(Phi D) = beta(D) as words.
- Move lemmas verified (fence2.py test_moves): far swap & flip (adjacent levels, different types) = relabel by key
  transposition (p p+1); square (same level, sigma tau <-> tau sigma) = mutation at face key p+1, identity keys;
  braid s_i s_{i+1} s_i -> s_{i+1} s_i s_{i+1} (and tau version) = mutation at face key p+2 then key
  transposition (p p+1); first/last letter type change = identity; Markov (new top strand, one sigma_k) =
  identity. All 0 failures.
- LEAN: FPSTConj/AG.lean (Col, AGDiagram, quiver (FPST Def 4.2), QEquiv/QEquivPM across index types) BUILT.
  FPSTConj/Scan.lean (Ev, HasPrev, prv (Nat.findGreatest) + prv_eq_of, NR/RR, qv, SV, scanQuiver, scanAG,
  scanAG_quiver, ScanDivide (L, w, R) with ev by cases, ev_node_iff, ev_lvl_of_forall) BUILT.
  FPSTConj/LemmaA.lean: chain K EL ER; Chain.equiv; Chain.quiver_eq (Q = pathAlt or -pathAlt, all K);
  chain_isSimpleDivideQuiver. BUILT (lake env lean OK; lake build pending).
  FPSTConj/LemmaD.lean: dDiv K EL ER j (events [cap2]^EL [node2]^j [node1=p, node2=q] [node1]^(K-j) [cap1]^ER);
  lvl_eq, hasPrev_iff, prv_eq, NR_iff (x=e or x+1=e or ((e=a+1 or a+2) and x+2=e)), RR_iff (e=a+2, f=a+1),
  posD/labD labelling (p,q -> 0,1; path), posD_valid, labD_posD, posD_labD OK; qv_posD (36 cases) building.
  Q(dDiv regular) = dq m c EXACTLY (m = 2K+EL+ER, c = EL+2j-1). Tails: left (j=0, !EL) = -dtails, right
  (j=K, !ER) = +dtails (labels T->n-3, p,q->n-2,n-1, path decreasing) -- to do.
  LESSONS: avoid split_ifs on goals containing `if EL` lists (splits Bool); use cases EL + Bool.toNat_false/true
  in simp sets; `True ∧ _` goals: use Prod.ext + first | rfl | omega; don't simp `at *` with dDiv N in context.
  RULE: background command outputs -> redirect to docs/formalization-survey/fpst-conj/logs/*.log (never read
  *.output task files).
- 22:2x PROOF.md v1 written (§0 summary, §1 scan model + Prop 1.1 proof, §2 fence closed form + corrected Rem 12.3
  (Prop 2.2; FPST's own Fig 27/28 example: Q(Phi(D)) not iso to Q(D) even up to reversal; Q(Phi D) = mu_S Q(D),
  S = even-level node faces, 500/500), Lemma 2.3 moves, §3 Theorem 3.1 QH (=>) via FPST Cor 13.12 + Lemma 3.2
  (beta(Liss) = (P_cP_{c+1})^a mod commutation) + Lemma 3.3 K(b) (odd-even sort = reduced word of w0, Matsumoto),
  wiring defect argument, §6 open parts). FPST numbering (comments stripped): Cor 13.12 = scannable+positive-isotopic,
  Thm 13.10, Prop 13.11, Lemma 12.6, Prop 12.7, Rem 12.3, Def 12.2, Prop 6.12, Prop 14.4 (YB), Conj 14.10, Conj 13.2.
- scripts/pipeline.py certs: VERIFIED step-by-step certificates (each move checked: Q(new word) == predicted
  mutated/relabelled matrix): Liss c=0~c=1 for (5,5) 104 muts, (6,4) 120, (6,6) 200, (8,4)?, (9,3) 200, (10,4) 378,
  (12,3) 374; Wiring(a,b;c)~Liss(a,b;c+1): (5,5) 46/48, (6,6) 86/86, (8,4) 82/84, (9,3) 71/72, (12,3) 131/..
- K(b) braid-move paths: C(b,3) moves (b=4: 4, 5: 10, 6: 20) by BFS over commutation classes (qh_braids.py).
- LEAN: LemmaD qv_posD brute force timed out (4M heartbeats); restructured: qv_eq_qvD (closed form qvD, 4 kind
  cases) + qvD_posD split into dl_low/dl_low'/dl_high + qvD_pq/qvD_pq'/qvD_path. Building.
  Fence.lean fq_tsw brute force timed out; plan: structured proof (equal levels -> fqLoc_congr; far levels -> both 0;
  adjacent levels -> 8 configurations where {p,p+1} is a cross pair, whiteness lemma).
- LEAN DONE (lake env lean, no errors): LemmaD.lean complete: DDiv.quiver_eq (regular: = dq m c exactly),
  quiver_eq_tailsL (= -dtails n), quiver_eq_tailsR (= dtails n). Fence.lean: fq, fqLoc, fq_eq_fqLoc,
  fqLoc_congr (order-type invariance), fqLoc_far/antisymm/up, flip lemmas (ab, ef, af, eb), key_up (8 placements),
  fq_tsw (far commutation / flip = relabel by (p p+1)). SwapPrv.lean: hasPrev_tsw, prv_tsw.
  LESSONS: omega does NOT decompose ℕ-subtractions/divisions containing `Bool.toNat b` (treats as atom!):
  generalize b.toNat = o (with o ≤ 1) first. omega ignores literal `False`/`True` hyps: use
  `first | contradiction | omega` and simp away True/False. Brute-force split_ifs over many branches times out:
  split by label classes into small lemmas.
- 23:xx PART 1 DONE (lake build CheckAxioms OK, std axioms): AG, Scan, LemmaA, LemmaD (regular + both tails),
  LemmaE (7 E-type scan words by decide; e6div1 = Lissajous(4,3;0), e8div1 = Lissajous(5,3;0), others found by
  search with coloured-quiver match), Simple.lean (IsSimpleDivideQuiver corollaries), Fence fq_tsw.
  Lemma M (mirror) NOT in Lean (subsumed for (=>) by cyclic-shift argument; paper proof FPC).
  NEXT: message coordinator; then Lean: square move (mutation), end-type, braid move, Phi_1 lemma, tau-pushing,
  cyclic shift, PosIso -> QEquiv (FPST Cor 13.12); (<=) analysis; decidability section.
