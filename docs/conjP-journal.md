# Conjecture P journal (started 2026-11-11)

Goal (user): prove Conjecture P of writeup/acyclicity.tex: for every seed t of an acyclic cluster pattern, the
Speyer-Thomas order of its c-vectors (positives first, product of reflections = c) is, up to swapping adjacent
orthogonal vectors, a rotation of a proper cyclic ordering of B^t (Fomin-Neville sense).

## Setup / first reduction (thinking, to verify)
- ST order = complete exceptional sequence E_1..E_n in D^b(kQ): positives are modules M, negatives N[1]
  (Igusa-Schiffler / Hubery-Krause: product of reflections = c). For positions a<b: b^t_{sa,sb} = -chi(E_a,E_b).
- Same block (P or N): b^t_{sa,sb} = ext >= 0, arrows go forward (Happel-Ringel + hom-orthogonality from ST (2)).
- a in P, b in N: b^t_{sa,sb} = chi(M_a,N_b) = hom - ext (at most one nonzero). Hom(N,M) = 0 = Ext(N,M).
- Naive properness (every 2-path i->k->j cyclically ordered): only bad 2-paths are
  (1) i,j in P, k in N, i->k->j, i before j  [Hom(M_i,N_k) != 0, Ext(M_j,N_k) != 0]
  (2) i,j in N, k in P, i->k->j, i before j  [Ext(M_k,N_i) != 0, Hom(M_k,N_j) != 0]
  Fix = choose linear extensions inside P and N with j before i for each such path.
- CAVEAT (journal 2026-11-10): FN "proper" is subtler than the naive 2-path test: proper COQ = every vertex proper in
  SOME wiggle-equivalent ordering. Need exact FN definitions. Fetch 2406.03604, 2409.17832 sources.
- Neville ATP.tex Def A_t: A_t = C_t^T A_{t0} C_t, A_{t0} = Cartan (2, -|b|) = our S_0 = U_0 + U_0^T. Seven Thm: A_t admissible
  quasi-Cartan companion of Q_t; for arrow u->v, a_uv > 0 iff u red, v green. Neville's U = (A_t - B_t)/2.
  With B_t = C^T (U_0^T - U_0) C: U_t = C_t^T U_0 C_t = Euler-form Gram of c-vectors (vertex-indexed). KEY.
- Proof idea: ST order makes C^T U_0 C upper unitriangular (exceptional sequence); Neville shows U_t unipotent companion
  for a tearing of canonical proper sigma_t. Same matrix unitriangular in both linear orders => both are linear
  extensions of the same DAG (v->w iff X_vw != 0) => related by adjacent swaps of unconnected (orthogonal) vertices
  = wiggles. Properness is wiggle-invariant (FN def) => closure of ST order is a proper COQ. TODO: read Neville Sec 5.
- PROOF FOUND (to verify + write): Prop seedorder(a): U(B^t,sigma) = (chi_0(w_a,w_b)) i.e. vertex-indexed U_t = C_t^T U_0 C_t is
  upper unitriangular in the seed order sigma. Neville Def U_t = (A_t - B_t)/2 = C_t^T U_0 C_t (A_t0 = U_0+U_0^T, Thm STrep(b)).
  Neville Lemma U unipotent: U_t upper triangular in a linear extension of L_v(Q_t) -> cyclic sigma_t; Neville Lemma
  (wiggle equiv if both upper triangular): same vertex-indexed companion => wiggle equivalent COQs. Neville Thm: sigma_t
  totally proper. FN Thm 14.3: totally proper ordering unique up to wiggles. => cl(sigma) is THE totally proper ordering.
- Algorithmic: algorithm invariant under adjacent swaps of unconnected vertices (U permuted; swapped order still satisfies
  Prop seedorder (a)-(c)); set {rotations of linearizations} closed under wiggles mod such swaps => run only the n rotations
  of one linearization of FN's candidate sigma_B (Algorithm 14.12). Candidate not proper => NO (Neville).
- TODO: read FN Sec 14 (Thm 14.3, Alg 14.12); numerics: seed orders closed-up are FN-proper & equal FN candidate.
- FN Sec 14: Thm 14.3 uniqueness via winding numbers: totally proper => every chordless cycle has wind 1 (oriented,
  traversed along arrows) or 0 (non-oriented) (Cor totally-proper-wind); Thm 2.14: wiggle class <=> winding numbers on
  all cycles (chordless span H_1). Alg 14.12 = construct sigma with those winding numbers on a spanning set.
  => cheap candidate for the algorithm: ANY linear order tau whose closure has these winding numbers on all chordless
  cycles; brute force over (n-1)! cyclic orders is negligible vs descents. None => NO.
- Numerics script: scratchpad/conjP_check.py (seed order from X = C^T U0 C, FN-properness via wiggle-class BFS, winding,
  positives-first ST orders unitriangular?).
- CORRECTION: "n rotations of one tau" is NOT implied by wiggle equivalence: path a-b-c, tau=(a,b,c): rotations give 3 of the
  4 acyclic orientations; (c,b,a) has closure wiggle-equivalent to <tau> but is not ~ (adjacent unjoined swaps) a rotation of
  tau. Provable reduction: candidates = all linear orders lambda with <lambda> having the prescribed winding numbers,
  one per acyclic orientation O(lambda) (= class under adjacent unjoined swaps; algorithm invariant by Lemma swap).
  "n rotations suffice" = new conjecture P' (all 419 rank-4 tests + rank-5 so far agree). Measuring candidate-set sizes.
- WRITTEN: writeup Sec 7 "Proper cyclic orders suffice": Thm P (thm:P), Remark former Conj P, Lemma swap (lem:swap),
  Cor cor:Lambda (one order per class of Lambda(B); Lambda empty => NO), Remark computing Lambda, Conjecture P' (conj:Pp,
  n rotations). Intro Theorem P, status table, Alg 1 comment, Remark impl, final remarks updated. Builds (29+ pages).
- Numerics: 990 seeds n=3..6 all checks pass (conjP_check.py); naive single-order properness fails 3-18% but wiggle class
  always contains one. Rotations prototype (cmp_tp.py): 419 rank-4/selftest 0 disagreements, 40-65x faster; rank-5 36 cases:
  34 in <= 0.7 s (9 of 11 previously undecided), 0 disagreements; c4, c9 still > 900 s. c4 proved NO by Coxeter-polynomial
  candidate filter (no acyclic Q with sum b^2 <= 26 and f = x^5-21x^4+24x^3+24x^2-21x+1). c9 has 100 candidates: open.
- Lambda(B) classes: rank-4 test sets 4-6 classes (vs 24 orders) or empty (66/366 -> instant NO).

## Conjecture P' attempt (2026-11-11, user asked)
- Reformulation: Lambda(B)/~ = acyclic orientations O of K_B with circ_O(C) = circ_B(C) - 2 wind_target(C) (wind_O(C) =
  (circ_B(C) - circ_O(C))/2). By Pretzel (1986) this set is ONE class under source->sink flips. Rotation = flip of the
  first vertex. Seed orientations S(B) subset of it. If S(B) closed under flips => S(B) = whole class => every lambda in
  Lambda(B) is ~ a seed order (strong P'', no rotation needed).
- Theory attempt: Serre rotation (V_2..V_n, S V_1) of the noncrossing exceptional sequence: odd shifts keep B (b' = b),
  SV_1[1] keeps noncrossing but leaves S u S[-1] unless V_1 = P[-1]; tau V_1 stays in range but noncrossing needs
  Ext^1, Ext^2(V_1, V_b) = 0. Not closed in general -> need experiment.
- E1: single-class test on YES instances (scratchpad/pp_single.py).
- E1 (pp_single.py, 195 YES rank 3/4 test quivers): all classes certify in 110 only => strong P'' FALSE; rotation-orbit
  property (P') holds in all 195.
- E2 (pp_reflect.py): seed orientations over acyclic initial seeds reachable by sink/source mutations (keyed by C, depth
  4n): S(B) subset Lambda/~ always; = all of it only sometimes; certifying classes subset S(B) (n=3,4 all; n=5 44/51,
  depth-limited).
- Structure: orientation of ANY seed order = O(B,G_t): same-colour edges along B arrows, cross edges green->red (StOk).
  Reflecting the initial seed at a source v toggles only the vertex x with c_x = +-e_v; if c_x = e_v and v source then
  b_xy = sum_{j!=v} b'_vj m_j(c_y): green nbrs are out-nbrs, red nbrs in-nbrs => toggle = source->sink flip at x.
- Practical value of P' is small: |Lambda/~| is 4-6 (n=4), 5-7 on hard rank-5 cases, vs n.
- E3: stress test P' on random rank 5/6 YES seeds with many classes (pp_stress.py).
- old background tests (path_test, stress_yes, cmpx_n5W2s) found dead at 22:45 with no results (cause unknown). P' stress test restarted with 20 s per-order timeout: scratchpad/pp_stress.out
- P' FALSE (algorithmic form): B = [[0,1,-2,0,0],[-1,0,2,0,0],[2,-2,0,-1,0],[0,0,1,0,-1],[0,0,0,1,0]] (cyclic triangle
  0->1, 1=>2, 2=>0 with tail 3->2, 4->3), mutation-acyclic (mu_1 gives acyclic), lambda=(0,1,2,3,4) in Lambda(B), all 5
  rotations: exact decide NO (descents obtuse, no certificate). Certifying order (0,1,4,3,2). pp_tail.py: same for
  triangles (1,2,2),(1,3,3),(2,2,1) with tails of length 2,3 (12/24 classes, 5-8 certify).
- Provable all-classes version (cmp_cls.py): r4b2 5.1 s (vs 212), r4b3 1.6 s (vs 77.6), 0 disagreements. Rank 5 rerun:
  cls_r5.out (300 s timeout).
- Cut-form refinement (provable): seed orientations are O_G (B arrows, R->G arrows reversed); rank-4: 4-5 cut-form classes.
- Writeup updated: Conjecture P' replaced by Example ex:rotations (counterexample) + Remark (cut form); prototype numbers now for
  the provable all-classes version (40-50x on rank 4; rank 5: 34/36 in <= 0.6 s, 9 of 11 previously undecided). Status
  table row "rotations only: False".
- Moonshots (user asked): 4 background research agents, folders docs/moonshots/{classes,descent,window,forks}, shared tools in docs/moonshots/tools.
- User: at most TWO subagents at a time, run the rest serially. Running: classes, descent. Queued (stopped right after launch; resume from their NOTES.md if any): window, forks.
- Descent agent DONE (report saved by parent to docs/moonshots/descent/REPORT.md): Thm H' depth potential (steps <= total depth of c-vectors rel. axis chamber), T(B) <= (n(1+beta))^{6n^4}, Thm L lower bound (beta-2)/2 for plain descent on (2,k,k+2), accelerated descent (periodic runs), n+1 rejection rule decides c9, c4 NO. Window agent launched (2nd slot; classes still running). Queue: forks.
- Classes agent DONE (REPORT.md extracted from NOTES.md): one descent at any class + one period walk decides (proved, same inputs as B'); R2 (n+1 stuck/zero grid values at ONE class) => NO without Thm M; transport = symplectic transvections T_x = I + e_x b_x; helix hypothesis FALSE (n>=3); local formula for lambda_+ under flips; selection = fixed-point 'cut form of own sign vector' (SIGNPASS, in NP, poly for bounded treewidth; uniqueness + iteration conjectured, 328/328); polydecide prototype ~flat in #classes (n=13, 3072 classes: 3.6 s). Forks agent launched (2nd slot with window).
- Window agent DONE (REPORT.md extracted): Thm W: G(sigma) from lambda_+- alone; certify at m=0 for theta in G (drops Gelfand window + spectral gap, mod Thm M/H5); Neville-M branch-and-bound candidates; caps rule rejects all test NO inputs; filter coverage table. Forks agent STOPPED (usage limit) - resume from docs/moonshots/forks/NOTES.md.

## 2026-11-12 overnight plan (user back at noon)
- Slot 1: forks agent (resume from docs/moonshots/forks/NOTES.md). Slot 2: proof-audit agent for descent/classes/window
  reports (writes docs/moonshots/audit/AUDIT.md). Max 2 agents at a time.
- Me: integrate proved pieces into mutation_acyclic.py, keeping "always YES/NO":
  (a) orders = one per class of Lambda(B) (Cor 7.4), Lambda empty => NO;
  (b) 3-vertex BBH filter + 4-vertex subquiver filter (BMR);
  (c) Coxeter-polynomial candidate filter (window agent's Neville-M branch-and-bound), n <= 5 by default;
  (d) round-robin descents over (class, s) with doubling budgets + n+1 rejection rule per order.
  Validate vs stored results + rank-5 hard cases; then Rust integration (agent) once Python reference is final.
- mutation_acyclic.py: new default orders='auto' (_decide_auto): Lambda classes, BBH 3-subquiver filter, interleaved descents + n+1 rule, late 4-subquiver + Coxeter-candidate filters. Selftest 49/49; c4, c9, [0,1,-1,1,2,-2,2,-1,-2,-1] NO in <0.2 s. Validation: docs/moonshots/integration/validate_auto.out
- Citation check by compiling sources: Neville Def 2.24, 5.1, Lemma 4.7, 5.8, 5.11, Thm 1.1, Prop 3.21 (Markov formula; window agent said 3.23 - wrong), Cor 6.6-6.8 OK; FN Thm 2.14, 2.16, Def 5.2, 14.1, Thm 14.3, Cor 14.10, Alg 14.12 OK.
- validate_auto: 619 quivers (419 stored + 20 hard r5 + 180 random n=5..7 vs Rust full search), 0 real disagreements (2 Rust timeouts decided by auto: NO Lambda empty, YES certified); auto tsum 34 s, tmax 3.8 s. Writeup Lemma lem:reject + Remark rem:auto filled.
- AUDIT DONE (docs/moonshots/audit/AUDIT.md): all relied-on results hold (some minor gaps). FALSE: descent agent's n+1 rule as worded (fix = 'not in the Q1 seed class' = my lem:reject); window normalisation theta_{sigma1}=1. W(c) only for the Q1 class; W(a) correct => classes with G empty never certify => prune. Neville Prop 3.21 confirmed. Next: G-pruning in _decide_auto (tail family 384 classes took 375 s).
- Forks agent DONE (REPORT.md): unforking provably poly in beta (U1-U5), monotone in mutation-acyclic classes; rank 3 complete; Conjecture MH (minimax M path) strong evidence; comb decider fdecide.py fast YES (ms) + proved NO filters, NO* conditional on MH; plateau search exponential in n. Flagged: naive single-order properness NO filter unjustified by Neville (differs from FN on 11/5304 rank-5, all NO); writeup Remark impl + validation bullet fixed.
- Solver: vortex filter [Ne Thm 4.4], combinatorial YES fast path (unfork + plateau best-first, budget 400), cache scoped per top-level decide (refined Rho slowed long-running workers). validate_cached: 619 quivers 0 disagreements, tsum 5.8 s, tmax 3.8 s. Writeup rem:auto rewritten.
- Writeup: new subsection 6.6 depth bound (Lemmas fold, rays; Thm depth; Cor 6n4: T <= (n(1+beta))^{6n^4}; Prop lowerbound); intro + status table updated.
- Writeup: Prop prop:anyclass (every class of Lambda transports like a seed order; from classes Thm 3(i)(ii), audited) + Cor cor:R2 (n+1 stuck/zero at one class => NO, no Thm M). Solver: R2 in scheduler; validate_cached 619/619 0 disagreements, R2 fired 10x. Rust agent told about R2.
- validate_big: auto vs forks comb decider (+Rust for NO*): rank-4 |b|<=5 all 38025 and rank-5 |b|<=2 sample 5304: 0 disagreements, 34 s / 26 s. Writeup rem:auto updated.
- Rust auto port DONE: rust/src/auto.rs, CLI default auto, static binary 1.2 MB (selftest 49/49), WASM default auto, quiver3.html updated (JS fallback uses 'all'). 0 disagreements vs Python auto on 619 + 2160 random + many targeted sets; Rust auto 0.16 s for the 619. Open: finite search at rank >= 7 can visit millions (labelled states).
- Python finite_search: canonical forms (colour refinement + individualization) for all n. All 1755 rank-7 |b|<=1 big-scan inputs: total 34 s, max 6 s (Rust labelled version: up to 104 s / 2.6 GB). Cross-check vs Rust running: docs/moonshots/integration/fs7/
- fs7 cross-check: Python (canonical finite search) vs Rust (labelled) on all 1755 rank-7 |b|<=1 inputs: 0 disagreements.
- MH agent DONE (REPORT.md): Conjecture G (geodesic monotonicity: closer neighbours never raise M) => MH; stronger G'', SK; PROVED: G at forks, G for d<=2 (Lemma D1), Lemma WF, rank 3, abundant acyclic classes, Theorem K (every class with a key, any rank); FALSE variants listed; 0 counterexamples in ~80M-node exact balls (rank 4/5) + walks rank 4-7. bg3 rank-5 R2 radius-3 run still finishing.
- Rust finite_search mirrors Python canonical_form (canon_upper): strict check_auto 0 diffs on v619/r5b/rand/skip/late/fsdyn (Python refs regenerated: unchanged); rank-7 1755 set 6 s total, 14 MB (was up to 104 s / 2.6 GB each); WASM rebuilt + copied to phylliida.github.io/wasm (0 diffs vs Python on v619, fsdyn default mode).
- Select agent DONE (REPORT.md): Conjecture U PROVED modulo Lemma D (dual basis of c-vectors = +-classes of lifted cluster-tilting summands; via C = G^{-T} [NZ] + g-vector = index [Fu-Keller]; sign convention unchecked, eps=-1 numerically on 528k seeds); Perron rule: passing class = O0 with edges between opposite signs of z^{O0,+} reversed (one eigenvector, poly time); classes with G != empty = chain of nested cuts (<= n+1, uses Thm M); new Perron NO rule; Prop signstable follows (Thm B modulo Thm M + Lemma D). 485 wild YES exact checks 0 failures; tails n=15 (12288 classes) 0.2 s vs 175 s G-pruning. NEXT: audit.
- geo and audit2 agents killed by weekly rate limit (reset); relaunching from their NOTES.md.
- Geo agent DONE (REPORT.md): Theorem K, D1, WF audited CORRECT (4 small fixes); Lemma D2 + Theorem G3 PROVED (G for d<=3, G'' and SK(1) for d<=2); Lemma T1 (unused vertices span acyclic subquiver, cluster category); Shortcut lemma; Conjecture H (=> G'' => G => MH), D3 := H for |w|=3 gives G at d<=4; SFV, CV conjectures; C(n) >= (n-3)/8 in d <= C(n)(M+1). 0 counterexamples to H on exact rank-4 balls d=3,4 and ~1M random geodesic words.
- audit2 DONE (AUDIT.md): no false claims/serious gaps. Lemma D TRUE with eps=-1, complete proof (FK Sec 6 Prop 6.2/Thm 6.3 in right modules, Psi = tau^{-1}D anti-equivalence, NZ C = G^{-T}); select's written proof had a convention slip (literal reading gives eps=+1, refuted by A2). Thm 1 correct (weak Lemma D suffices for =>), Thm 2 correct with minor gaps (mod Thm M), SELECT polynomial with fixes (Z-basis cycles for FN LP; skip Schur-Cohn), NO rules sound. Prop signstable => Lemma tau-shift proved modulo Lemma D => Theorem B modulo Thm M (+ Lemma D, now proved in audit). 8 fixes listed.
## 2026-11-12 noon: user: put poly-time selection (SELECT) into py, rust, js; then write into writeup. Starting with Python port of decide_select + audit2 fixes.

## 2026-11-12 afternoon: SELECT integration (after compaction)
- Plan: `_decide_auto` = filters, combinatorial_yes, then SELECT (new `_winding_order` = polynomial lam0 via
  winding targets on a chordless GF(2) basis solved over Q in fundamental-cycle coordinates + difference constraints /
  Bellman-Ford, i.e. audit2 fix 5; ExactOrder(dominance=False) per fix 6; Perron rule; descents at O+ only with R2,
  R1', certify_tail); if inconclusive, fall back to the old G-pruned class search unchanged.
- Gelfand/window are never called on dominance=False orders (they need the spectral gap).
- DONE (commits aa48fdd, 613f9c2): SELECT in `_decide_auto` with fallback. Validation 0 disagreements, 0 fallbacks:
  620 cached (default 0.9 s total; with comb/vortex/sub3 skipped 1.8 s, 270 YES certified at O+), 38025 rank 4
  + 5304 rank 5 (default 19+13 s; skipped 33+11 s), fs7 1755 (29 s), random n=6..10 300 vs class search (SELECT
  4-7x faster), tails n=6..18 (comb skipped: 0.21 s at n=11 vs 5.4 s old; 2.5 s at n=18).
  winding_order vs brute force Lambda: 2656/2656 in Lambda when nonempty; 463/1344 empty detected directly.
- DONE (dc6a079): write-up Section 8 (Lemma D, Thm 8.7 selection, Cor 8.8, Thm 8.9 chain sketch, Prop 8.10,
  Alg SELECT, Lemma 8.11, Thm 8.12, Prop 8.13, Sec 8.6 tau-shift proof). 40 pages.
- RUNNING: Rust/WASM port agent, JS port agent (both launched ~13:30).
- DONE: JS port (jsport/, commits 111d746 2a7208d 9724940; 0 mismatches on all sets incl. fallback sets; quiver3.html
  JS fallback now 'auto'; site repo NOT committed). Rust/WASM port (f7adb07 8fac1b0 f704db5 921179c; check_auto 0 diffs
  on 9 sets native + WASM; static binary + WASM rebuilt and copied; Chromium 21/21).
- Python fixes during the ports: 19f15b0 (rho simple when dominance skipped), 801ca37 (linked-list mutation_path).
- Open nit: _select assumes O+/O- have type 'wild' (true: flip-class companions are congruent, same Coxeter polynomial).
- LAUNCHED (user request): moonshot "accel" agent — prove a poly(n, log beta) accelerated descent (thick-thin, rank-2
  acceleration, rank 3 first via BBH, bit sizes, NO-input consequence). Works in docs/moonshots/accel/ (NOTES.md,
  report under '## REPORT'); no solver/writeup changes.
- FIXED (user report: "number too big for BigInt" on the web with big quivers): Firefox caps BigInt at 2^20 bits
  ("RangeError: BigInt is too large to allocate"; V8 allows ~2^30). The JS computed the uniform caps eagerly
  (837k bits at n = 15, > 2^20 from n = 16), so every JS decision that reached the descents failed at n >= 16 in
  Firefox. Fix (phylliida repo, uncommitted): lazy `Caps` class mirroring Rust (rigorous log2 lower bounds, exact
  caps only on demand). Parity with Python unchanged on 11 sets; Firefox: n = 16..24 now YES in 0.1-0.4 s.
  Remaining Firefox exposure only off the SELECT path ('all' mode, fallback): Schur-Cohn (~2^n bits) and gelfand
  (2^(P pw) shifts). Test: jsport/firefox_bigint/run_firefox.sh.
- DONE: accel moonshot (docs/moonshots/accel/REPORT.md). PROVED: rank-2 structure lemmas; Theorem R3 (rank 3:
  ACCEL ends at Pi after <= 6X^2+20X+5 macro-steps, X = log2(H0/hmin) = O(n^4 L) at frames => poly(log beta));
  Theorem G (any n: reduction to Conjecture UG, uniform growth of reductions modulo rank-r reflection subgroups;
  UG proved for r <= 2); bit sizes polynomial in all ranks. FALSE: acc.py bound for general states (K2+1 state),
  periodic-run detection for rank>=3 affine subgames. Drop-in accel_gen (xalgn.py) validated: 619 cached 0 disagr.,
  deep-cusp YES 311 inputs mean 9.8 s -> 1.2 s. Not yet integrated.
- LAUNCHED (user request): moonshot "ug" agent — prove Conjecture UG (r = 3 first => polynomial rank 4; then
  general r via uniform growth + closed-form affine completions / lattice rounding, or induction on rank; else a
  counterexample). Works in docs/moonshots/ug/; also flags gaps in Theorems R3/G.
- UG agent hit the session rate limit mid-work (notes: T1 rank-3 classification: every non-finite non-affine
  symmetric rank-3 GCM is Lorentzian with a pair >= 2; T2 wall rigidity in H^2; T3 straight-line play; T4 counting
  sketch; u1-u3 experiments). Resumed via SendMessage after the reset.
- DONE: ug moonshot (docs/moonshots/ug/REPORT.md). UG PROVED for r = 3 (straight-line play SLP; U_3 <= 146 log2 B
  + 173; condensed proof, unaudited; A~2 jump specified, not implemented). FOUND GAP in accel Theorem G: fact (d)
  (episodes separated by thick steps) FALSE as stated (float ACCEL-R: up to 3 consecutive episodes, E_l <= T+1
  fails in 45/15108 descents); repair conjectured ((n-1)^{l+1}(T+1)). So rank 4 polynomiality NOT yet established.
  Write-up Remark 8.15 / status table / final remarks corrected.
- LAUNCHED (user: "let's continue to try to prove the poly time"), two agents in parallel:
  * thmg (docs/moonshots/thmg/): repair Theorem G's episode count; state repaired Theorem G matched to UG3's
    T-positions; Theorem (rank 4 polynomial); exact ACCEL-R n=4 with SLP top reductions; reproduce u7b exactly.
  * ugr (docs/moonshots/ugr/): UG for general rank: Lorentzian rank r in H^{r-1}, higher signatures (and what
    occurs at frames), closed-form affine jumps (A~2, A~k, D~k, E~k), counterexamples/repairs.
- 2026-11-13: both thmg and ugr hit the session limit (reset 2am). thmg had: Theorem G' (repaired, Lemma D':
  directly-followed episodes halve the top), Corollary G4 (n=4), Theorem P4 (rank 4 polynomial modulo UG3 + usual
  deps), exact ACCEL-R with SLP (A~1 runs, A~2 jump), u7b reproduced exactly (commit 0b90ca5). ugr had: general-rank
  SLP code, experiments E1-E3 (ff95354). Both resumed via SendMessage.
- DONE: ugr moonshot (docs/moonshots/ugr/REPORT.md). PROVED: Theorem L (Lorentzian rank r, all SLP crossings inside
  H^{r-1}: <= 5^r(3.42 log2 B + 4) steps; 5^r ceil(log2 B) if z_U not spacelike), Lemmas A (dihedral rays), B
  (pairing +-2 => cusp), C (stars convex), F (closed-form affine blocks for all A~k, D~k, E~6-8; exact, checked).
  FALSE: rank-3 "outside crossings stay at one ultra-ideal point" in rank 4 (exact counterexample). CONJECTURED:
  Lemma O' (bounded number of outside phases) => UG for all Lorentzian A; >= 2 negative directions open (evidence
  <= 6 per dyadic range). At frames: n >= 5 has episodes with >= 2 negative eigenvalues, so needed in practice.
  Write-up update deferred until thmg reports.
- DONE: thmg moonshot (docs/moonshots/thmg/REPORT.md). PROVED: Lemma D' (an episode directly followed by another
  halves the top), Theorem G' (original bound nX + (nX+1) sum U_r(X) holds; T + D <= nX), Theorem P4 (n = 4:
  <= 592X^2 + 860X + 177 macro-steps; decision polynomial in log beta modulo UG3 (unaudited) + Thm M, Lemma D, H5).
  Gaps noted: UG3 needs timelike f' (spacelike start, conjectured +2 log2 B + 1); solver's certify_tail loop not
  polynomial (least-m rule is). Exact ACCEL-R n=4: 33,048 descents, <= 1.62(X+1) macro-steps, X up to 2567.
- Write-up: Remark 8.15 (G', r=3, ugr general-r items, evidence), new Section 8.7 "The descent in rank four"
  (Lemma 8.16, Theorem 8.17, Theorem 8.18), status table, final remarks. 44 pages.
- LAUNCHED (user: "Lets try to prove it in the general case"), two agents:
  * outside (docs/moonshots/outside/): prove Lemma O' (Lorentzian SLP crossings outside H^{r-1}) => UG for all
    nondegenerate Lorentzian GCMs; characterise quivers with one-negative-eigenvalue Euler form (polynomial for them).
  * hisig (docs/moonshots/hisig/): >= 2 negative directions: Hilbert metric (McMullen), Lorentzian subsystems along
    the SLP, structure at frames (Perron/axis), alternative descent orders, or counterexamples.
- PAUSED (user request): outside and hisig agents stopped shortly after launch. Resume later from their NOTES.md
  (docs/moonshots/outside/, docs/moonshots/hisig/) or relaunch with the same prompts.
