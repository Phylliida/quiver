# Proof journal: termination of the first-found adjacent descent (proof agent, 2026-11-20)

Rules: write plan/progress here BEFORE each tool call doing real work. New files only (proof/ subfolder
for scripts). Do not edit TERMINATION.md / termination-journal.md.

## Plan
1. |Z| = 2 at algebraic s = 2^{1/(2(n+1))}: field-degree argument (s*^2 in Q(rho, sqrt(alpha^2-4))).
2. Z = empty under first-found rule.
3. |Z| >= 3.
4. Write TERMINATION-PROOF.md.

## Log
- Read TERMINATION.md, user sage code, QUEUED brief, journal.md. Next: read tt.py/ff.py (first-found
  implementation) to fix conventions, then think about (1).

## Session 2 (relaunched proof agent, 2026-11-20)
- Read proof-journal, TERMINATION.md, QUEUED brief, journal.md tail, termination-journal.md tail, user sage.
- NEWS from counterexample agent (termination-journal): (S1) rank-5 U_m where first-found runs forever at
  the ALGEBRAIC s: forced K=0 Markov triple (Prop 2.5) because beta = e0-e1+e2 spans V0 = ker(c+1)
  (K = psi(beta) = 0 for all s; beta norm 2, not a real root). (U_a) rational-s first-found cex via pair
  mechanism at s=2. (S2) U_t at 28/25 times out at 4000 steps at every precision: candidate Z = empty run.
  => full claim at algebraic s likely FALSE; proof must assume e.g. psi_s has no rational zeros
  ("total genericity"), which at algebraic s <=> charpoly(c) in {f, f f*}.
- Worked out (by hand) step (1): nondegenerate |Z|=2 impossible at algebraic s (e=1 degree; e=2 => 2d=n+1
  => f palindromic, d even; sigma in Aut(F/K) gives sigma(s^2) = -s^2; embedding iota extending tau gives
  iota(s^2) = zeta s^2, zeta non-real; combine => zeta s^4 = +-1, contradiction). Degenerate case
  lambda_+-(x - mu y) = 0 needs mu in K (non-palindromic) / mu in K^+ = Q(rho+1/rho) (palindromic).
- Next: read tt.py / ff.py conventions, then quick look at S2 trace (is it Z = empty?).
- Writing proof/s2_trace.py: run first-found on S2 (U_t, s=28/25 and alg s) with trace; print move
  statistics, height limits, which particles move (Z = empty? which block?).
- S2 traced (dps 40, 3000 steps): pure alpha=2 translation at positions (2,3) with gap 2.65e-4 (finite,
  ~7600 steps). NOT a counterexample. Same "affine long-but-finite" as find815.
- Found: SUFFIX LEMMA (first-found): a* = min a used infinitely often => prefix frozen, prefix pairs never
  admissible, suffix evolves as an autonomous first-found run of the suffix block. So an infinite run
  yields an infinite first-found run of a block with ARBITRARY functional (psi restricted). Hence
  rank-3 states with arbitrary (rationally generic) functional matter. Testing numerically:
  proof/rank3_ff.py random rank-3 Gram (entries |.|<=6), psi = (1, sqrt2, sqrt3)-type random combos,
  first-found at dps 50/100, report long / precision-dependent runs.
- rank3_ff.py 3 4 400: 322 runs, all stall/obtuse, none long. Launched background ranks 3,4,5 (w3) and
  rank 3 (w8), logs proof/logs/. Next: sympy check of rank-3 identities; S1 algebraic facts.
- rank-3 identities verified (sympy): charpoly = (x+1)(x^2-mx+1), det A = -2(m-2). Next: S1 facts (sympy) +
  ff run at alg s, dps 40/80 (proof/s1_check.py).
- S1 facts verified: charpoly (x+1)(x^4-27x^3+88x^2-27x+1), ker(c+1) = Q(1,-1,1,0,0), A(b,b)=2,
  chi(b,e3)=chi(b,e4)=0 both sides; ff at alg s: 326/2159/2951 steps at dps 60/120/240 (precision-limited).
- Idea: rank-1 (Markov-type) blocks of rank k = line model (points x_i, reflection about a neighbour).
  Test first-found on rank-k rank-1 blocks G_ij = 2 l_i l_j, k = 4,5,6, random generic psi:
  proof/markovk_ff.py. Looking for Z = empty (heights -> K > 0) first-found runs.
- Random tests: ranks 3-5 general, rank-1 blocks k=3..5: all stall/obtuse (max ~1900 steps, precision
  independent). Rank-6 rank-1 block l=[-1,-1,1,1,1,-1] TIMEOUT 3000 at dps 40 AND 80: candidate Z=empty
  first-found run (precision-independent). Tracing it: proof/mk6_trace.py.
- mk6 timeout traced: alpha=2 translation, tiny gap (finite). No Z=empty first-found run found anywhere.
- PROOF FOUND (line model = rank-1 blocks, first-found, psi injective on M): y_i = (-1)^i l_i psi(gamma_i);
  bond = adjacent opposite y-signs; phase at first bond = translation + crossing, never interrupted;
  (F3) number of bonds non-increasing per phase (first-bond property); stable => only the first wall moves,
  +-1 per phase; wall eventually confined to interval J, neighbours W; carrier lemma: a phase whose larger
  modulus >= theta (late) makes the carrier win forever => wall leaves J, contradiction; so all values in W
  -> 0 but sum_W y is invariant and nonzero (TG). => terminates. Also Z=empty impossible (phase cost).
- Next: numeric sanity check of (F3), wall +-1, carrier = g - r: proof/line_model_check.py.
- line_model_check.py: all lemmas (a)-(d) hold on 3000 random configs (k<=7); K=0 triple runs to precision.
- ORCHESTRATOR (msg): unconditional claim false (Markov triangle with v=e0+e1+e2 in ker B, = my S1 class).
  Redirect to strongest TRUE theorem: (1) termination under conditions excluding psi-null norm-2 vectors
  in rank-1 blocks / chi_c = f; (2) a cheap sound stopping rule (sound at best-class orders) that makes
  the program halt.
- NEW THEOREM P (any rule!): if A|M is positive SEMIdefinite (M = Z-lattice), then psi vanishes on the
  nonzero lattice (1 - c_M)M. Proof: 1 - c_M = G^{-1}A in any unitriangular basis; Gram entries and
  A(z_j, x) take finitely many values (M/rad positive definite) => coefficients bounded =>
  psi((1-c_M)x) = sum a_j h_j -> 0. Rank-1 case: (1-c_M)x = +-2 l(x) W, W = alternating vector (the K-vector).
  => under TG, Z-lattices are indefinite (kills Prop 2.5 / S1 / orchestrator's mechanism, any rule).
- Checking PROOF.md for a depth/step bound at seed orders (for the stopping-rule question (2)).
- PROOF.md depth bound needs max-decrease rule and unknown depths dp(w_a): no computable cap for (2).
- Sanity check of Theorem P on S1 and on the orchestrator's example (proof/thmP_check.py): block lattice
  M = span(e0,e1,e2), (1 - c_M)M should be Z*2*W with W in V00 = ker h(c).
- thmP_check: S1 and orchestrator example both give (1-c_M)M = Z*2W with W spanning ker(c+1) = V00. OK.
- Stopping-rule answer (2): R1 (pair: A(x,y)=+-alpha>=3, psi(x)=mu psi(y)) and R2 (rank-1 subset S, |S|>=3,
  psi(W_S)=0, V00 cap M_S = Z W_S) both certify R_H infinite (formal pair / line-model sequences of
  reflections give infinitely many real roots of height <= H) => not Case A => original run can never end
  obtuse => answering NO is OUTPUT-PRESERVING (generic psi). R1 complete for |Z|=2, R2 for rank-1
  Z-regimes. Not complete for Z = empty / indefinite |Z|>=3 (open). R2' (any rank-1 triple => NO) sound
  via perpendicular categories [CB, Ringel] (flag dependency).
- Writing TERMINATION-PROOF.md now.
- ORCHESTRATOR (msg 2): refocus on the pipeline: descent only at SELECT's order O+. Open: Case B inputs
  passing SELECT. Read paper Thm select, Alg SELECT, Lemma R1, selectdecide (paper uses CAPS for halting).
- Assessment: SELECT's conditions are sign conditions on the initial frame + Lambda(B) nonempty; none of
  my arguments can use them; halting at O+ in Case B not provable with current tools. Strongest true
  statement: Theorem H (augmented program with R1 + R3): same answers whenever original halts, and halts
  unless the run has Z = empty or |Z|>=3 with A|span(Z) indefinite.
- Key self-contained fact: if a run ENDS OBTUSE at Gamma, psi > 0 on Gamma = simple roots of Q_Gamma, so
  R_H finite trivially (real roots in +-N Gamma, Kac) => R1/R2 certificates (R_H infinite) are
  output-preserving. R2'/R3 via IS Thm 4.1 + wide subcategories [CB93, Ri94]: every state on a braid path
  to an obtuse basis is an exceptional sequence of modules; PSD subset => Dynkin/affine Q'; affine
  component gives delta in (1-c_S)span(S)_Q with psi(delta) > 0.
- Writing TERMINATION-PROOF.md (sections: algebra, |Z|=2, Thm P, rank<=3, first-found, obstruction,
  stopping rules/SELECT, open, self-critique).

## Session 3 (resumed after usage-limit pause)
- termination-journal: D's quiver B_m stalls at SELECT's order, but kerB family at SELECT's order (n=6,7,8)
  gives many precision-dependent first-found runs with generic psi (dim V = 1, 2): likely D-type infinite
  runs at SELECT's order. So halting at SELECT's order is probably FALSE when V != 0; R2/R3 catch these.
- Writing TERMINATION-PROOF.md now (single write).
- TERMINATION-PROOF.md written: Thm 2.1 (|Z|=2, iota proof + Prop 9.5 identity re-verified), Thm 3.1
  (PSD vanishing lattices => psi((1-c_M)M)=0, any rule), Cor 3.2/Thm 3.3 (structure at algebraic s;
  V=0 => only Z=empty or indefinite |Z|>=3), Lemma 4.1 (suffix), Thm 4.2 (rank-one states terminate
  under first-found, all k), Cor 4.3, Lemma 4.4 (front pair, Z=empty), Lemma 6.1 + rules R1,R2,R2',R3,
  Thm 6.2 (answer-preserving; halts outside residual regimes). Log counts corrected (5452 + 322; 2399+1).
- DONE. Remaining: Question 1' (V=0: Z=empty / indefinite |Z|>=3), not provable with current tools.

## Session 4: patch goal (triple detector + R1 halts on every input?)
- Parallel agents just started (CAP.md, EVASION.md not yet written).
- NEW self-contained lemma: any rank-1 triple of state vectors forces R_H infinite (W contains
  translations v -> v + 2 l(v) r, r in the rank-2 radical L; psi|L injective => dense values, else kernel
  => infinitely many roots of bounded height). So the triple detector is answer-preserving WITHOUT CB/Ringel.
- PSD regimes: psi|R != 0 (else Z-heights take finitely many values), and psi vanishes on
  I = (1-c_M)M = {v : chi(R,v)=0} which contains R_0 = ker(chi|R) => chi|R != 0 => rank R >= 2. So a PSD
  regime with A-rank 1 is caught by the detector (any 3 Z-vectors), and the residual PSD regimes have
  A-rank >= 2, radical rank >= 2, |Z| >= 4, dim V >= 2.
- Tried: bounded-Gram recurrence for indefinite |Z|>=3 => psi|M in contracting eigenspace of an isometry
  of (M, chi_M); no contradiction (degree argument needs control of the field of g). Question 1' remains open.
- Writing section 10 of TERMINATION-PROOF.md.
- Section 10 appended (Lemma 10.1 self-contained triple soundness, Lemma 10.3 PSD constraints,
  Thm 10.4 patched program, Cor 10.5 dim V <= 1, patch table, Question 1''). Status list updated.
- DONE for this goal. Open: Question 1'' (Z=empty / indefinite |Z|>=3 without rank-one triple).
