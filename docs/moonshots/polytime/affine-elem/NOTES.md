# affine-elem: audit of the elementary affine macro (prover round 13, prover-logs-12.txt l.246-332) -- running log

2026-11-28
- Read PROVER-PROMPT-AFFINE-MACRO.md, prover-logs-12 l.246-332, polytime/NOTES.md, code/reduce.py, gen.py.
- Observation: the prefix family q(t) = -b/b(d) + t v, v = p - l b/b(d), equals -f(t) for the round-9 'closed'
  ray f_i(t) = (1+lt) g_i - t p_i with g = b/b(delta) (sum delta_i g_i = 1, g > 0: an interior alcove point).
  So the elementary macro plays the restricted SLP with the NON-generic base point g = b/b(delta), b in {1,2}^n,
  ties broken by -eps*b, which is a left limit in t: q(t) - eps b is a positive multiple of q(t') with t' < t.
  => cross-check at large X: reduce.AffMacro.closed with g = b/b(delta) when it raises no Packet.
- Plan: affine_elem.py (exact, Fractions); tests: (a) exhaustion vs naive, (b) T-stop replay letter by letter of
  the prefix sort of q(tL)-eps b from the identity + recorded block, invariants; (c) random over types/levels/
  outside nodes + ties; (d) ra(t) vs direct positive sort from identity; (e) closed-macro cross-check; scaling.
- 23:34 affine_elem.py + test_elem.py written; 40-instance smoke run all ok (replay ok, closed same/packet). Launching std run seeds 0..3999.
- 23:37 std run seeds 0..3999 (out/std_0_4000.jsonl): 4000 instances, 0 fails/errors; replay ok 3963 (37 init-T), closed same 507 / packet 257, exhaust/dom states = naive 673. Added replay_ev (event-order replay checking prefix-family claims) and random-order naive at exhaustion. Launched run_tests.sh: std 10000, ties 5000, eqT 3000, closed 3000, bigX 1500.
- Ambiguities resolved (reading that makes the text correct):
  * positions = functionals, updated by right composition: q o s_i = q S_i, S_i = I - E_i A_C; a word [w1..wk] is the
    vector map s_w1 o...o s_wk; extended action (q,F) -> (q S_i, F + q_i e_i), stored as (S,R), (S1,R1)(S2,R2) =
    (S1S2, S1R2+R1).  Fired totals of the actual play F = p_C R, outside positions/height from F.
  * 'sort q - eps b': node i positive iff q_i > 0 or (q_i = 0 and b_i < 0), with b replaced by b o E after the shear
    pre-word E (b o E need not be positive; only lexicographic signs are used).  q(t) - eps b is a positive multiple of
    q(t') with t' < t, i.e. it is the LEFT limit; so prefix(t) counts the roots with event time < t.
  * shear orientation: W = refl(u) + refl(u'), u' = u + k delta, is x -> x - k(u,x) delta and q S_W = q - q(delta) k(u,.),
    i.e. +d for level -1.  To get q' = q - sum m_j d_j we pre-apply T_j^{-m_j} (inverse word = reversed word).
    m_j = round(c_j) (Python round: half-to-even; any nearest integer gives |eta| <= 1/2).
  * the n-1 conjugated images u_j: first n-1 independent ones in BFS order of the orbit of u modulo delta; the first
    discrepancy found in BFS (stored lift vs simple vector / one-step neighbour) is used.
  * N = ceil(H / min_i h_i) + 1 with the min over ALL r nodes (literal); U = floor((1+N D)/v(z)) + 1 (strictly greater).
  * bisection runs until (tR - tL) * Hsep^2 < 1 (literal: no early stop), Hsep = max(1, max_{z0: v(z0)>0} b(d) v(z0)).
  * final block: sort (q(tR) S_L, b S_L) lexicographically from the left prefix, least lex-positive index each time,
    every move applied to the actual state (asserted positive and affordable), flag tested after each move.
  * flag = (H <= 0) or T-position over all r nodes ('dom' = all r positions <= 0).  At U unflagged -> 'exhaust'.
  * power: 'matrix' = repeated squaring of the extended (S,R) matrices (literal); 'closed' = the same power via
    S^m = I - m delta(x)d, R_m = m R - C(m,2) delta(x)(d R) (exact identity since d(delta) = 0), used only to reach
    large X fast; both pass all checks.
  * count_letters (diagnostic only, not used by the algorithm) assumes every z0 + l delta is a root (true for the
    symmetric affine types; checked against the direct sort in every test).
- 23:50 matrix-power scaling run (out/scale_matrix.jsonl, X=25..200, 10 types x 4 cases, closed cross-check).
  exhaustive.py (all p_C in small boxes, 8 heights, 4 outside configs) running -> out/exhaustive.jsonl.
- 23:47 results so far (all 0 failures, 0 errors, 0 timeouts):
  std 0..3999: 4000 inst; std 100000..109999: 10000 inst (replay ok 9902, replay_ev ok 9902, closed same 1336 / packet 654,
  exhaust/dom == naive 1744 (also == random-order naive), ra-vs-direct 109444 comparisons);
  ties 5000 (pmax 1-2, many zeros, equal heights): replay/replay_ev ok 4995, critical event with >1 root 2044, final
  block >1 letter 1294, max event block 120 (= |Phi+(E8)| inside E8~, <= C(12,3) = 220);
  exhaustive 17263 (all p_C in boxes for A1~ (R=3), A2~, A3~ (R=2), D4~, A4~ (R=1); 8 heights incl. 7/2; 4 outside
  configs incl. weights -2, -3; plus p_C = c*(1..1) for all 16 types, forcing the second choice of b): all ok.
  Small packet example (closed macro raises Packet, elementary handles it): A2~ (3-cycle), p=(0,1,1), b=(1,1,1),
  l=2, v=(-2/3,1/3,1/3): e1, e2, e1+e2 all cross at t=1; h=(5,24/7,19/7), H=76/7 -> block [1,2], ends T, F=(0,1,2).
- 23:55 eqT 3000: 0 fails; 823 end at T with equality p_s h_s == H; T located in C 972 / outside C 1765 / both 93.
  Direct ra matrix-power vs closed-power: 240 comparisons (all 16 types, |q| up to 2^100), 0 mismatches.
- Scaling (out/scale_matrix.jsonl X=25..200 literal matrix powering; out/scale_closedpow.jsonl X=100..1600 closed
  power), log-log slopes over runs ending in T (summarize.py fits): bisections ~ X^1.0, ra calls ~ X^1.0; composes and
  bigint mults ~ X^2.0 with matrix powering (X bisections x X squarings), ~ X^1.0 with the closed power; max bit size
  <= 2.1 X (H = 2^X) / <= 3.1 X (negT: |p| ~ 2^X, H = 2^(2X)); play length 2^(0.94..0.99 X) (zero, negT), 2^(0.5X) (pos).
  Wall: E8~ X=200 matrix power 160-450 s; E8~ X=1600 closed power 78 s.  All closed-macro cross-checks same/packet.
- 23:48 closed 3000 (closed check on every instance, power random matrix/closed): 0 fails; closed same 2009,
  packet 960 = exactly the instances whose critical event has > 1 root; T in C 916 / outside 1241 / both 192;
  equality T 193.  Tail lengths vs the prover's tail bound (b = 1): observed max <= bound for every type
  (E8~ 151 vs 538, D8~ 70 vs 251, A8~ 46 vs 162).  Compact scaling table: out/scale_table.txt.
- 00:02 ALL CORRECTNESS BATCHES DONE: 32,500 random instances (std 4000+10000+4000, ties 5000, eqT 3000, closed 3000,
  bigX 1500 (X 16-22, plays up to 2.47e6 letters), heavy 2000 (3-5 outside nodes, entries up to -10, heights 1..1000))
  + 17,263 exhaustive = 49,763 instances; 0 failures, 0 errors, 0 timeouts.
  (a) 5617 exhaust/dom endpoints identical to naive (4944 also to a random-order naive); category exhaust-vs-T always
  agrees with naive.  (b) letter-by-letter replay ok 32,267 (+17,263 exhaustive), up to 851,380 letters; event-order
  replay ok 28,270 (+17,263).  (ra) 355,898 random-access vs direct-sort comparisons (+167,595 exhaustive), equal (S,R).
  (cl) closed macro (g = b/b(delta)): same 4407, packet 2108 (+ 864/798 exhaustive), 0 mismatches.
  Ties: tL exactly at an event 3890; queried point at an event in 25,078 instances; critical event with > 1 root
  10,741; executed final block > 1 letter 6787; T with equality 1555; T outside C 7042, inside 3599, both 682.
  Summaries: out/tests_summary.txt, out/exhaustive_summary.txt.
- VERDICT: no counterexample, no gap found.  Every claim tested held: uniqueness of the extended sorting action under
  signed pre-words (ra == direct), nested prefixes / zero-coordinate blocks / block bound (event-order replay),
  left-limit tie convention, flag monotonicity (no flag before the end in any replay), exhaustion at U for l<0,
  U bound for l>=0 (flag at U always set), separation bound (final block never empty/never > one event).
- 00:05 literal matrix powering extended to X=400,800 for A1~, A2~, D4~ (out/scale_matrix_big.jsonl; the last job,
  D4~ X=800 negT, may still be running): A1~ zero composes 50,722 (X=200) -> 200,789 (400) -> 643,185 (800), i.e. ~X^2;
  max bits <= 2X+O(1) (3X for negT); D4~ X=800 zero: 329 s, play length 2^796.9; all closed checks same/packet.
- Files: affine_elem.py (the macro), test_elem.py (random tests + checks), exhaustive.py, out_heavy.py, scale.py,
  summarize.py (tests | scale | fits), run_tests.sh; outputs in out/ (tests_summary.txt, exhaustive_summary.txt,
  scale_table.txt, scale_fits.txt, scale_full.txt).
