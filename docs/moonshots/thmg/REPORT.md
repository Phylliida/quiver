## REPORT

### Question
Repair the episode count of Theorem G (accel moonshot): fact (d), that two episodes of one call are separated by a
thick step, is false (ug item 5). Goal: UG at ranks r < n => poly(X) descent at rank n; with UG3 => rank 4.

### Results (labels)

**1. Lemma D' (PROVED; NOTES "Theorem G'").** If an episode of a call ACCEL-R(I) (top y_s at its start, y_e at
the end of its top reduction) is directly followed by another episode of the same call, then some sigma in
S = I - {y} has p = (y_e, sigma) > 0 and 2 p h(y_e) < h(sigma) <= h(y_s); in particular h(y_e) < h(y_s)/2.
Proof: the T-position is not dominant (the call continues, S is obtuse), so some sigma has p > 0 and
p h(sigma) >= h(y_e). If h(sigma) < h(y_e) this is case 2 for the bigger vector y_e, which is thick (accel Lemma
1(d), 2(a),(b)) - so the next step would be thick. Hence h(sigma) > h(y_e) (no ties in positive pairs); the
non-thick macro-move of sigma by y_e forces p h(y_e) < h(sigma)/2 (Lemmas 1-2); and h(sigma) <= h(y_s) since y_s
was a top of I and heights never increase.
So consecutive episodes DO occur (u7b reproduced exactly, x1), but each such episode halves its top vector and is
paid for by the potential Psi = sum log2(h_i/h_min) that also pays for thick steps.

**2. Theorem G' (PROVED, any n; = Theorem G with a correct proof).** Assume UG_r with bounds U_r (r < n), where a
top reduction is any sequence of compositions of case-1 firings ending at a T-POSITION (p <= 0, or some sigma with
p_sigma > 0 and p_sigma h(sigma) >= h(y)) - exactly the stopping notion and macro-step notion of ug UG3. Then
T + D <= Psi_0 <= nX (T thick steps, D directly-followed episodes), E_l <= E_{l-1} + T_l + D_l <= 1 + nX, and
   #macro-steps <= nX + (nX + 1) sum_{r=1}^{n-1} U_r(X)   (<= nX + (n-1)(nX+1) max_{r<n} U_r(X), the old claim).
Also PROVED: termination and end = Pi (Lemma B), every macro-step a composition of Lemma F / Lemma R moves, U_1 = 1,
U_2(X) <= 2X + 3 (Lemma U2). The conjectured weaker repair E_l <= (n-1)^{l+1}(T+1) is not needed.

**3. Corollary G4 / Theorem P4 (rank 4; PROVED modulo the unaudited UG3 and the writeup's dependencies).** For n = 4,
ACCEL-R with SLP top reductions (timelike f' for Lorentzian S; M1 single firings, M2 closed-form A~1 runs, M3 the
A~2 jump) reaches Pi_phi in <= 592X^2 + 860X + 177 macro-steps; at a frame and a delta-good grid value
X <= log2 R_* = O(log(1+beta)) (Lemma caps/heights, Theorem M); state vectors have entries <= E_*; each macro-step
costs poly(log beta) bit operations (positions p are pairings of two state roots; the f'-positions grow by a factor
poly(2^X) per macro-firing; binary search / bisection over poly-size rationals). Hence SELECT + ACCEL-R (capped
at that many macro-steps and at E_*), with the certificate at the least m with s^2 rho^(2m) in G(O+) (found by
comparison with the <= n endpoints of Lemma gset; m log rho = poly(L), entries of c^m <= (|pr| + rho Y_*) rho^m),
decides mutation-acyclicity of rank-4 quivers in time polynomial in log beta; YES certified; NO answers rest on the
results of Theorem selectdecide (Cor Lambda, (H5), [FST], Cor perronNO / Lemma D, Cor R2, Lemma R1, Lemma
certexists, Theorem M) plus UG3. Soundness: Theorem A, Lemma R1, Cor R2 apply verbatim (compositions of moves; at a
generic s ACCEL-R never stops before Pi); the depth cap of Theorem depth still holds.

**4. Gaps / audit findings.**
 (a) Fact (d) of accel Theorem G: FALSE (u7b; reproduced EXACTLY at the u7b grid value, x1: an episode ending
     'T-below' after 11 firings with h_e/h_s = 0.042, directly followed by another episode). Final bound unaffected
     (Theorem G').
 (b) UG3's H^2 arguments (Props 7, 8, Lemma 11(e)) need a TIMELIKE starting point f' (the proof uses f0 = Perron
     vector); ug/code uses g = h, for which f' can be spacelike when some a_ij >= 3. The proved bound applies to the
     SLP with timelike f'; implemented here as f' = sum c_i alpha_i, c > 0 rational with A c < 0 (then
     (f',f') = c^T A c < 0 automatically). (Spacelike f' very likely costs only an extra 2 ceil(log2 B) + 1:
     CONJECTURED, sketch in NOTES.)
 (c) ug Lemma 9 (binary search for A~1 runs) is valid in ANY rank: the union of the strip chambers along one ray of
     the cusp pair is convex (N(mu) is contained in N(lam) u N(lam') on segments), so the run predicate holds on an
     initial segment (PROVED, modulo tie-breaking at codimension-2 faces; exact checks never saw a violation). The
     same convexity gives the J-stretch for any affine parabolic J.
 (d) Splitting into macro-steps: a firing can belong to two maximal A~1 alternations; my decomposition is at most
     2x ug's count (polynomiality unaffected).
 (e) Theorem R3 (n = 3, ACCEL): re-checked, no gap ((iv) is the n = 3 case of Lemma D').
 (f) Certification: the solver's certify_tail loop (m <= 400) and the uniform window m_* (~1/sep) are not polynomial
     in log beta; the least-m rule of Algorithm select is (item 3).
 (g) n = 5 (UG4 territory, not claimed): rank-4 top reductions need jumps on A~2 sub-diagrams (Sturmian walks in a
     rank-2 cusp of H^3: up to 952 macro-steps without, <= 4 with, in 17650 descents). On synthetic rank-4 games a
     degenerate passage of the segment exactly through an A~2 cusp point (z isotropic) is not compressed (151981
     firings at B = 2^170); needs a closed form for the tie-broken walk (rank-4 analogue of ug Lemma 11(d)).

**5. Experiments (exact arithmetic unless noted).**
| script -> output | result |
|---|---|
| t0_float_check.py -> out/t0_float_check.jsonl (float, u7 setting) | 30548 descents n = 3..10: Lemma D' always (max h_e/h_s 0.4889), E-recursion and T + D <= Psi_0 always, up to 4 consecutive episodes, old bound E_l <= T+1 fails 74 times |
| x1_u7b_exact.py -> out/x1_u7b_exact.txt | u7b counterexample reproduced exactly (rules 'minh' and SLP); Lemma D' exact; ends = plain Descent |
| x3_slp_unit.py -> out/x3_slp_unit*.jsonl | synthetic games: 3000 x 2 gmodes (ranks 2-4), 2000 x 2 A~2 (budgets to 2^200), 1500 rank-4 with A~2 sub-diagram: fast (runs/jumps/stretches) = naive SLP in every uncapped case; A~2 jump = 1 macro-step; Lorentzian rank 3 <= 0.81(X+1) macros |
| x2_validate.py -> out/x2_{e1,e2,deep,hyp,rand}_n4.jsonl | n = 4: 4131 quivers, 33048 descents at O+ (log2 beta up to 3000, X up to 2567): 0 failures (fast = naive where uncapped (89 naive caps), end = plain Descent (11080, log2 beta <= 24) or exact ACCEL (21968)); Lemma D' 2486 checks, 0 violations (max h_e/h_s 0.494); <= 3 consecutive episodes; 43675 rank-3 top reductions all <= 3 macro-steps (up to 179231 firings compressed), 3835 with S of type A~2; max 34 macro-steps on e1/e2/deep, 654 on 'hyp' (alternations at |b| >= 3: Theta(X) thick steps); macros <= 1.62(X+1) always, <= 0.75(X+1) for X >= 32; <= 0.23 s per descent |
| x2_validate.py -> out/x2_e1_n3.jsonl | n = 3: 1518 descents, no consecutive episodes, <= 20 macro-steps |
| x2_validate.py -> out/x2_*_n5.jsonl, out/x2j_*_n5.jsonl | n = 5: 21600 descents without / 17650 with A~2 J-stretches, 0 failures, Lemma D' 0 violations; rank-4 top reductions up to 952 / <= 4 macro-steps |

Empirical constant (n = 4): macro-steps <= 1.62 (X+1) on every input tested; the quadratic term of Corollary G4
never shows (top reductions <= 3 macro-steps); the linear term is attained by thick steps (0.75 X on 'hyp').

### What is needed next
1. Independent audit of UG3 (ug NOTES Lemmas 1-11, Props 7-8), now the only unaudited input of Theorem P4; check
   (b) and (d) above against it.
2. Integrate ACCEL-R (code/xaccelr.py) into the solver's _select (drop-in like accel_solver.py; timelike f'; caps
   N_4(X_*), E_*), and replace certify_tail by the least-m rule.
3. n >= 5: UG4 (ugr moonshot). Implementation-side: J-stretches for all affine J (A~3, A~1 x A~1, D~4 ...) and the
   degenerate passage through a cusp point (4(g)).

### Proposed write-up text
In docs/moonshots/thmg/writeup_proposal.tex (status-table row; Section 8.5 closing sentence; Remark 8.15 items 3-4
and computed evidence; new Section 8.7 "The descent in rank four" with Lemma lem:consecutive, Theorem thm:accelr,
Theorem thm:rank4 and evidence; Section 10.4 Complexity). Reproduced in the final message.
