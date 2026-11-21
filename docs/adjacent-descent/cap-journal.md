# CAP journal (step cap for is_mutation_acyclic_adj.sage)

Task: derive and prove explicit N(n,beta) so "after N steps return False" is a correct patch.

## 2026-11-20 start
- Plan: read user-impl/is_mutation_acyclic_adj.sage, writeup/acyclicity.tex (sec:explicit, caps, explicit, heights, axis, goods, depth, slicechamber), docs/adjacent-descent/{PROOF.md,journal.md,proof-journal.md,termination/}.
- Read: user adj.sage; writeup sec background, completeness (axis, transport, M, slicechamber, nostuck, descent), decidable (sizes, liouville, lower, heights, caps, explicit), depth (fold, rays, depth thm), proper, select. TERMINATION.md Thm 1 / Prop 1.2 (Case A finite window).
- Plan for proof: (1) particle argument: each step lowers sum of heights; each particle's root strictly decreasing height => distinct roots in R_H. (2) count R_H in slice basis Pi: ht_Pi <= H0/h_min. (3) lower bound h_min at s=2^{1/(2(n+1))} via norm argument in field K=Q(rho, s) of degree <= n(n+1)... need care: s^2 = 2^{1/(n+1)}.
- Next: inspect Sage eigenvector normalization (echelon: first nonzero entry 1) to bound heights of lambda_pm entries.
- Coordinator asks: also ENTRY cap E(n,beta) (return False when an entry > E), compare, and check geometric entry growth in loops D, E.
- Proof plan (worked out in head):
  * particle argument: visited roots in W={beta in P_psi: psi<=H0}; steps <= n(|W|-1); |W| <= C(floor(R)+n,n)-1, R=H0/h_min.
  * entries: beta = sum k_v g_v (g_v = L^{-1}pi_v), |beta|_inf <= R*G; G <= kV*A^{n-1}*R_fr via M^{-1} = V M^T D U^{-1} D (linear, not Hadamard).
  * circularity broken by aux delta-good s' = s*rho^{j/(2n+1)} (Lemma goods) + Lemma heights (h_*), then <= n wall crossings (factor kappa1 = 1+sqrt(2 Theta) in l1 each): R_fr <= R1 := kappa1^n * 2 Theta X1^{n/2+1} / h_*.
  * h_min at alg s: Liouville in K=Q(rho,2^{1/(n+1)}), deg <= n(n+1), on D*zeta = s^2 l(g) m_k1 +- m(g) l_k0: R <= 3X1^2 (3nG X1^2)^{n(n+1)-1}.
  * greedy: depth thm => steps <= sum ht(w_a) - n <= n(R1-1): no Liouville needed!
- Next: find simulator + certificates for D, E to measure entry growth.
- Writing cap/entry_growth.py: high-precision (mpmath) replay of user's first-found adjacent rule on D (U_m) and E (B_E, order (4,0,1,2,5,3)) at s=2^{1/(2(n+1))}; record max|entry| and min height per step; fit growth rate.
- entry_growth.py dps300: D: 2729 steps to 10^99 entries (avg 0.036 digits/step), plateau ~10^46 from step ~800 to ~1600 (long Euclid phase); E: 1157 steps to 10^100 (0.086 digits/step). Geometric on average, irregular (partial-quotient phases). Next: longer runs dps 1200 with profile every 100 steps (background).
- Long growth run launched in background (logs/entry_growth_dps1500.log). Now writing cap/sizes.py: log10 of all constants (a priori) for small n, beta.

## 2026-11-20 continuation (second author)
- Read journal, entry_growth.py, sizes.py, logs (dps1500 run finished: D 27706 steps to 10^500, 0.014 digits/step 2nd half; E 8102 steps to 10^500, 0.071 digits/step), user .sage, writeup background/algorithm/soundness/completeness/decidable/explicit/depth.
- Next: read writeup sec:select + sec:proper (anyclass, gset), TERMINATION.md §1, PROOF.md (adjacent descent facts), then write CAP.md.
- Read writeup sec:proper (anyclass: frame exists at EVERY order of Lambda(B)), sec:select (selectdecide, R1, gset), TERMINATION.md §0-1, PROOF.md.
- Verified plan details (in head): Sage normalization l_+ = a/a_k0, l_- = eps*b/b_k1 (a,b adjugate rows); sign rule => c_+c_- > 0; psi_s = const * psi^wr_{s~}, s~ = s*sqrt|c_-/c_+| in [s X1^{-n/2}, s X1^{n/2}] (Liouville on a_k0, b_k1). Aux s' = s rho^{j/(2n+1)}: H0' <= (s'+1/s') X1^{n/2} X1 <= 2 Theta X1^{n/2+1} = Hp. OK.
- Improvement: G <= sqrt(2Theta) A^{n-1} R1 (use l1 row norms of M^{-1} = frame coords, max |V_ik| <= sqrt(2Theta)), instead of kappaV = 1+sqrt(2(n-1)Theta). Will update sizes.py.
- D profile (dps1500): plateaus = subtractive Euclid phases (min height constant, max entry grows additively), irregular lengths 1000-7000 steps. Expect steps-to-cap ~ (digits) x log factor (heavy-tailed partial quotients).
- Launching background run dps 4500, maxsteps 200000, profile 2000 -> cap/logs/entry_growth_dps4500.log (to confirm sustained growth up to 10^1500).
- Background run alive (pid 59039). Now rewriting cap/sizes.py: G with kappaG = sqrt(2 Theta); add N_A = n((2E+1)^n - 1) (a priori steps under entry cap, any input), writeup N_*, E_*, N'_* for comparison, and steps-to-reach-E extrapolation for D (n=5,beta=3) and E (n=6,beta=2) from measured digits/step.
- sizes.py rewritten and run (kappaG = sqrt(2Theta)). log10: (5,3): R1 428, G 432, R 13616, E 14049, N 68081, N_gr 429; (6,2): R1 688, G 692, R 30271, E 30964, N 181626, N_gr 689. Leading orders in lg: R1 ~ n^4/2, R ~ n^6/2, N ~ n^7/2.
- Next: re-read current sizes.py, check background run, then write CAP.md.
- dps4500 run finished (1m44s): D 45692 steps to 10^1500 (overall 0.0328 digits/step; fitted 2nd half 0.0567); E 27570 steps to 10^1500 (overall 0.0544; fitted 0.0432). Growth irregular (Euclid plateaus) but not slowing. Adding these rates to sizes.py LOOPS and rerunning.
- Idea to check: a True answer at ANY order sigma forces sigma to be a seed order (Thm A's seed t, Prop seedorder (a)-(c)) hence sigma in Lambda(B) (Thm P) => patch never changes a True answer at any order (wild case). Reading Thm P statement.

## 2026-11-20 continuation (third author: write CAP.md)
- Read journal. Plan: read sizes.py, entry_growth.py, logs, user .sage, writeup lemmas (goods, heights, liouville, caps, explicit, depth, seedorder, Thm A, Thm P, anyclass, select), then write CAP.md, checking each step; re-run sizes.py.
- Read user .sage, sizes.py, entry_growth.py, logs. Next: writeup labels (grep).
- Read writeup to sec:decidable start (Thm A, seedorder, transport, slicechamber, intermediate, nostuck, descent). Next: sec:decidable 836-1195.
- Read sec:decidable/explicit/depth. Next: sec:proper, sec:select (1195-1530).
- Read sec:proper, sec:select. Next: PROOF.md, TERMINATION.md §0-1, §9-10, TERMINATION-PROOF.md headers.
- Read PROOF.md, TERMINATION.md §0-1, §9.3, §10. Next: TERMINATION-PROOF.md §0-1, §5-7 (stopping rules).
- Read TERMINATION-PROOF §5-8 (Lemma 6.1: obtuse end => R_H finite). Next: rerun sizes.py; grep TERMINATION.md Lemma 2.4 (genericity at algebraic s).
- sizes.py rerun: matches journal ((5,3): E 10^14049, N 10^68081, N_gr 10^429; (6,2): E 10^30964, N 10^181626).
- Scan: ln E/ln(nA) max over beta (beta->inf worst): n=3 1092 (=1.50 n^6), n=4 4610, n=5 14651; so (nA)^{n^6} FAILS at n=3. Derived (by hand) rigorous closed form: ln E <= (n^6/2+1.5n^5+7.5n^4+3.75n^3) ln(nA) (n=3: 1385 >= 1092). Plan: use it in the one-line diff; verify numerically in cap/closed_form_check.py.
- Plan for "True at any order": True => final Gamma obtuse => theta (Gamma-coords) is a frame to Q_Gamma; also journal route via Thm A -> seedorder (a)-(c) -> Thm P -> anyclass. Both OK (checked in head; connectivity of Q_Gamma via Thm A + mutation invariance).
- Launching background run entry_growth.py dps15000 maxsteps 400000 profile 10000 -> cap/logs/entry_growth_dps15000.log (to test growth up to 10^5000).
- Background run started (log cap/logs/entry_growth_dps15000.log). Now writing cap/closed_form_check.py: checks ln E <= c(n) ln(nA), c(n)=n^6/2+3n^5/2+15n^4/2+15n^3/4, and each intermediate inequality, on a grid.
- closed_form_check.py: 0 violations on n=3..30, beta up to 1e100; max (lnE/ln nA)/c(n) = 0.77 (n=3) .. 0.98 (n=30). Now adding closed-form cap Ebar=(nA)^ceil(c(n)) to sizes.py output (digits, steps to reach in D,E).
- sizes.py extended with Ebar column; rerun OK ((5,3): Ebar 10^22972; (6,2): 10^57143). Checking background log.
- Sage normalization (echelon, first nonzero entry 1) taken as assumption (S), as in TERMINATION.md §0 / TERMINATION-PROOF §8; not re-verified here. Now writing CAP.md (sections: summary, setting, constants, statements, proofs 1-6, True-at-any-order, sizes, loop growth, diff, status, appendix closed form).
- Drafting CAP.md structure in head; checking dps15000 log.
- Adding to sizes.py a heuristic cross-check (Levy + Khinchin: subtractive Euclid on a typical ratio; digits ~ 0.5153 per partial quotient, steps ~ k log2 k).
- Heuristic: 500/1500 digits predicted at 9.6e3/3.4e4 steps (measured D 2.8e4/4.6e4, E 8.1e3/2.8e4): same order. Steps to E heuristic: D 4.0e5, E 9.5e5. Now writing CAP.md (first full draft).
- CAP.md first draft written. Fixes: add dps1500 fitted rates (D 0.01404, E 0.07116) to sizes.py LOOPS (D range becomes 2.5e5-1.0e6); soften finite-type sentence; transport(b) normalization note.
- sizes.py rerun with 4 rates per loop: D 2.5e5-1.0e6 to E (4.1e5-1.6e6 to Ebar); E 4.4e5-7.2e5 (8.0e5-1.3e6). Editing CAP.md numbers.
- Re-reading CAP.md in full for correctness.
- Re-read §§0-5 of CAP.md; clarified connectedness remark. Now re-reading §§6-9, appendix.
- Fix appendix item 4 (= should be <=); align sizes.py docstring references with CAP.md numbering.
- CAP.md reviewed end to end; waiting on dps15000 run (check elapsed time).
- Checked: dps1500 and dps4500 logs agree at all 31 common profile points (D and E). Updating CAP.md wording.
- Monitor armed for dps15000 completion. Meanwhile: writing cap/frame_check.py — exact check of Steps 1-3 identities (U = M^T V M, M^-1 = U^-1 M^T V, visited vectors = N-combos of final basis with sum k <= H0/h_min, entries <= R G) on the writeup's YES examples (n=3 triangle, n=4 larger example) with the user's first-found descent.
- frame_check.py: ALL CHECKS PASSED on triangle(11,-4,3) [2 steps, R=153, max entry 8], rank-4 example [7 steps, R=447, max entry 237], triangle(12,2,10) [6 steps]. Adding to CAP.md §9 self-check.
- Decided not to idle-wait for the dps15000 run (output is block-buffered until exit; est. 30+ more min). Stopping it, removing its empty log/time files; §7 uses the existing dps1500/dps4500 logs only. Reproduce with: python3 cap/entry_growth.py 15000 400000 10000.
- Stopped dps15000 run (no output produced); removed its empty files and cap/__pycache__. Final: CAP.md complete.
