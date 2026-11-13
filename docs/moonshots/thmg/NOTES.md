# Moonshot "thmg" — running notes

Goal: repair the episode count of Theorem G (accel moonshot) so that UG at ranks r < n gives a poly(X) descent at
rank n; with UG3 (ug moonshot) this gives rank 4. Labels: PROVED / COMPUTED / CONJECTURED / FALSE.
Code in code/, outputs in out/. Final report under "## REPORT" at the end.

## Journal

- 2026-11-12 start. Read accel REPORT/NOTES (ACCEL, R3, Theorem G, facts (a)-(d)), accelr.py, ug REPORT/NOTES
  (UG3 via SLP, T-positions, gap item 5, u7b example), writeup sec 3-4, 6.5-6.6, 8 (R1, Thm selectdecide, sec:ug,
  Remark ugstatus).
- KEY OBSERVATION (to be written up as Lemma D'): if an episode of a call ACCEL-R(I) is followed DIRECTLY by another
  episode of the same call (no thick step in between, call not finished), then its top reduction lowered h(y) by a
  factor > 2. Reason: the T-position is not dominant, so some sigma in S has p = (y', sigma) > 0, p h(sigma) >= h(y').
  If h(sigma) < h(y'): case 2 with y' bigger -> k >= 1 -> thick (fact (b)) -> next step thick, contradiction.
  So h(sigma) > h(y') (no ties in a positive pair). The macro-move of sigma by y' is not thick, which (Lemma 1/2)
  forces case 1 and h(sigma) - p h(y') > h(sigma)/2, i.e. p h(y') < h(sigma)/2. And h(sigma) <= h(y_start) because
  y_start was the top of I at the start of the episode and heights at each index never increase. So
  h(y') < h(y_start)/2: Psi drops by > 1 during that top reduction.
  => with D = #such episodes, T + D <= Psi_0 <= nX, and E_l <= E_{l-1} + T_l + D_l, E_l <= 1 + T + D <= 1 + nX.
  => Theorem G holds with the ORIGINAL bound nX + (n-1)(nX+1) max_{r<n} U_r(X). Next: write the full proof,
     check every hypothesis, then exact implementation.
- t0 (code/t0_float_check.py -> out/t0_float_check.jsonl; float ACCEL-R exactly as u7, seeds 0..2999): 30548
  descents (n = 3..10): Lemma D' holds in all (max h_end/h_start over directly-followed episodes = 0.4889 < 1/2),
  E_l <= E_{l-1} + T_l + D_l always, T + D <= Psi_0 always; 5447 descents have D > 0; up to 4 consecutive
  episodes; old bound E_l <= T + 1 fails in 74. (Float only: exploration; exact check below.)
- NEXT: exact ACCEL-R (code/xaccelr.py): exact thick search, SLP top reductions of any rank with closed-form A~1
  runs (rank-r version of ug Lemma 9 formulas), A~2 jump (ug Lemma 10, parametrised by rational u with
  mu(u) = q/g_d + u (q d + g_d p)/g_d), per-episode statistics and exact checks of Lemma D'.
