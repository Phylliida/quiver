# polytime moonshot: REDUCE (round-9 UG strategy) implementation and tests -- running log

2026-11-28
- Read STOPPING-CONDITION Part A, prover-logs-8, writeup sec:ug / sec:rank4, thmg/xaccelr.py, ugr/affine.py, slp_aff.py.
- Plan: code/reduce.py = REDUCE over a generic height type (ints / Fractions / Z[rho] via XState ops).
  affine macro: 'naive' (fire positive C-nodes one by one; order 'least' or 'slp' with generic g) and 'closed'
  (prover §4: ray x(t) in the alcove model = SLP restricted to C with f'-positions -g; state at generic t by
  affine.AffineBlock.locate/apply (rounding + fold + Kac translation); first T by exponential search + bisection
  on t, final crossing found by explicit enumeration of crossing times; packets -> re-choose g).
- Observation: the prover's ray f_i(t) = (1+lt)g_i - t p_i is the SLP lambda_T = f' + T y restricted to C,
  reparametrised t = T/(1 - lT). So 'closed' must equal 'naive/slp' with the same g exactly.
- 18:43 T1 validate run: code/t1_validate.py -> out/t1_validate.jsonl (seeds 0..3999)
- 18:44 T1 result: 4000 games, 1509 affine macros closed==naive-slp exactly (all types A~1..A~8, D~4..8, E~6,7,8; l<0/=0/>0; exhausted/T_in/T_out), 0 errors, 10 naive caps. T2a run: code/t2_random.py -> out/t2_random.jsonl seeds 0..29999
- 19:06 affine.locate (pairing loop over all roots) too slow on E~8 at X=200; replaced by own locate: rounding in root lattice + numbers-game fold on the normalised point. Re-running T1 with it (out/t1_validate.jsonl overwritten).
- 19:07 T2b search launched: code/t2_search.py -> out/t2_search.jsonl seeds 0..799 (40 procs, background)
- 19:09 T3 n=4 launched: code/run_t3_n4.sh -> out/t3_{e1,e2,deep,hyp,rand}_n4.jsonl
- 19:10 T2b result (800 searches, r 3..8): phases/(X+1) <= 0.770 (X=60), 0.726 (X=480) ~ 1/log2(phi^2); steps/(X+1) <= 8.95 (r=7); REDUCE/SLP up to 19x. T2c launched: code/t2_salem.py -> out/t2_salem.jsonl (T_pqr, rank 9-10)
- 19:11 T3 n=4: e1 (5968 runs) and e2 (4680 runs) all agree with reference, 0 noprog, max 29 macro-steps. T2d launched: code/t2_ugr_same.py -> out/t2_ugr_same.jsonl
- 19:12 T3 n=4 batch done: 16800 runs (e1 5968, e2 4680, deep 2232, hyp 1152, rand 2768): all ends = reference, 0 noprog, 0 err, max 602 macro-steps, max mac/(X+1) 1.889, max REDUCE steps per episode 4. T2d: 9620 ugr games, REDUCE <= 2.57(X+1), phases <= 0.717(X+1).
- 19:12 T3 batch 2 launched: code/run_t3_all.sh (n=4 more seeds; n=5,6,7 all gens; n=8 e1/e2/rand) -> out/t3_GEN_nN_bSEED0.jsonl
- 19:13 T2c (64 searches on T_pqr / rank 9-10): T_{2,5,5} up to 30.9 steps/(X+1) (0.395 phases/(X+1), ~69 finite firings per phase), T_{3,4,4} 19.0; phases/(X+1) <= 0.717. Salem diagrams with affine sub-diagrams (T237, T245, T334...) end in 1-7 phases via one affine macro.
- 19:14 T2b' search (phases objective, ranks 4..10, entries {0,1,2}(+3 by mutation)) -> out/t2_search2.jsonl
- 19:14 T1b at frames (Z[rho] heights, macro='both'): e2 n=4 120 inst, 920 runs, 159 affine macros identical (max 7821 firings). Running deep n4, e2 n5.
- 19:15 T1b totals: deep n4 54 macros (max 84415 firings), e2 n5 352 macros: all identical; 0 caps, 0 errors.
- 19:15 T2a re-run with final code (simply-laced entry sets added): out/t2_random.jsonl (seeds 0..29999); earlier run kept as out/t2_random_oldlocate.jsonl
- 19:16 T2b' search2 (160, r 4..10, entries 0/1/2): phases/(X+1) <= 0.734 at X=480 (0.820 at X=60), steps/(X+1) <= 8.2.
- 19:28 T2a rerun (final code, +simply-laced sets): 30000 games 0 failures; steps/(X+1) max 18.19 (r=8, seed 5161, T_{3,3,4} tree), phases/(X+1) max 0.743; SLP max 3.09(X+1).
- 19:30 Write of REPORT.md blocked by harness (subagent may not write report files); report content returned to caller instead.
- 19:30 T3 all done: 205506 runs n=4..8, all ends = reference, 0 noprog/err/timeouts; max 688 macros, max mac/(X+1) 5.01 (n=8, X=7.6); REDUCE steps/episode <= 10; macros/T_cap <= 2e-30.
