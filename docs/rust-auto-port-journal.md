# Rust port of orders='auto' — journal

## Current state
- 2026-11-12: started. Read mutation_acyclic.py (auto pipeline, lines 900-1180). Reading Rust crate.

## Plan
1. Read Rust crate (lib.rs, order.rs, walk.rs, quiver.rs, verify.rs, json.rs, main.rs, wasm.rs).
2. Implement in Rust: vortex_filter, bbh/subquiver_filter, fork_point, combinatorial_yes, chordless_cycles,
   in_lambda, _orientation_key, _lambda_element, lambda_classes, g_set_nonempty, coxeter_candidates (_det_int),
   descent as resumable state machine (chunks of 32), _decide_auto scheduler, caches scoped per top-level call.
3. CLI --orders auto|all|proper (default auto); wasm decide_json orders arg; JS adapter for mutation-path certs.
4. Tests: validate_auto_results.jsonl (619), rust/tests/data; 7 rank-5 old-Rust-only cases; timings.
5. Rebuild musl static + WASM; node + headless chromium checks.
6. README/NOTES.

## Log
- Read Python auto pipeline + Rust crate (lib.rs decide_connected, order.rs ExactOrder owns Rho, walk.rs descent_fast/ref,
  fast.rs Engine tolerates r.k changes). Python now shares Rho per Coxeter poly f (_spec_cache) and grid per f within a
  top-level decide (all modes). Plan: Rho -> Rc<RefCell<Rho>> + Ctx {spec cache, grid cache} per top-level call;
  resumable descent (struct with advance(chunk)); state-exact where cheap (CPython 3.12 binary-insertion sort for
  g_set_nonempty cmp sequence).
- COORDINATOR UPDATE: new one-class NO rule (Cor R2): per order count bad outcomes with val stuck/zero; when an order
  reaches n+1 -> NO "n+1 values of s end stuck or at a zero height at order %s (Corollary R2)". Walk-fail counts as bad
  but not R2. Mirror it. Re-check mutation_acyclic.py for further changes before finishing.
- 7 rank-5 old-Rust-only cases (at old report time): r5 [0,1,-1,1,2,-2,2,-1,-2,-1], [-1,-1,0,-2,0,0,2,2,-2,2],
  [0,1,-1,-2,-2,2,2,1,-2,-1]; r5b [-2,0,2,2,-2,-1,2,2,2,1], [2,2,1,2,1,-1,-2,2,-2,-2], [2,0,1,2,1,2,2,-2,2,-1],
  [1,2,-2,0,0,1,-2,1,2,0]; all NO (Rust). Long JS since confirmed 3 of them (r5 c2, c6; r5b c4). Dirs: scratchpad/r5, r5b.
- Backups of old artifacts: scratchpad/old/ (dist binary, site wasm+glue, quiver3.html.orig).
- Python auto reference runs started (scratchpad/auto/py/v619_part0*.out, r5b.out) via scratchpad/auto/run_py_auto.py
  (run_py.py format + stats; per-case SIGALRM timeout). Python md5 at start d0c93dfb...
- CPython 3.12 sort replica (count_run + binarysort) verified identical comparison sequence (scratchpad/auto/sortcheck.py).
- NOW: editing order.rs (Ctx spectral/grid cache, Rc<RefCell<Rho>>), walk.rs (Descent struct), new src/auto.rs.
- order.rs: Ctx{spec,grid,depth} + Spec enum; ExactOrder::new(b, order, ctx); grid(ctx). walk.rs: Descent struct
  (run(od, Some(chunk)) -> None at yields), descent() wraps it; descent_ref/descent_fast removed (MA_SLOW_DESCENT =
  no engine). NEXT: src/auto.rs + lib.rs (Orders::Auto, ctx threading, progress label) + main/wasm.
- 03:3x: auto.rs written, builds. Rust auto vs Python auto: v619 0 disagreements AND 0 path/cert diffs (reasons equal);
  r5b 16: same. Rust 0.24 s vs py 5.4 s on v619. Answers vs validation ref/auto and tests/data py_*/js_*: 0 disagreements.
  Started Python auto on 2160 random quivers (scratchpad/auto/rand.jsonl, py/rand_part0*.out). NEXT: MA_CHECK,
  MA_SLOW_DESCENT, determinism, all/proper modes, timings.
- Skip-knob test (MA_AUTO_SKIP=vortex,sub3,comb in Rust; run_py_auto.py monkeypatches the same): v619+r5b 635 cases,
  0 disagreements, 0 path diffs; exercises 280 c-vector certs, 18 finite searches, 23 R2.
- 7 rank-5 cases: auto NO for all (vortex / BBH / Theorem D), agree with old Rust.
- big random scan (scratchpad/auto/big*.jsonl, Rust only): rank-7 |b|<=1 cases hang in finite_search (unit class,
  beta<=2): Python also stuck there (faulthandler trace). Rust used 44 GB RSS -> KILLED. Fix: compact i8 keys +
  parent pointers in finite_search (same BFS order/result). No steps>=4000 (late filters) seen in 58k cases.
- tests/gen_auto_units.py -> tests/data/auto_units.jsonl (4498 lines) + tests/auto_units.rs: all building blocks match
  (cand 766, classes 491 incl 21 n>=9, comb/cycles/fork/sub3/vortex 544, gset 394, sub4 127): 0 mismatches.
- finite_search rewritten: base-5 u128 packed states, parent pointers (n<=11, entries<=2), else old big version.
  rank-7 fs cases: 104 s / 21 s NO (12/8 unit classes, finite search exhausts). Python would need hours.
- late-filter case found (skip mode): [-2,2,0,2,4,-3,-2,-1,0,0] steps 4480, sub4 late filter -> identical to Python
  (also under MA_CHECK=1).
- quiver3.html edited (CRLF preserved!): wasm orders 'auto', JS fallback 'all', progress unit label, maExplain uses
  reasons (unforking vs finite search; NO reasons), n>=6 warning only for JS engine.
- Strict comparisons (scratchpad/auto/cmp_full.py: answer, reason, kind, path, end, acyclic, m, s, cls, stats):
  rand 2160 (n=3..10, default mode) 0 diffs; late_set 3035 (MA_AUTO_LATE=0 + skip) 0 diffs; skip 635 0 diffs.
  Rust 'all' == current Python 'all' on r4b2 (0 path diffs); differs from OLD py_r4b2 only in s/cert for 9 YES (shared
  Rho grid) - answers same. WASM (node, pkg rebuilt with ~/.cargo/bin/wasm-pack) == Python on v619, r5b.
- run_batch: cls skipped for n>8 (reflection_class brute force was the 'hang' on n=9/10 in both drivers).
- dist/ rebuilt (musl static, selftest OK). NEXT: copy wasm to site, chromium test, timings, README/NOTES.
- proper mode == current Python proper (r4b3, 100, incl stats). r5/r5b: new 'all' answers+certs == old binary
  (sum 84 s / 104 s vs old 105 / 117 s); auto sum 0.18 / 0.15 s. v619 'all' per-case runs (scratchpad/auto/v619all, T=300).
- CDP test updated (rust/tests/cdp_quiver3.js): all PASS except a test-script compare bug (fixed). Chromium+http
  server still running (ports 9333 / 8765) - STOP THEM at the end.
- Timing runs: scratchpad/auto/tm/run_all.sh (sequential). NEXT: README/NOTES; copy test scripts + reference data to
  rust/tests; final wasm rebuild + CDP rerun; check python md5.
- Final WASM (pkg + site, md5 e28238ea...) == Python on v619, r5b, rand (node, run_wasm.js cls only n<=7 now).
  CDP test ALL PASS (18 checks) with final WASM; screenshot OK. Chromium + http server stopped.
- README rewritten (PERFORMANCE_TABLE placeholder to fill), NOTES updated, tests/check_auto.sh + references
  (cases/py_auto_{v619,r5b,rand,skip,late}.jsonl) in tests/data.
- fsdyn (mutated Dynkin n=7..9, skip mode, 49 labelled finite-search YES): Python == Rust (84, 0 diffs).
- Timing table in README (scratchpad/auto/timing_table.py). MA_CHECK=1 on skip/late/rand stored refs: 0 diffs (engine
  ran: 31422 checked signs on the late case). MA_SLOW_DESCENT=1 on late: 0 diffs. cargo test: ok.
- dist md5 5aee417f... (static-pie, ldd: statically linked, selftest 49/49 in auto/all/proper). Site wasm e28238ea...
- DONE except final report. Python md5 unchanged (d0c93dfb..., includes R2).

## 2026-11-12 (afternoon): port of SELECT (Python aa48fdd + 613f9c2) to Rust
- Python md5 at start 23ba9002... Scratch: scratchpad/rust_select/. Python refs regenerating into
  scratchpad/rust_select/py/ (run_refs.sh, same knobs as check_auto.sh).
- SELECT ported (auto.rs: bfs_tree, chordless_cycle_basis, winding_order, orientation, linear_extension,
  flip_potential, perron_vectors, sign_test, certify_tail, late_filters, select; order.rs: Ctx spec key (f, dominance),
  ExactOrder::new_dom, R kept for sq == 0; walk.rs: certify_at). First run: 0 diffs on all 6 sets + 2 new fallback sets
  (skipfb, latefb: MA_AUTO_SKIP=...,select; run_py_auto.py monkeypatches _select). tests/select_units.rs (1739 units,
  n up to 24): 0 mismatches.
- Coordinator: Python 19f15b0 (dominance=False requires f'(rho) != 0). Ported in Ctx::spectral; regenerating ALL refs
  (Python md5 2a5e3b11...).
- 19f15b0 refs: 12 skip / 14 late cases changed s (extra sign refines rho), answers same; Rust 0 diffs on 9 sets
  (added tails). Committed f7adb07. NEXT: extra random n=11..16 skip-comb set (scratch), MA_CHECK/MA_SLOW_DESCENT,
  musl + WASM builds, node/CDP tests, timings.
- extra set (scratch extra/cases_big.jsonl, 297 random n=8..16, MA_AUTO_SKIP=comb): Rust == Python (0 diffs).
  dist rebuilt (musl static-pie, md5 27b2bee6...), selftest 49/49 auto/all/proper, check_auto 9/9 sets 0 diffs;
  MA_CHECK=1 / MA_SLOW_DESCENT=1 on skip/late/tails 0 diffs. NEXT: WASM.
- WASM: added set_test_knobs (auto.rs KNOBS thread_local, wasm.rs export, run_wasm.js passes MA_AUTO_SKIP/LATE and
  prints stats). Node (MA_JS = phylliida HEAD copy of mutationAcyclic.js, since another agent edits the live file):
  0 diffs incl. stats on all 9 sets. Site wasm copied (bg.wasm a5f550ee..., js 4f4c3c51...). dist 188b1a4d...,
  selftest 49/49 x3, check_auto 9/9 0 diffs. NEXT: CDP quiver3 test, timings.
- CDP: chromium must be started via the nix wrapper (/nix/store/91whh0...-chromium-151.../bin/chromium); the unwrapped
  binary dies (illegal instruction). cdp_quiver3.js updated for the SELECT era (rank-7 now R1'; progress from a rank-5
  late-filter case with 4032 SELECT steps; wasm cancel with MA_ORDERS='all'; JS engine now 'auto' in quiver3.html, so
  JS expectations / n! warning only with 'all'): ALL PASS (21 checks). Chromium + http server (9333/8765) stopped.
- Coordinator FYI: Python mutation_path now uses linked-list paths (output-neutral). NEXT: same in walk.rs (optional),
  timings, README table.
- Rust mutation_path already uses parent pointers (no change needed for the Python linked-list commit).
- Output-neutral speedups (profile of tails n=18 and random n=13..16): strip_cyclotomic skips building cyclotomics
  with phi(d) > n (0.29 s -> 0 at n=18); lazily computed caps (lib.rs Caps: exact uniform_caps only when an entry
  reaches 2^e_lg, rigorous log2 lower bounds; uniform_caps was 0.1 s at n=18, 2M-bit numbers); Sturm sequence and
  squarefree part from primitive integer pseudo-remainders (same counts / same monic quotient; 1.8 s -> 0.02 s on
  123 quivers). Tests: select_units.rs caps bounds n=2..16, integer vs rational Sturm/squarefree on 525 polys.
- Rebuilt: dist md5 61842afb... (static-pie, selftest 49/49 x3; all/proper outputs == previous binary on r4b2, r4b3,
  disc, selftest); site wasm b8c7f440... (js glue unchanged 4f4c3c51...); WASM node 9/9 sets 0 diffs incl. stats;
  check_auto 9/9 0 diffs; cargo test all pass. NEXT: commit, timings (fixed env splitting), CDP rerun, README table.
- CDP rerun with final WASM (b8c7f440...): ALL PASS (21); chromium/http server stopped.
- Timings (scratch tm/run_tm.sh, tm/table.py; fresh Python runs == stored refs): Python/Rust totals 7-25x on the
  check sets, 16x on random n=8..16; tails n=18: Python 0.40-0.64 s, Rust 13-16 ms, WASM 20-24 ms (40x). README
  Performance section has the new table (old table kept as "before SELECT").
- Potential Python issue noted (not changed): _select reads od.lp / od.lm of the selected orders without checking
  od.type (AttributeError if their spectral type were 'unit'/'none'; cannot happen when the flip class keeps f).
  Rust asserts the same condition. DONE except final report.
