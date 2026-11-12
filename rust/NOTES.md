# Rust port of mutation_acyclic — progress notes

## Current state (2026-11-12)
- The default mode is now `orders = auto` (`src/auto.rs`), a port of the reference's `decide(B, orders='auto')`
  (`_decide_auto` and helpers, including the one-class NO rule Corollary cor:R2 added on 2026-11-12). `all` and
  `proper` still work. CLI default `--orders auto`; WASM `decide_json(B, "auto" | "" | "all" | "proper", progress)`.
- State-exact port: the order of every sign evaluation follows the reference, including the per-call caches of spectral
  data (shared `Rho` per Coxeter polynomial, `Rc<RefCell<Rho>>` in `order::Ctx`) and grids, the round-robin scheduler in
  chunks of 32 steps (`walk::Descent` is resumable) and CPython 3.12's sort comparison sequence in `g_set_nonempty`.
  Result: identical answers, reasons, certificates, mutation paths and scheduler stats on every case compared
  (about 6500 quivers, see the table below), in all three modes.
- dist/ (static musl) and phylliida.github.io/wasm/ rebuilt; quiver3.html uses the auto WASM engine and still falls back
  to the JS all-orders solver. Detailed journal of this port: `../docs/rust-auto-port-journal.md`.

## Port of orders='auto' (2026-11-12)
What was added or changed:
- `src/auto.rs`: vortex filter, BBH 3-subquiver filter, fork points + combinatorial YES (budget 400), chordless cycles,
  Lambda(B) classes (brute force n <= 8; pruned insertion + source-to-sink flips for n >= 9), G(sigma) test, Coxeter
  candidates (checked i128 branch and bound, node budget 300000; BigInt leaf test), the scheduler with the n+1 rule,
  Corollary R2 and the late filters (4-subquivers decided recursively with the same caches for n >= 5; candidates
  for n <= 5, after 4000 steps). Test knobs (native only): `MA_AUTO_SKIP=vortex,sub3,comb`, `MA_AUTO_LATE=N`.
- `order.rs`: `Ctx` (spectral + grid cache per top-level decide, cleared like the reference's, including its
  10000-entry reset); `ExactOrder::new(b, order, ctx)`; the order's `Rho` is shared.
- `walk.rs`: `Descent` (resumable descent; `run(od, Some(chunk))` returns None where the Python generator yields);
  `descent()` wraps it. The old `descent_fast` / `descent_ref` are gone (`MA_SLOW_DESCENT=1` = never start the engine).
- `lib.rs`: `Orders::Auto` (default), progress callback `(component, components, done, total, unit)`,
  `finite_search` with packed base-5 u128 states and parent pointers (same BFS, same keys and paths as the reference;
  n <= 11), the old big-integer version kept for other inputs.
- `main.rs`: `--orders auto|all|proper`; `--batch` lines now carry `stats`; `cls` skipped for n > 8 (brute-force
  canonical forms over n! permutations made the test driver, not decide(), hang at n = 9, 10).
- `wasm.rs`: orders default "auto", 5-argument progress, `report_text` / `selftest_ok` use auto.
- quiver3.html (CRLF file; quiver.html untouched): WASM worker calls `decide_json(..., "auto", progress)`; the JS fallback
  gets "all" (the JS solver has no auto mode and would throw on it); progress shows the unit ("descent task" for auto);
  the explanation uses the solver's reason (unforking vs finite-type search for mutation-path certificates, the NO
  reason for auto); the n! warning only appears when the JS engine runs.
- Tests: `tests/auto_units.rs` + `tests/gen_auto_units.py` (building blocks vs Python, 4498 reference lines),
  `tests/run_py_auto.py` (reference driver with the same test knobs), `tests/cmp_full.py` (strict comparison incl.
  stats), `tests/check_auto.sh` (all stored references), `tests/run_wasm.js --orders`, `tests/cdp_quiver3.js` (updated).

Results (see README for the timing table):
- Rust auto vs Python auto, strict (answer, reason, kind, path, end, acyclic, m, s, stats): v619 (the 619 validation
  quivers) 0 differences; rand 2160 (n = 3..10) 0; r5b 16 0; skip mode (early filters skipped, exercises 280 c-vector
  certificates, 18 finite searches, 23 R2) 635 0; late mode (MA_AUTO_LATE=0 + skip) 3035 0; mutated Dynkin quivers
  n = 7..9 in skip mode (labelled finite search, 49 YES paths) 84 0; building blocks 0/4498. WASM (Node): v619, r5b,
  rand 0 differences. All stored references: `bash tests/check_auto.sh`.
- Answers vs validate_auto_results.jsonl: 0 disagreements with ref (2 TIMEOUT rows skipped) and with auto; vs the stored
  old Python / JS answers in tests/data (selftest, disc, r4b2, r4b3; js_r4b2): 0 disagreements.
- The 7 rank-5 cases whose only answer came from the old Rust search: auto answers NO for all 7 (vortex filter 5,
  BBH 1, Theorem D 1), each in at most 7 ms; Python auto agrees on all 7 (and 3 of them were since confirmed by long JS runs).
- `all` == current Python `all` on r4b2 (0 path differences). Versus the OLD stored py_r4b2.jsonl, 9 YES cases have a
  different grid value s / certificate (same order and reflection class): the reference itself changed (shared Rho per
  Coxeter polynomial). `proper` == current Python `proper` on r4b3 (100 cases, incl. stats).
- MA_CHECK=1 (fast engine vs reference sign and level) passes on v619 and on the late-filter case.
- Python bugs found: none.

Open issues:
- `finite_search` for n >= 7 (labelled search; reached when some Lambda class is unit and beta <= 2) can visit millions
  of quivers: three random rank-7 |b| <= 1 quivers took 21 s, 102 s and 104 s natively, up to 2.6 GB (the first version, with
  big-integer matrices as keys, reached 44 GB and was killed). The reference behaves the same (slower). A canonical form for n >= 7 would change
  paths but not answers.
- In default mode almost every YES comes from the combinatorial search (0 c-vector certificates in random
  quivers, ranks 3-10, about 91,000 default-mode runs); c-vector certificates, finite search and the late filters are
  exercised through the test knobs. Two random rank-5 quivers reached the late filters, both only with the early filters
  skipped ([-2,2,0,2,4,-3,-2,-1,0,0], [2,-2,-5,4,2,-2,2,1,0,5]: 4-subquiver filter after 4480 / 4320 steps).

## History: the all-orders port (2026-11-11)

## Plan
1. Read Python reference + JS port; understand algorithm & output shapes.
2. Write Rust crate (lib + bin + wasm feature).
3. Compare vs py_*.jsonl / js_*.jsonl on all cases_*.jsonl.
4. wasm-pack build, Node test, integrate into quiver3.html worker, headless Chromium test.
5. Timing table.

## Log
- 2026-11-11 21:55: read py/js/quiver3 integration. NEW REQUIREMENT (coordinator): CLI must be a static musl binary
  (cargo build --release --target x86_64-unknown-linux-musl), verify with file/ldd, selftest from it, put at
  rust/dist/mutation-acyclic, give path/size/build cmd in README + report. Profile: lto, cgu=1, panic=abort, strip (check speed).
- Key design facts: Rho state (level k) per ExactOrder must evolve exactly as in Python (every sign() call, short-circuit
  order, max-key first-max) because grid/gelfand/window values depend on it. Sign at coarse snapshot level that decides
  => current level decides (enclosure monotone), so multi-level sign evaluation is state-exact.
- Prior results: r5/ and r5b/ dirs hold per-case py/js outputs; 12 rank-5 cases time out (900/600 s) in both.
- 22:20: faithful port compiles (src/{arith,rho,quiver,order,walk,verify,json,lib,main}.rs). --selftest 49/49 (0.38 s vs py 5.2 s).
  --batch FILE mode writes run_js.js-format lines. Results in scratchpad/rust/rs_*.jsonl:
  selftest/disc/r4b2/r4b3: 0 disagreements and 0 path/cert diffs vs py AND js. But speed only ~1.2-1.5x JS on r4 sets
  (r4b2 17.2 s vs js 21.1 s). NEXT: profile (perf?) and optimize.
- 22:45: fixed Q::new gcd slowness for dyadic denominators (num-bigint binary gcd is O(bits) passes there).
  Profiling slow rank-5 case [0,1,-1,1,2,-2,2,-1,-2,-1]: ONE descent runs >20000 steps, alternating (i,j,al)=(4,1,2),(4,2,2)
  in a degenerate (all-2 Gram) triple; heights ~2^-3000, coefficients ~5000 bits, rho level k ~6000. Each sign
  call ~120us (canonical interval eval at level k). Subtractive-Euclid-like: #steps ~ ratio of heights.
  PLAN (in progress): src/fast.rs = fast exact sign engine for the descent:
   tier1 floating intervals (62-bit mantissa, directed rounding) of h_i(rho); tier2 fixed-point BigInt intervals at
   scale 2^f (f ~ k+96), updated incrementally; tier3 exact. Canonical-level decidability: lo_k = p(rho) - E_L with
   E_L = sum_{c>0} c (rho^j - xL^j) + sum_{c<0} |c| (xH^j - rho^j) (E_H symmetric); decided iff |p| > E. E from
   deltas computed with a high-precision rho (Newton + exact sign verification, Rho::hp_ensure). Ambiguous -> exact
   canonical eval; value interval containing 0 -> exact sign_reduced (handles zero / 48-refine quirk).
   State-exact because for nonzero values the final level = first level >= k where canonical enclosure decides.
   Debug: MA_CHECK=1 compares every fast sign with canonical on a cloned Rho (sign + level).
- 23:20: fast.rs engine WORKS: MA_CHECK=1 (fast vs canonical on cloned Rho, sign+level) passes selftest + 60 r4b2.
  Slow case [0,1,-1,1,2,-2,2,-1,-2,-1] now finishes: NO in 113 s (py/js > 900 s). Also refine() uses the hp enclosure
  for the midpoint sign (exact), deltas via (x-y)*sum x^a y^b in floating intervals. Next: profile more, window cache.
- 23:50: slow case 77-85 s. Profile: refresh (recompute enclosure from exact poly) 14 s of 38 s, update 16 s,
  exact_poly 5 s. NEXT: replace fl/fh enclosures by exact midpoint sums S_i = sum_j c_ij M_j (M_j = midpoint of
  rho^j at scale p): linear in the coefficients so updates are exact (S_i <- e(S_i - al S_j)), radius
  sum_j |c_ij| r_j from coefficient magnitudes -> no refresh at all; rescale only when p too small.
  WASM: pkg builds (wasm-pack --target no-modules); cached wasm-opt v117 needs --enable-bulk-memory etc flags.
- 00:10: midpoint-sum engine + floating coefficient enclosures: slow case [0,1,-1,1,2,-2,2,-1,-2,-1] NO in 32.5 s
  (py/js >900 s). MA_CHECK passes selftest + 60 r4b2. Long MA_CHECK stress run on slow case started in background
  (scratchpad/rust/check_slow1.err, 900 s timeout).
  NEXT: full test sets + timings; r5/r5b with timeouts; WASM integration in quiver3.html.
- (approx 23:10 local; earlier timestamps in this file are off) WASM integrated in quiver3.html (maLoadWasm: fetch glue
  text + compile module once; worker source = JS solver + glue + maWorkerBoot; module posted to worker; fallback JS
  with engine note; ?maengine=js / window.MA_FORCE_JS forces JS). wasm files in phylliida.github.io/wasm/.
  tests/cdp_quiver3.js headless Chromium: ALL PASS (wasm engine, progress+cancel, forced JS, fetch blocked, glue broken,
  same path both engines). tests/run_wasm.js: wasm under node, 0 disagreements on selftest/disc/r4b2/r4b3.
  musl static binary works (dlmalloc global allocator: musl malloc was 1.8x slower; now ~1.2x of glibc).
  release profile (lto, cgu1, abort, strip) is 13% faster than plain.
  NEXT: descent starts in reference mode, engine after 64 steps (most descents ~4 steps; engine setup ~40% overhead).
- window: floating-interval path for Lk/Uk/steps_above (exact only when too close), cached abs values as raw dyadics
  + F enclosures, int_inverse shared by window/certify, certify i128 fast path, gelfand raw rationals (no gcds).
  r4b2 4.7 s (py 212, js 21), r4b3 2.1 s. 0 disagreements everywhere so far.
- README.md written; dist/mutation-acyclic = static-pie musl build (1.1 MB), selftest OK from it.
- r5/r5b native runs launched: scratchpad/rust/run_r5_rust.sh DIR rs|wasm TIMEOUT writes DIR/cN.rs.{out,time}
  (NOTE: NixOS has no /bin/bash; run scripts with `bash script`). Do NOT rebuild target/release while it runs.
- r5+r5b native: ALL 36 finish (max 83 s); 0 disagreements where py/js finished. 11 cases timed out in py AND js
  earlier; launched long JS runs (2 h timeout, tag jsl) for those + wasm runs (P=4). Compare with
  `python3 rust/compare_all.py r5` (scratchpad). JS case [1,5,4,-3,-3,-3,1,2,-1,-1]: js 383 s, rust 0.53 s, same.
- dev build (CARGO_TARGET_DIR=target-dev) has int_inverse i128 path + Vec abs cache (r4b2 4.3 s); release binary in
  target/release is the earlier one used for r5 runs. Rebuild release + musl + wasm at the end.
- dev build: allocation-free F::from_z, term struct T (no Vec/BigInt clones per query), sign-specialized Iv::mul,
  per-H_i cached quick E bound -> slow case [0,1,-1,1,2,-2,2,-1,-2,-1] 18.9 s (was 32.5). MA_CHECK ok on selftest+60.
- FINAL BUILD (release, dist musl, wasm copied to site) = dev changes. rs2 (final native) on r5/r5b: all 36 finish,
  max 51 s, 0 disagreements; small sets rsF/wasmF: 0 disagreements, 0 path diffs (scratchpad/rust/rsF_*, wasmF_*).
  Long JS (jsl) finished 2 of 11 py/js-timeout cases (394 s, 532 s), agreeing. cdp_quiver3.js ALL PASS with final wasm
  (in-browser: FN Q wasm 106 ms vs js 207 ms; rank-5 NO 0.93 s vs 2.0 s).
  Running: wasm2 r5/r5b; MA_CHECK stress 2 (check_slow2.err); long JS. Then: fresh py/js small-set timings,
  timing_table.py (expects rust/rsF_*, rust/wasmF_*, rN/cN.{py,js,rs2,wasm2}), README numbers, final report.
- MA_CHECK stress runs (fast engine vs canonical every sign, sign+level): slow1 (15x20000-step checkpoints),
  [-1,-1,0,-2,0,0,2,2,-2,2] (22 checkpoints, k up to 10802): 0 mismatches (both ended by 900 s timeout).
- rank-6 sanity (rust/r6.jsonl, 4 cases): Rust == JS (0.64 s vs 4.7 s). --orders proper agrees with py on 8 cases.
- src/alloc_cache.rs: size-class free lists over dlmalloc, global allocator for musl + wasm32. musl static binary now
  as fast as or faster than glibc (r4b3 1.7 s vs 1.9 s; dlmalloc-only was 2.3 s); wasm ~12% faster. dist + site wasm
  updated. NEXT: final verification of dist binary on all sets (tag msl), wasm small sets + cdp, report.
- Final: dist binary + final wasm verified on selftest/disc/r4b2/r4b3 (0 disagreements, 0 path diffs); cdp ALL PASS;
  in-page wasm: [2,0,0,1,1,-1,-2,-2,1,0] 11.6 s, [-2,1,0,-1,1,2,-1,2,1,1] 4.7 s (py/js > 900 s). README has
  performance table. Rank-5 runs of final artifacts: tags msl (dist) and wasm3 in scratchpad r5/, r5b/.
  Long JS finished c9 (394 s), c14 (532 s), c7 (1575 s) — all agree with Rust.
- DONE (final). Final rank-5 runs of shipped artifacts (msl = dist static binary, wasm3 = site wasm): all 36 finish,
  0 disagreements (worst 51 s native, 103 s wasm). Long JS finished 4/11 (394-1608 s), all agree; 7 still running
  with 2 h timeout at report time (results in scratchpad r5*/cN.jsl.*; check with tests/compare_all.py).
  Test data + scripts copied to tests/ and tests/data/. Chromium + http server stopped. Nothing committed.
