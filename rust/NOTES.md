# Rust port of mutation_acyclic — progress notes

## Current state
- 2026-11-11: started. Reading mutation_acyclic.py / mutationAcyclic.js.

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
