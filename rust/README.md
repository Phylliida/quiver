# mutation-acyclic (Rust)

Exact decision procedure for mutation-acyclicity of quivers: a Rust port of `../mutation_acyclic.py`
(the bounded axis walk of `writeup/acyclicity.tex`, Section 6, Algorithm 4' and Remark rem:exactimpl).
One crate builds a static command-line program and a WebAssembly module for `quiver3.html`.

* Exact: big integers and rationals only, no floating point in any decision; every answer is YES or NO.
* Same answers, mutation paths, certificates and acyclic quivers as the Python reference and the JS port
  (the isolating interval of rho is refined in exactly the same sequence, so grid values, windows and
  certificates agree).
* YES answers carry a c-vector certificate (Speyer-Thomas) or a finite-type mutation path, re-checked by an
  independent verifier (`verify.rs`), and a mutation sequence to an acyclic quiver.

## Command line

The shipped binary is `dist/mutation-acyclic`: one statically linked x86-64 Linux executable
(static-pie, musl, about 1.1 MB, no shared libraries, no data files).

    dist/mutation-acyclic '[[0,1,-2],[-1,0,1],[2,-1,0]]'
    dist/mutation-acyclic --upper=1,2,-2,0,-2,2        # b_12, b_13, ..., b_1n, b_23, ..., b_{n-1,n}
    dist/mutation-acyclic --upper=0,7,-110,-5,79,-379 --json
    dist/mutation-acyclic --orders proper --upper=...  # faster; NO answers then rely on Conjecture P
    dist/mutation-acyclic --selftest                   # the Python self-test cases (49 checks)
    dist/mutation-acyclic --batch cases.jsonl          # one upper tuple per line -> JSON lines (test driver format)

The report has the same layout as the Python one: answer, reason, time, acyclic quiver, reflection class,
order/m/s, c-vectors, mutation sequence, acyclic quiver reached, and the independent certificate check.
`--json` prints Python's `Result.to_dict()` structure. `--no-verify` skips the certificate re-check.

### Build

Rust 1.93 with the `x86_64-unknown-linux-musl` and `wasm32-unknown-unknown` targets.

    cargo build --release --target x86_64-unknown-linux-musl
    cp target/x86_64-unknown-linux-musl/release/mutation-acyclic dist/

`cargo build --release` gives a (glibc, dynamically linked) binary in `target/release/`, about 20% faster than the
musl one. The musl build uses the pure-Rust `dlmalloc` allocator, because musl's own malloc made this
allocation-heavy code 1.8x slower. The release profile (LTO, one codegen unit, `panic = "abort"`, stripped) is
about 13% faster than a plain release build.

## WebAssembly

    wasm-pack build --release --target no-modules --out-dir pkg --out-name mutation_acyclic
    cp pkg/mutation_acyclic.js pkg/mutation_acyclic_bg.wasm ~/math/phylliida.github.io/wasm/

API (`src/wasm.rs`): `decide_json(B_json, orders, progress?)` returns JSON text
`{"result": ..., "paths": ..., "engine": "wasm"}` in exactly the shape the page gets from the JS solver
(`MutationAcyclic.toPlain(decide(B))` and `toPlain(pathsOf(...))`, big integers as decimal strings), or
`{"error": ...}`. `progress(component, components, order, orders)` is called before each linear order.
Also `report_text`, `selftest_ok`, `engine_version`.

`quiver3.html` fetches `/wasm/mutation_acyclic.js` (as text) and `/wasm/mutation_acyclic_bg.wasm` once, compiles the
module, and starts each worker from a Blob made of the JS solver, the wasm-bindgen glue and a small boot function;
the compiled module is posted to the worker (`wasm_bindgen.initSync`). If anything fails (no WebAssembly, fetch
error, file://, a panic inside the module) the worker uses the JS solver, and the result panel says which engine ran.
`?maengine=js` in the page URL (or `window.MA_FORCE_JS = true`) forces the JS engine. Cancel terminates the worker.

## Where the speed comes from

* Long height descents (the cases where Python and JS need more than 15 minutes) go through `fast.rs`:
  the signs of the heights are decided from rigorous floating intervals (62-bit mantissas, directed rounding) and
  exact linear "midpoint sums" S_i = sum_j c_ij M_j, and the reference's refinement level is reproduced exactly:
  for p(rho) != 0 the reference stops at the first level k where its enclosure decides, i.e. where
  |p(rho)| > E with E = sum_{c_j>0} c_j (rho^j - x_L^j) + sum_{c_j<0} |c_j| (x_H^j - rho^j) (or the mirror
  sum), and these comparisons are made with rigorous bounds, falling back to the exact canonical evaluation when
  too close to call and to the reference `sign` when the sign itself cannot be separated from 0 (which also covers
  p(rho) = 0). A high-precision enclosure of rho (Newton steps verified by exact sign changes) supplies the deltas.
  `MA_CHECK=1` re-runs every such sign through the reference on a copy of rho and asserts identical sign and level.
* `Rho::sign` first tries cached coarser levels (enclosures shrink monotonically, so a coarse decision implies the
  current one and nothing is refined, as in the reference).
* `refine()` takes the midpoint's side from the high-precision enclosure when it is fine enough.
* Window and Gelfand constants: floating enclosures with exact fallback, unnormalized rationals, cached
  level-dependent values; certificate search with checked i128 arithmetic.

## Tests

    dist/mutation-acyclic --selftest
    target/release/mutation-acyclic --batch cases_r4b2.jsonl > rs_r4b2.jsonl ; python3 compare.py py_r4b2.jsonl rs_r4b2.jsonl
    node tests/run_wasm.js cases_r4b2.jsonl > wasm_r4b2.jsonl                 # WebAssembly under Node
    node tests/cdp_quiver3.js OUTDIR    # headless Chromium: button, worker, WASM, progress, cancel, JS fallbacks

Debug knobs (native only): `MA_CHECK=1`, `MA_SLOW_DESCENT=1` (reference descent), `MA_PROF=1` (phase timers),
`MA_TRACE=1`.
