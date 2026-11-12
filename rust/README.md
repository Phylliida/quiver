# mutation-acyclic (Rust)

Exact decision procedure for mutation-acyclicity of quivers: a Rust port of `../mutation_acyclic.py`.
One crate builds a static command-line program and a WebAssembly module for `quiver3.html`.

* Default mode `auto`: the reference's `decide(B, orders='auto')` (write-up `writeup/acyclicity.tex` Section 7:
  Theorem P, Corollary cor:Lambda, Lemmas lem:swap, lem:reject, lem:gset, Corollary cor:R2, Remark rem:auto; and the
  polynomial-time class selection SELECT of Section 8 / docs/moonshots/select, with the class search as fallback).
  Also `all` (all n! linear orders: the bounded axis walk of Section 6, Algorithm 4') and `proper` (a heuristic).
* Exact: big integers, rationals and rigorous dyadic intervals with integer mantissas only; no floating point in any
  decision (f64 is used only to print elapsed time); every answer is YES or NO.
* Same answers, reasons, certificates, mutation paths and scheduler statistics as the Python reference, in all three
  modes: every sign in Q(rho) is evaluated in the reference's order, so every isolating interval is refined in the same
  sequence (including the reference's per-call caches, which share rho between orders with the same Coxeter
  polynomial, and the sequence of comparisons of CPython's sort).
* YES answers carry a mutation-path certificate (combinatorial search or finite-type search) or a c-vector certificate
  (Speyer-Thomas) plus the mutation sequence it yields; all are re-checked by an independent verifier (`verify.rs`).

## The `auto` pipeline (`src/auto.rs`)

1. NO filters: a vertex whose in- or out-neighbourhood has an oriented cycle ([Ne, Thm 4.4]); a mutation-cyclic
   3-vertex full subquiver (Beineke-Bruestle-Hille criterion, [BMR]).
2. YES fast path: unfork at Warkentin's points of return, then a best-first plateau search (budget 400); a YES here is
   a `mutation-path` certificate.
3. SELECT (polynomial time; stats `select = 1, tasks, steps`):
   * `winding_order`: one order of Lambda(B) from the target windings on a chordless GF(2) cycle basis
     (`chordless_cycle_basis`), solved exactly over Q in fundamental-cycle coordinates, then difference constraints by
     Bellman-Ford (audit2 fix 5). None => NO (Lambda(B) empty).
   * `ExactOrder::new_dom(.., false)` at the lexicographically smallest linear extension of its orientation: no
     Schur-Cohn test, only rho simple (f'(rho) != 0; audit2 fix 6). Type none => NO; unit => finite search if
     max |b_ij| <= 2, else NO.
   * Perron rule (Theorem 1): z^{+-} = X^{-T} lam_{+-} (`perron_vectors`); a zero entry, an orientation outside the
     flip class (`flip_potential`) or a failed sign test (`sign_test`) at O^+ or O^- => NO.
   * Descents at O^+ only, over the 2n+1 grid values, 32 steps at a time: n+1 stuck/zero outcomes => NO (Corollary
     R2); an obtuse chamber that is not a connected slice chamber => NO (R1'); otherwise `certify_tail` (least m >= 0,
     Lemma gset) gives the certificate. Late filters (step 6) after 4000 steps.
   * Inconclusive (all descents capped, or `certify_tail` failing, which never happens) => fallback, steps 4-7.
4. Fallback (stats `select = 0` followed by the class-search counters): one linear order per class of Lambda(B): all
   (n-1)! cyclic orders for n <= 8, otherwise one element by pruned insertion plus source-to-sink flips. Lambda(B)
   empty => NO. Per class: `ExactOrder` with spectral data and grid cached by Coxeter polynomial (`order::Ctx`, one
   per top-level call; spectral data keyed by (f, dominance)). Classes that are not wild, or whose G(sigma) is empty,
   are skipped.
5. Round-robin over the (class, grid value s) tasks, 32 descent steps at a time (`walk::Descent` is resumable).
   Stuck, zero and walk-without-certificate outcomes are bad: an order with n+1 bad outcomes is dropped; an order with
   n+1 stuck/zero outcomes answers NO (Corollary R2).
6. Late filters after 4000 steps: 4-vertex full subquivers decided recursively (n >= 5, same caches) and, for n <= 5,
   the Coxeter-polynomial candidates (branch and bound on Neville's M formula, node budget 300000; empty => NO).
7. Finite search if some class is unit and max |b_ij| <= 2; otherwise NO (Theorem D, Corollary 7.4).

## Command line

The shipped binary is `dist/mutation-acyclic`: one statically linked x86-64 Linux executable
(static-pie, musl, about 1.2 MB, no shared libraries, no data files).

    dist/mutation-acyclic '[[0,1,-2],[-1,0,1],[2,-1,0]]'
    dist/mutation-acyclic --upper=1,2,-2,0,-2,2        # b_12, b_13, ..., b_1n, b_23, ..., b_{n-1,n}
    dist/mutation-acyclic --upper=0,7,-110,-5,79,-379 --json
    dist/mutation-acyclic --orders all --upper=...     # all n! orders (Section 6); --orders proper: heuristic
    dist/mutation-acyclic --selftest                   # the Python self-test cases (49 checks; honours --orders)
    dist/mutation-acyclic --batch cases.jsonl          # one upper tuple per line -> JSON lines (test driver format)

`--orders auto` is the default. The report has the same layout as the Python one: answer, reason, time, acyclic
quiver, reflection class, order/m/s and c-vectors (c-vector certificates), mutation sequence, acyclic quiver reached,
and the independent certificate check. `--json` prints Python's `Result.to_dict()` structure (with the mode's
statistics). `--no-verify` skips the certificate re-check.

### Build

Rust 1.93 with the `x86_64-unknown-linux-musl` and `wasm32-unknown-unknown` targets.

    cargo build --release --target x86_64-unknown-linux-musl
    cp target/x86_64-unknown-linux-musl/release/mutation-acyclic dist/

`cargo build --release` gives a (glibc, dynamically linked) binary in `target/release/`. The musl build and the
WebAssembly module use `src/alloc_cache.rs` as global allocator (the pure-Rust `dlmalloc` with size-class free lists
in front): musl's own malloc made this allocation-heavy code 1.8x slower, plain dlmalloc 1.2-1.3x slower; with the
cache the static binary is as fast as the glibc build or slightly faster. The release profile (LTO, one codegen unit,
`panic = "abort"`, stripped) is about 13% faster than a plain release build (`--profile plain`).

## WebAssembly

    ~/.cargo/bin/wasm-pack build --release --target no-modules --out-dir pkg --out-name mutation_acyclic
    cp pkg/mutation_acyclic.js pkg/mutation_acyclic_bg.wasm ~/math/phylliida.github.io/wasm/

API (`src/wasm.rs`): `decide_json(B_json, orders, progress?)` with orders `"auto"` (also for `""`), `"all"` or
`"proper"` returns JSON text `{"result": ..., "paths": ..., "engine": "wasm"}` in the shape the page gets from the JS
solver (`MutationAcyclic.toPlain(decide(B))` and `toPlain(pathsOf(...))`, big integers as decimal strings), or
`{"error": ...}`. `progress(component, components, done, total, unit)`: with `all`/`proper` before each linear
order (unit `"linear order"`), with `auto` after each round of the scheduler (done = tasks finished or dropped, unit
`"descent task"`; SELECT reports its 2n+1 descents the same way). Also `report_text`, `selftest_ok` (both auto),
`engine_version`, and for the tests only `set_test_knobs(skip, late)` (the native MA_AUTO_SKIP / MA_AUTO_LATE;
`tests/run_wasm.js` passes them from its environment).

`quiver3.html` fetches `/wasm/mutation_acyclic.js` (as text) and `/wasm/mutation_acyclic_bg.wasm` once, compiles the
module, and starts each worker from a Blob made of the JS solver, the wasm-bindgen glue and a small boot function;
the compiled module is posted to the worker (`wasm_bindgen.initSync`). The WebAssembly engine runs `auto`. If anything
fails (no WebAssembly, fetch error, file://, a panic inside the module) the worker uses the JS solver
(`js/mutationAcyclic.js`, which also runs `auto` with SELECT since 2026-11-12; `?maorders=all` or
`window.MA_ORDERS` selects `all` for either engine), and the result panel says which engine ran. `?maengine=js` in the page URL (or `window.MA_FORCE_JS = true`) forces the JS engine. Cancel terminates
the worker. The panel shows the mutation sequence and the acyclic quiver reached for every certificate kind
(acyclic input, mutation path from the combinatorial or the finite-type search, c-vectors), re-checks the sequence
with the editor's own mutation, and explains NO answers with the solver's reason.

## Where the speed comes from

* `auto` itself: most quivers are settled by the filters, the combinatorial YES search or SELECT's Perron rule
  before any descent; SELECT then runs the 2n+1 descents of one class only (the class search, interleaved over all
  classes, is only the fallback).
* For large n: the uniform caps (millions of bits for n >= 15) are computed only if a descent entry reaches a
  rigorous lower bound for them (`Caps`); Sturm sequences and squarefree parts use primitive integer
  pseudo-remainders instead of rational remainders (the same sign variations and the same quotient as the
  reference); `strip_cyclotomic` does not build the cyclotomic polynomials of degree > n that it would skip.
* Long height descents go through `fast.rs`: the signs of the heights are decided from rigorous software dyadic
  intervals (integer 62-bit mantissa and integer exponent, directed rounding; no hardware floating point) and exact
  linear "midpoint sums" S_i = sum_j c_ij M_j, and the reference's refinement level is reproduced exactly: for
  p(rho) != 0 the reference stops at the first level k where its enclosure decides, i.e. where |p(rho)| > E with
  E = sum_{c_j>0} c_j (rho^j - x_L^j) + sum_{c_j<0} |c_j| (x_H^j - rho^j) (or the mirror sum), and these comparisons
  are made with rigorous bounds, falling back to the exact canonical evaluation when too close to call and to the
  reference `sign` when the sign itself cannot be separated from 0 (which also covers p(rho) = 0). A high-precision
  enclosure of rho (Newton steps verified by exact sign changes) supplies the deltas. The engine tolerates refinements
  of the shared rho by other orders between chunks. `MA_CHECK=1` re-runs every such sign through the reference on a
  copy of rho and asserts identical sign and level.
* `Rho::sign` first tries cached coarser levels (enclosures shrink monotonically, so a coarse decision implies the
  current one and nothing is refined, as in the reference).
* `refine()` takes the midpoint's side from the high-precision enclosure when it is fine enough.
* Window and Gelfand constants: floating enclosures with exact fallback, unnormalized rationals, cached
  level-dependent values; certificate search with checked i128 arithmetic.
* Finite-type search: states packed into a u128 (upper triangle in base 5) with parent pointers; same breadth-first
  order, keys and paths as the reference.

## Performance

### With SELECT (2026-11-12, afternoon)

Seconds per quiver as median / worst / total (median in ms), from the drivers' per-case `seconds` (decide() with the
certificate re-check, no process start-up): Python `tests/run_py_auto.py` (one process per set, sets in parallel on
a 64-core machine, load about 10), Rust `dist/mutation-acyclic --batch`, WASM `node tests/run_wasm.js`. The knobs are
the ones of `tests/check_auto.sh`; all three engines give identical answers, reasons, certificates, mutation paths and
statistics on every set. The last set (297 random connected quivers, n = 8..16, |b_ij| <= 2) is not a stored
reference; it was compared strictly as well. "Python / Rust" is the ratio of the totals.

| set | knobs (MA_AUTO_SKIP) | cases | Python | Rust (dist) | WASM (Node) | Python / Rust (total) |
|---|---|---|---|---|---|---|
| v619 (validation, n = 3..7) | - | 619 | 0.1 ms / 0.171 / 0.95 | 0.0 ms / 0.011 / 0.10 | 0.1 ms / 0.018 / 0.23 | 10x |
| r5b (rank 5) | - | 16 | 0.2 ms / 0.025 / 0.05 | 0.0 ms / 0.004 / 0.01 | 0.1 ms / 0.013 / 0.04 | 7x |
| rand (random, n = 3..10) | - | 2160 | 0.1 ms / 0.146 / 2.63 | 0.0 ms / 0.029 / 0.34 | 0.0 ms / 0.036 / 0.62 | 8x |
| skip (v619 + r5b) | vortex,sub3,comb | 635 | 2.1 ms / 0.139 / 1.81 | 0.1 ms / 0.007 / 0.14 | 0.3 ms / 0.013 / 0.31 | 13x |
| late | LATE=0; vortex,sub3,comb | 3035 | 0.9 ms / 0.139 / 5.20 | 0.1 ms / 0.007 / 0.35 | 0.1 ms / 0.016 / 0.66 | 15x |
| fsdyn (mutated Dynkin, n = 7..9) | vortex,sub3,comb | 84 | 2.3 ms / 0.027 / 0.36 | 0.1 ms / 0.001 / 0.02 | 0.4 ms / 0.015 / 0.06 | 22x |
| skipfb (fallback) | vortex,sub3,comb,select | 635 | 6.0 ms / 0.143 / 6.49 | 0.4 ms / 0.010 / 0.35 | 0.8 ms / 0.017 / 0.64 | 18x |
| latefb (fallback) | LATE=0; vortex,sub3,comb,select | 3035 | 0.4 ms / 0.146 / 13.27 | 0.0 ms / 0.009 / 0.75 | 0.0 ms / 0.016 / 1.30 | 18x |
| tails (n = 10..18) | comb | 27 | 126.2 ms / 0.641 / 5.04 | 6.9 ms / 0.016 / 0.20 | 10.9 ms / 0.031 / 0.36 | 25x |
| random n = 8..16 (scratch) | comb | 297 | 23.5 ms / 1.815 / 23.78 | 1.7 ms / 0.099 / 1.53 | 2.8 ms / 0.176 / 2.56 | 16x |

| n | Python (s, 3 orientations: min / max) | Rust (ms) | WASM (ms) | Python / Rust |
|---|---|---|---|---|
| 10 | 0.03 / 0.07 | 2.5 / 2.8 | 5.9 / 30.9 | 24x |
| 11 | 0.04 / 0.06 | 3.0 / 3.5 | 7.2 / 8.0 | 18x |
| 12 | 0.05 / 0.08 | 3.7 / 4.3 | 7.7 / 9.1 | 20x |
| 13 | 0.08 / 0.13 | 4.5 / 5.4 | 7.5 / 8.6 | 23x |
| 14 | 0.11 / 0.17 | 5.9 / 7.0 | 9.6 / 10.9 | 24x |
| 15 | 0.17 / 0.26 | 7.1 / 8.5 | 11.8 / 13.5 | 31x |
| 16 | 0.19 / 0.32 | 8.9 / 10.6 | 14.4 / 16.4 | 30x |
| 17 | 0.31 / 0.50 | 12.6 / 13.2 | 19.8 / 21.2 | 38x |
| 18 | 0.40 / 0.64 | 13.1 / 16.1 | 20.4 / 24.3 | 40x |

The triangle-with-tail family (cyclic triangle b01 = 1, b12 = 2, b20 = 2 plus a pendant path at vertex 2, the path
oriented 2 -> 3 -> ..., the reverse, or alternating; MA_AUTO_SKIP=comb so that SELECT certifies) is decided by one
class: winding order, Perron rule, 2 descents at O^+, then `certify_tail`. Before the output-neutral speedups listed
under "Where the speed comes from", Rust took 0.12-0.4 s at n = 18, nearly all of it in building cyclotomic
polynomials up to degree 2n^2 (0.3 s, first call per process) and the uniform caps (0.1 s); on the random n = 8..16
set it took 7.0 s in total, half of it in rational Sturm sequences.

### Before SELECT (class search, 2026-11-12, morning)

Seconds per quiver as median / worst / total, measured by the test drivers (decide() only, no process start-up;
"wall" = per-case process wall time), on a shared machine (load 10-17), 2026-11-12. The Rust and WASM drivers print
times to 0.1 ms, so their medians read 0.00-0.10 ms. All engines give identical answers, reasons, certificates and
mutation paths wherever both finished (the auto columns were compared strictly, including the scheduler statistics).

| set | cases | Python auto | Rust auto (dist) | WASM auto (Node) | Rust all (dist) | Python all (earlier runs) |
|---|---|---|---|---|---|---|
| selftest | 49 | 0.10 ms / 0.001 / 0.01 | <0.1 ms / 0.000 / 0.00 | 0.10 ms / 0.007 / 0.02 | 0.40 ms / 0.033 / 0.10 | 5.1 ms / 1.68 / 4.7 |
| disc | 4 | 0.15 ms / 0.001 / 0.00 | <0.1 ms / 0.000 / 0.00 | 0.10 ms / 0.013 / 0.01 | 0.15 ms / 0.002 / 0.00 | 3.6 ms / 0.12 / 0.12 |
| r4b2 (all rank 4, abs(b) <= 2) | 266 | 0.10 ms / 0.026 / 0.50 | <0.1 ms / 0.002 / 0.04 | 0.10 ms / 0.019 / 0.13 | 9.3 ms / 0.047 / 3.3 | 0.58 / 4.2 / 212 |
| r4b3 (random rank 4, abs(b) = 3) | 100 | 0.15 ms / 0.029 / 0.30 | <0.1 ms / 0.003 / 0.03 | 0.10 ms / 0.014 / 0.09 | 13 ms / 0.049 / 1.5 | 0.59 / 3.9 / 78 |
| r5 | 20 | 0.30 ms / 0.036 / 0.06 | <0.1 ms / 0.004 / 0.01 | 0.15 ms / 0.016 / 0.03 | 0.10 / 40 / 84 (wall) | 6.6 / >900 / >7240 (8 timeouts) |
| r5b | 16 | 0.20 ms / 0.027 / 0.06 | <0.1 ms / 0.006 / 0.01 | 0.10 ms / 0.011 / 0.04 | 0.09 / 40 / 104 (wall) | 5.6 / >600 / >2501 (4 timeouts) |
| v619 (validation quivers, n = 3..7) | 619 | 0.10 ms / 3.9 / 5.45 | <0.1 ms / 0.017 / 0.16 | 0.10 ms / 0.027 / 0.35 | 20 ms / >300 / >2866 (wall; 5 of 608 time out at 300 s) | - |
| rand (random, n = 3..10) | 2160 | 0.10 ms / 0.25 / 4.5 | <0.1 ms / 0.035 / 0.49 | <0.1 ms / 0.062 / 0.91 | - | - |

The previous shipped binary (all orders) took 105 s / 117 s in total on r5 / r5b (worst 51 s); `all` now takes
84 s / 104 s with identical answers and certificates. The seven rank-5 quivers that only the old Rust search had
decided (worst 51 s there, Python and JS > 600-900 s) are decided by `auto` in under 10 ms each (NO: vortex filter 5,
BBH triangle 1, Theorem D with no wild class 1). In the browser (Chromium, quiver3.html, button to verdict) the
Fomin-Neville quiver takes 53 ms with the WebAssembly engine vs 208 ms with the JS engine, and the rank-5 NO
`[0,1,2,-2,0,-2,2,2,0,0]` 53 ms vs 2.0 s.

## Tests

    dist/mutation-acyclic --selftest
    bash tests/check_auto.sh                          # auto vs stored Python references (9 sets, strict)
    cargo test --release --test auto_units            # building blocks vs Python (tests/data/auto_units.jsonl)
    cargo test --release --test select_units          # SELECT building blocks (tests/data/select_units.jsonl)
    target/release/mutation-acyclic --orders all --batch tests/data/cases_r4b2.jsonl > rs.jsonl
    python3 tests/data/compare.py tests/data/py_r4b2.jsonl rs.jsonl                  # old all-orders references
    node tests/run_wasm.js [--orders all] cases.jsonl > wasm.jsonl                    # WebAssembly under Node
    node tests/cdp_quiver3.js OUTDIR    # headless Chromium: quiver3.html, WASM (auto), progress, cancel, JS fallbacks

New references: `python3 tests/run_py_auto.py CASES [auto|all|proper] [timeout] > py.jsonl` (same format as
`--batch`, with the scheduler statistics), compared strictly by `python3 tests/cmp_full.py py.jsonl rs.jsonl`;
`python3 tests/gen_auto_units.py > tests/data/auto_units.jsonl`,
`python3 tests/gen_select_units.py > tests/data/select_units.jsonl`. `tests/data/py_*.jsonl` without `auto` come from
the earlier all-orders reference (answers unchanged; 9 r4b2 certificates differ since the reference now shares rho
between orders with the same Coxeter polynomial).

Knobs (native only): `MA_CHECK=1`, `MA_SLOW_DESCENT=1` (reference signs only), `MA_PROF=1` (phase timers),
`MA_TRACE=1`; for tests of `auto`: `MA_AUTO_SKIP=vortex,sub3,comb` (skip these early steps, so that the scheduler,
c-vector certificates and the finite search are reached; adding `select` skips SELECT and runs the fallback) and `MA_AUTO_LATE=N` (late filters after N instead of
4000 steps). `tests/run_py_auto.py` applies the same knobs to the reference by monkeypatching.

## Known limitations

* The finite-type search (reached when some class of Lambda(B) is unit and max |b_ij| <= 2) is a labelled search for
  n >= 7, as in the reference, and can visit tens of millions of quivers: three random rank-7 quivers with
  |b_ij| <= 1 take 21-104 s (up to 2.6 GB). Python is much slower there.
