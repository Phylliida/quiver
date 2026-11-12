# JS port of orders='auto' (SELECT + fallback class search) -- journal

Task: port Python `_decide_auto` (mutation_acyclic.py at 613f9c2) to ~/math/phylliida.github.io/js/mutationAcyclic.js,
make 'auto' the default there, switch quiver3.html's JS fallback to 'auto', test against Python references.

## 2026-11-12
- Read: aa48fdd diff, HANDOFF-select-integration.md, mutation_acyclic.py (all), mutationAcyclic.js (all), Rust auto.rs
  (py_sort replay of CPython list.sort for g_set_nonempty), rust/tests/{run_py_auto.py,check_auto.sh,cmp_full.py,
  cdp_quiver3.js}, quiver3.html lines 3320-3520.
- Plan: (1) ExactOrder gets dominance flag + Python's spectral cache keyed (f, dominance) and grid cache keyed (f, n),
  cleared per top-level decide (depth counter, nested subquiver decides share caches) -- needed so that Rho refinement
  states (hence grid values s, gelfand/window, certificates) match Python; this also changes 'all' to match the current
  Python 'all' (which uses the same caches). (2) new: descentGen, chordless cycles, Lambda classes, filters,
  combinatorial_yes, coxeter_candidates, g_set (CPython sort replay), SELECT pieces, decideAuto, canonicalForm,
  finiteSearch up to isomorphism. (3) tests in jsport/.
- Implemented in mutationAcyclic.js: spectral() cache keyed (f, dominance) + GRID_CACHE keyed (f, n), cleared per
  top-level decide (DECIDE_DEPTH); descentGen (descent = run it); canonicalForm + finiteSearch up to isomorphism;
  combinations, chordlessCycles, inLambda, orientationKey, lambdaElement, lambdaClasses, bbhMutationCyclic,
  subquiverFilter (recursive decideBig), acyclicOn, vortexFilter, forkPoint, combinatorialYes, detInt (Python floor
  division), coxeterCandidates, pySort (CPython 3.12 count_run + binarysort replay), gSetNonempty, orderTask,
  chordlessCycleBasis, windingOrder (Q Gauss-Jordan + Bellman-Ford), orientation, linearExtension, flipPotential,
  perronVectors, signTest, certifyTail, lateFilters, select, decideAuto; decide() default 'auto', knobs
  opts.autoSkip / opts.lateFiltersAfter; progress(ci, nc, done, total, unit, steps).
- First run (refs at 613f9c2): selftest49, disc, tails, v619, r5b, rand, skip, late, fsdyn, r4b2, r4b3, r5: ALL exact
  (0 answer/reason/certificate/stats mismatches).
- Coordinator: mirror 19f15b0 (dominance=False requires f'(rho) != 0). Ported. Added knob 'select' (skip SELECT ->
  fallback class search) to JS and to jsport/run_py_auto_x.py (wrapper of run_py_auto.py); fb_* sets. Regenerating all
  refs.
- All 21 sets (12 plain + 9 fb_*, fb = SELECT skipped -> fallback class search) EXACT vs refs at 19f15b0: 0 answer,
  reason, certificate (kind/order/m/s/acyclic/path/end/cls) and stats mismatches. units.js (coxeter_candidates,
  late_filters, lambda_classes n>=9, winding_order, chordless_cycle_basis, canonical_form, finite_search): all agree.
- Found: triangle (2,k,k+2)+path, k=30000: OOM in mutationPath (paths copied per heap entry, O(L^2) memory, same as
  Python's path + [k]). JS now keeps parent-linked paths (identical output); k=30000 tail 3: 5 s, 400 MB.
- quiver3.html: JS fallback runs 'auto'; maOrders() (?maorders=all|proper, window.MA_ORDERS) for 'all'; slow warning
  only with 'all'; progress line shows descent steps. CRLF line endings preserved (file is CRLF!).
- big set (triangle (2,k,k+2)+path, k=1e3..1e4, late filters reached; rank-8 NO with heavy zero tests): exact; Python
  63.5 s vs JS 7.6 s. all_* sets (orders 'all', JS ExactOrder now shares the spectral cache like Python): exact.
- Headless Chromium (chromium 151, ports 9444/8876, servers stopped afterwards): jsport/cdp_quiver3_js.js, 21 checks
  ALL PASS (log in ref/cdp_quiver3_js.log). Note: for a 500-mutation certificate the page needs ~11 s after the solver's
  0.07 s (page-side plan/mutation-graph rendering; same for the WASM engine).
- Larger inputs: tree-like n = 25 quiver: JS 7.0 s vs Python 11.9 s (same answer); 70% of JS time is bgcd (Euclid on
  huge Fraction parts in Sturm sequences / qdivmod; Python's math.gcd is Lehmer). A Lehmer gcd would be the next
  speed-up; not done (outputs would not change).
- DONE. Site repo (phylliida.github.io) left uncommitted: js/mutationAcyclic.js, quiver3.html.
