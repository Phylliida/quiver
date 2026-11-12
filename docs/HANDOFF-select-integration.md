# Handoff: put the polynomial-time selection (SELECT) into Python, Rust and JS, then the write-up (2026-11-12, noon)

The user (Scott Neville) asked: "let's put the poly time algorithm into the js and py and rust code, then write those
into the writeup". We wrote this file before compacting the session.

## Status update (2026-11-12 afternoon, after compaction)
- Python SELECT integrated and validated: commits aa48fdd, 613f9c2 (details in docs/conjP-journal.md). New helpers in
  mutation_acyclic.py: chordless_cycle_basis, winding_order (polynomial; audit2 fix 5 via rational solve +
  Bellman-Ford), orientation, linear_extension, flip_potential, perron_vectors, sign_test, certify_tail, late_filters,
  _select; ExactOrder(dominance=False). Validation scripts: docs/moonshots/integration/select/.
- Write-up Section 8 committed (dc6a079).
- Rust/WASM and JS ports delegated to two agents (journals: docs/rust-auto-port-journal.md, jsport/JOURNAL.md).

## Background (all committed)
- Overnight summary: `docs/OVERNIGHT-2026-11-12.md`. Running journal: `docs/conjP-journal.md`.
- Selection moonshot: `docs/moonshots/select/REPORT.md`, with code in `select/code/` (`select_lib.py`,
  `decide_select.py`, `exact_check.py`, `compare_auto.py`).
- Its audit: `docs/moonshots/audit2/AUDIT.md`, which proves Lemma D with eps = -1 and lists 8 fixes.
- Earlier audit: `docs/moonshots/audit/AUDIT.md`. Other reports: `docs/moonshots/{descent,classes,window,forks,mh,geo}/REPORT.md`.

## The theorems
Assume B is connected and mutation-acyclic of wild type.
- **Theorem 1 (Conjecture U).** Exactly one class O+ of Lambda(B) passes the lambda_+ sign test, and exactly one class
  O- passes the lambda_- test.
  - Perron rule: put z^{O,+-} = ker(X_O + rho^{+-1} X_O^T), where X_O is the vertex-indexed companion of orientation O
    (X[x][x] = 1, X[x][y] = -b_xy if x ->_O y); then lambda_+-^O = X_O^T z^{O,+-}.
  - O+ is O0 with every edge between vertices of opposite sign in z^{O0,+} reversed. O- is the same with z^{O0,-}.
  - The proof needs Lemma D (now proved) and not Theorem M.
- **Theorem 2 (uses Theorem M).** The classes with G(sigma) != empty are exactly O+ (+) cut(J), for J the initial
  segments of V_tr = {x : z+_x z-_x < 0} ordered by r_x = |z+_x / z-_x|. There are at most n+1 of them, and
  O- = O+ (+) cut(V_tr).
- **Lemma D** (proved in audit2).
  - Statement: the right chi_0-dual basis d of the c-vectors of a seed t, relative to Q_Sigma, satisfies
    d_k = -[lift of T_{t,k}] in mod H v H[1], where T_t is the cluster-tilting object of t (rooted at H[1]).
  - Proof ingredients: Fu-Keller arXiv:0710.3152, Sec. 6 (Prop 6.2, Thm 6.3(a,b), Sec. 6.6, read with right modules,
    i.e. kQ^op); the anti-equivalence Psi = tau^{-1}D; NZ C = G^{-T}.
  - Check: A2 with b12 = 1 gives g1 = (-1,1) and U^{-T}g1 = (-1,0).
- **Consequence.** Prop signstable follows, so Lemma tau-shift is proved via the re-rooting argument in audit2.
  Hence Theorem B holds modulo Theorem M only.
- **New NO rules (rigorous, modulo Lemma D, without Theorem M).** If any of these happens, B is not mutation-acyclic:
  - z^{O0,+-} has a zero entry;
  - the Perron orientation is not in the flip class;
  - the Perron orientation fails its sign test.

## Algorithm (port `decide_connected_select` from `select/code/decide_select.py`)
0. If acyclic, YES. Run the cheap filters: vortex [Ne Thm 4.4] and 3-vertex subquivers [BBH, BMR]. Optionally run
   `combinatorial_yes` (YES fast path) as in the current auto mode.
1. Find lam0 in Lambda(B): winding 1 on oriented and 0 on non-oriented cycles of a chordless cycle basis. The
   prototype's `lambda_from_basis` uses DFS insertion. That is correct but not polynomial in the worst case.
   **Audit fix 5:** to be provably polynomial, solve for the winding targets on a Z-basis of H_1 (fundamental cycles),
   then use FN Thm 2.16's LP. The chordless basis is only a GF(2)-basis. If no lam0 exists, answer NO
   (Corollary cor:Lambda).
2. ExactOrder at lin_ext(O0).
   - Type 'none': NO.
   - Type 'unit': finite search if beta <= 2 (as in the solver, now up to isomorphism), else NO.
   - **Audit fix 6:** SELECT does not need strict dominance. The Schur-Cohn test's bit size grows exponentially; at
     YES inputs (H5) supplies strict dominance, NO answers rest only on Theorem 1, and YES answers are certified.
     Keep this in mind for the complexity claim.
3. Wild type: compute z = X^{-T} lambda exactly (`zpolys`: z_pos = U^{-T} lambda, mapped back to vertex labels) and
   apply the Perron rule for + and -.
   - Any status other than 'pass' (zero, notinclass, fail) gives NO (Theorem 1).
   - Flip potential check: `potential(B, O0, O)` by BFS.
4. Descents at O+ over the s-grid, interleaved with caps multiplied by 4 each round.
   - stuck/zero at n+1 grid values: NO (Cor cor:R2).
   - Obtuse, but not a connected slice chamber (acyclic_from_gamma fails or disconnected): NO. This is R1', from
     classes Thm 3(ii) plus audit gap 1, and it uses Theorem M.
   - Obtuse and triangular: certify at O+ with the smallest m >= 0 such that s^2 rho^(2m) lies in the tail of G(O+)
     (Lemma lem:gset; `certify_tail` tries m = 0, 1, ...). Then build the mutation path and verify: YES.
   - If certify_tail fails, the prototype raises an error (it should never happen).
   - The caps keep everything bounded. The current Python 'auto' uses uniform_caps.
5. Disconnected B: decide componentwise.

**Integration choice to make.** Either a new mode `orders='select'`, or a replacement of the class enumeration inside
'auto'. Keep a guaranteed fallback so the always-YES/NO property never depends on new code paths being bug-free.
Suggestion: in 'auto', after the filters and combinatorial_yes, run SELECT. If it decides, return. If it is
inconclusive (UNDECIDED, or the certify_tail failure that should never happen), fall back to the existing G-pruned
class search.

Validation targets (all must give 0 disagreements):
- `docs/moonshots/integration/validate_auto_results.jsonl` (619, with refs): `validate_cached.py`.
- `validate_big.py` (38025 rank 4 + 5304 rank 5).
- `fs7/` (1755 rank 7).
- Tails: triangle (1,2,2) plus paths of length 7-12. `select/code/compare_auto.py` has these; there, selection took
  0.2 s against 175 s at n = 15.

## Code locations and procedures
- **Python solver** `mutation_acyclic.py`. The auto pipeline is `_decide_auto`. Helpers: `lambda_classes`,
  `_lambda_element`, `in_lambda`, `chordless_cycles`, `g_set_nonempty`, `_order_task`, `descent_gen`, `walk`,
  `certify`, `vortex_filter`, `subquiver_filter`, `combinatorial_yes`, `fork_point`, `coxeter_candidates`,
  `canonical_form`, `finite_search`. Self-test: `python3 mutation_acyclic.py --selftest` (49 checks).
- **Rust crate** `rust/`.
  - The auto pipeline is in `rust/src/auto.rs`; finite search with canon_upper is in `src/lib.rs`.
  - Static binary: `cargo build --release --target x86_64-unknown-linux-musl`, then copy to `rust/dist/`.
  - WASM: `~/.cargo/bin/wasm-pack build --release --target no-modules --out-dir pkg --out-name mutation_acyclic`, then
    copy `pkg/mutation_acyclic.js` and `pkg/mutation_acyclic_bg.wasm` to `~/math/phylliida.github.io/wasm/`.
  - Strict parity check: `bash rust/tests/check_auto.sh BIN`. Before it, regenerate the Python refs with
    `rust/tests/run_py_auto.py` (knobs MA_AUTO_SKIP and MA_AUTO_LATE) when Python changes.
  - Node WASM test: `node rust/tests/run_wasm.js cases.jsonl`. Headless Chromium test: `rust/tests/cdp_quiver3.js`.
- **JS solver** `~/math/phylliida.github.io/js/mutationAcyclic.js` (BigInt port of the OLD all-orders algorithm).
  - `quiver3.html` uses WASM (auto) first and falls back to JS with orders 'all'. The JS crashes on "auto".
  - The JS needs the selection algorithm, plus whatever pieces of the auto pipeline it uses.
  - Do NOT modify `quiver.html`, and do NOT commit the phylliida repo.
- **Write-up** `writeup/acyclicity.tex`. Build twice with
  `/nix/store/pajfym4i57k7bswrl2nvkm824yhs74m2-texlive-combined-full-2025-final/bin/pdflatex`.
  - Section 7 has Theorem P (thm:P), lem:swap, cor:Lambda, lem:reject, prop:anyclass, cor:R2, lem:gset, rem:auto,
    ex:rotations. Section 6.6 has thm:depth, cor:6n4, prop:lowerbound. The status table is in the intro.
  - Neville/FN theorem numbers were verified by compiling their sources (scratchpad ne_build/fn_build). Use: Ne Def
    2.24, 5.1; Lemma 4.7, 5.8, 5.11; Thm 1.1, 4.4; Prop 3.21. FN Thm 2.14, 2.16; Props 4.4, 4.5; Def 5.2, 14.1; Thm 14.3;
    Cor 14.10; Alg 14.12.
  - Write-up TODO: a new subsection on selection, with:
    - Theorem 1 (unique passing class plus Perron rule) and Theorem 2 (chain), with proofs from select/REPORT plus the
      audit2 fixes 1-4 and 8;
    - Lemma D with audit2's proof;
    - the upgrade of Lemma tau-shift and Prop signstable (Theorem B modulo Theorem M only), applying audit2 fix 7
      (the re-rooting paragraph);
    - Algorithm SELECT and its complexity (fixes 5, 6);
    - the new NO rules;
    - updates to the status table (tau-shift no longer only sketched), the intro, and rem:auto/rem:impl;
    - a short remark that these came from the moonshot and were audited.

## Working conventions (from memory and the user)
- Run at most TWO subagents at a time, and queue the rest. We hit the weekly usage limit once overnight, so use agents
  sparingly.
- Journal in `docs/conjP-journal.md` before long steps.
- Commit at milestones in `~/math/quiver-mutation` (the user's standing request), ending messages with
  "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>". Other sessions (Lean, video) also commit there.
- Never commit the phylliida.github.io repo. Leave `quiver.html` untouched.
- Shell: use `command ls`, `command grep` and `command find` (the plain wrappers are broken).
- Label every claim proved, computed or conjectured, and make no novelty claims.

---------------------------------------------------------------------------------------------------------------------
# Part 2: Everything learned this session (2026-11-11/12), including all agents

Full texts are saved; this section is the index plus the key details.

## A. Write-up and theory, chronologically
1. **Exact implementation and golf version** (2026-11-11).
   - `mutation_acyclic.py` is exact: bigints, Q(rho) as integer polynomials mod h, rho isolated by Sturm, zero test by
     gcd, Schur-Cohn strict dominance, Gelfand window with dyadic interval matrices. It always answers YES/NO.
   - `mutation_acyclic_float.py` is the old float version.
   - `mutation_acyclic_golf.py` is the 200-line exact golf version, validated against exact on rank 4 (419) and rank 5
     |b| = 1 (268), 0 disagreements. It still uses the OLD all-orders algorithm.
2. **Theorem P (former Conjecture P), PROVED** (writeup §7, thm:P).
   - Neville's U_t = (A_t - B_t)/2, with A_t = C_t^T A_{t0} C_t [Ne Def 2.24, 5.1], equals C_t^T U_0 C_t.
   - Prop seedorder(a) makes this matrix unitriangular in the seed order.
   - [Ne Lemma 4.7] (same companion entrywise implies wiggle-equivalent) and [Ne Lemma 5.8, 5.11, Thm 1.1] give: the
     closure of every seed order is the totally proper cyclic ordering.
   - Positives-first ST orders are covered via [IS].
   - Numerics: 990 seeds n = 3..6; 1692 positives-first orders, all unitriangular.
3. **Cor cor:Lambda.** One order per class of Lambda(B) suffices (classes = acyclic orientations, i.e. orders modulo
   exchanging adjacent unjoined vertices). Lambda(B) empty implies NO. lem:swap: such exchanges keep seed orders.
4. **Example ex:rotations: Conjecture P' FALSE.**
   - P' said "n rotations of one lambda suffice".
   - Counterexample: B with arrows 0->1, 1=>2, 2=>0, 3->2, 4->3, i.e.
     [[0,1,-2,0,0],[-1,0,2,0,0],[2,-2,0,-1,0],[0,0,1,0,-1],[0,0,0,1,0]].
   - B is mutation-acyclic (mu_1 is acyclic) and lambda = (0,1,2,3,4) is in Lambda(B), but all 5 rotations give NO.
   - The family of triangles (1,2,2), (1,3,3), (2,2,1) with tails of length 2 or 3 behaves the same way.
5. **Cut-form remark.** Seed-order classes have the form O_G (B's arrows, with arrows from outside G into G reversed),
   where G = positive c-vectors.
6. **Lemma lem:reject.** n+1 bad grid values imply the order is not a seed order FOR THE SLICE QUIVER Q1. This is the
   audit-repaired form; the general form is FALSE, see audit item below.
7. **Prop prop:anyclass** (classes Thm 3(i)(ii), audited). Every class of Lambda(B) transports like a seed order:
   rotation = transvection T_x = I + e_x b_x, acting on the basis by moves.
8. **Cor cor:R2.** n+1 stuck/zero grid values at ONE wild class imply NO. Theorem M is not used.
9. **Lemma lem:gset** (window Theorem W(a), audited CORRECT).
   - Certify(U,Gamma,m) succeeds iff theta rho^{2m} is in G(sigma), where G(sigma) is a union of intervals with
     endpoints -lambda_-(e_k)/lambda_+(e_k), computed from lambda_+- alone.
   - Classes with G = empty never certify, so they are pruned.
10. **§6.6 thm:depth** (descent Theorem H').
    - Each greedy step lowers the total Brink-Howlett depth, so steps <= sum dp(w_a) - n.
    - It needs the max-decrease rule; in A2 another rule keeps D constant.
    - Lemmas fold and rays.
    - cor:6n4: T(B) <= (n(1+beta))^{6n^4}, with N'_* = n R_*.
    - prop:lowerbound: on the cyclic triangle (2,k,k+2), with seed order (0,1,2) and rho = 3+2sqrt2, the plain descent
      needs >= k/2 steps; all classes of Lambda need >= k/2 steps.
11. **Fixes in the write-up.**
    - Neville/FN theorem numbers were verified by compiling their sources.
    - "decide_proper" NO (the naive single-order properness test) is NOT justified by [Ne]: it differs from the FN
      wiggle-class notion on 11 of 5304 rank-5 samples, all of them NO; it agrees on rank 4 |b| <= 5.
    - The validation ground-truth bullet is annotated accordingly.

## B. Solver `mutation_acyclic.py`, default `orders='auto'` (`_decide_auto`)
**Pipeline:**
1. Vortex filter: In(v) or Out(v) cyclic implies NO [Ne Thm 4.4].
2. BBH Markov-triangle filter (cyclic, all weights >= 2, x^2+y^2+z^2-xyz <= 4) with [BMR] heredity.
3. combinatorial_yes: unfork at Warkentin points of return, then best-first plateau search (budget 400, M <= root M,
   non-forks).
4. lambda_classes: brute force over (n-1)! for n <= 8; for n >= 9, `_lambda_element` DFS insertion plus a
   source->sink flip BFS (Pretzel 1986 completeness). Empty implies NO.
5. Per class, ExactOrder with spectral data and grid cached by Coxeter polynomial. The cache is cleared per top-level
   decide: a shared refined Rho slowed long-running workers.
6. Skip classes with G = empty.
7. Interleaved descents (descent_gen, 32-step chunks) over (class, s); the n+1 drop rule; R2 gives NO.
8. Late filters after 4000 steps: 4-vertex subquivers (n >= 5) and Coxeter-polynomial candidates (n <= 5;
   branch and bound on Neville's M_Q = n - a1 = sum b_ij P_ij [Ne Prop 3.21], node budget 300k).
9. finite_search, now up to isomorphism via `canonical_form` (colour refinement plus individualization).

**Validation (0 disagreements everywhere):**

| Set | Quivers | Time |
|---|---|---|
| 419 stored + 20 hard rank 5 + 180 random n = 5..7, vs Rust full search | 619 | 1.7 s total, tmax 0.19 s |
| All rank 4 \|b\| <= 5, vs forks combinatorial decider plus Rust | 38025 | 34 s |
| Random rank 5 \|b\| <= 2, same reference | 5304 | 26 s |
| Rank 7 \|b\| <= 1, vs Rust | 1755 | Python 34 s, Rust 6 s |

- Former hard rank-5 cases (c4, c9, and [0,1,-1,1,2,-2,2,-1,-2,-1]) take under 0.2 s.
- Tail family with 1536 classes: 12 s. Without G-pruning, 384 classes took 375 s.

**Earlier pipeline pieces now superseded:** `'all'` (n! orders) and `'proper'` (heuristic; its NO is unproved) remain
available.

## C. Rust / WASM
- First port agent: `rust/`.
  - Exact BigInt, with a fast sign engine `src/fast.rs`: rigorous integer interval arithmetic with exact fallback.
    `MA_CHECK=1` re-checks every sign; 740k descent steps checked, 0 mismatches.
  - Static musl binary: a pure-Rust allocator fixes musl slowness; LTO.
  - WASM built with wasm-pack no-modules; quiver3.html uses it in a worker with JS fallback.
- Second agent: `src/auto.rs` ports auto exactly (same reasons, paths and stats as Python; CPython sort replay in
  g_set). Test knobs MA_AUTO_SKIP and MA_AUTO_LATE. Journal: `docs/rust-auto-port-journal.md`.
- I (main session) added canon_upper finite search in Rust; strict check_auto shows 0 diffs on all 6 sets.
- Timings: Rust auto runs the 619 set in 0.16 s and the 2160 random set in 0.49 s. WASM is about 1.8x native (32-bit
  limbs).
- The JS fallback in quiver3.html runs 'all'; the JS crashes on 'auto'.

## D. Moonshot agents (full reports in `docs/moonshots/<name>/REPORT.md`)
- **descent:**
  - H' depth potential (PROVED); T(B) to 6n^4; Theorem L lower bound.
  - Accelerated descent `code/acc.py`: extrapolates periodic runs with (E-I)^2 = 0. PROVED sound, ends at Pi_phi, at
    most D0-n iterations; 6-20 iterations on affine families (COMPUTED); poly(n, log beta) CONJECTURED.
  - Growth laws: steps about 0.75 (D0-n); min over the s-grid about the mutation-path length L.
  - Geometric-mean starting s is about the grid minimum.
  - Example: certifying |m| = 2 in the descent chamber, B = (-1,0,0,-1,2,-1), sigma = (2,1,0,3), s8.
  - Its "n+1 rule" as worded was FALSE (see audit).
- **classes:**
  - Transport T_x (PROVED).
  - Helix hypothesis (vertex x of class lambda corresponds to +-c^{k(x)} e_x): FALSE for n >= 3 (A3 path).
  - Local lambda_+ formula under flips: z_x -> -rho z_x (PROVED).
  - One descent at one class plus a period walk decides (PROVED, minor gaps); NO rules R1/R2.
  - Sign test equals the fixed point "O_mu = cut form of its own sign vector" (SIGNPASS: in NP, polynomial for bounded
    treewidth).
  - polydecide iteration: flat in the number of classes (n = 13 with 3072 classes: 3.6 s).
- **window:**
  - Theorem W: (a) lem:gset; (b) the shape of G; (c) for the Q1 class, some theta in G certifies at m = 0 (modulo
    Thm M, H5). The Gelfand window and the spectral gap are not needed for certification; NO answers still need the
    grid.
  - Candidate branch and bound via Neville M: c4 in 0.3 s instead of 60 s.
  - Caps from candidate quivers (floats in code).
  - Depth lemma for transjective c-vectors.
  - Filter coverage table on NO sets.
  - Normalisation claim "theta_{sigma1} = 1": FALSE (audit).
  - u-spread of transjective c-vectors <= diam(Q) periods: CONJECTURED.
- **forks:**
  - Literature with exact theorem numbers: Warkentin thesis Def 2.1, Rem 2.2, Lemmas 2.3/2.5/2.8, Thm 3.2, Cor 4.4/4.5;
    Ervin 2306.07502; FN long cycles 2304.11505; Ervin-Neville 2504.06573.
  - Unforking Prop U (U1-U5): entrywise non-increasing in mutation-acyclic classes; steps <= 1 + n(n-1)(beta-2)/(4(n-2)).
  - Rank 3 complete.
  - Forkless parts are usually infinite for YES classes; the right object is the plateau {M <= m}.
  - W-humps exist (the oriented 4-cycle D4). Every greedy potential has traps.
  - **Conjecture MH:** every X reaches Acyc through quivers with M <= M(X). Verified exhaustively for rank 4
    |b| <= 5, rank-5 samples and more.
  - Combinatorial decider `fdecide.py`: YES in ms; NO proved or NO* (conditional on MH). Plateau search is
    exponential in n.
  - Flagged the naive properness filter as unsound in principle.
- **mh:**
  - Conjecture G (geodesic monotonicity: closer neighbours have M <= M(X)) implies MH; stronger forms G'' and SK.
  - PROVED: G at forks, D1 (d <= 2), Lemma WF, rank 3, abundant acyclic classes, Theorem K (every class containing a
    key [Ervin Def 4.1], any rank).
  - Several FALSE variants.
  - About 80M-node exact balls (C++ in `mh/code/cpp`), 0 counterexamples.
  - Observation: abundant mutation-acyclic quivers are acyclic or forks (CONJECTURED).
- **geo:**
  - Audit of Theorem K/D1/WF: CORRECT, with 4 small fixes. (i) For q = 1 the acyclic pair is R, R~'; (ii) n >= 4 for
    Cor 5.3; (iii) d(Q) = d(Q~) via automorphism; (iv) the BMR08 number is unchecked.
  - PROVED: Lemma D2 and Theorem G3 (G for d <= 3; G'' and SK(1) for d <= 2); Lemma T1 (vertices unused by a geodesic
    span an acyclic subquiver); Shortcut lemma.
  - CONJECTURED: Conjecture H (implies G'' implies G implies MH); "D3" would give d <= 4; SFV and CV conjectures.
  - C(n) >= (n-3)/8 in d <= C(n)(M+1).
  - FALSE: the local form of H, and H for non-geodesic words.
- **select:** Theorems 1 and 2, the Perron rule, SELECT, new NO rules (see Part 1); prototype `decide_select`.
  - Tails n = 15 with 12288 classes: 0.2 s against 175 s (G-pruning).
  - NO inputs can have no one-signed class: (1,-2,0,0,-1,0,1,-2,2,-1,0,-1,0,2,1) and
    (0,0,0,-2,-2,0,-1,0,1,-2,2,-1,0,0,1).
- **audit (first):**
  - Everything relied on holds. FALSE: the descent n+1 rule as worded (the counterexample seed order has G = empty:
    B = (-2,-1,3,0,-1,1,1,-2,0,-1), sigma = (0,3,2,1,4)); the theta normalisation.
  - W(c) holds only for the Q1 class. H' needs the max-decrease rule.
  - Neville Prop 3.21 confirmed (3.23 was wrong).
- **audit2:** Lemma D proved (eps = -1); Theorems 1 and 2 CORRECT with minor gaps; SELECT polynomial with fixes; NO
  rules sound; Prop signstable, hence tau-shift proved. The 8 fixes are listed in AUDIT.md.

## E. Open problems (ranked)
1. Integrate SELECT (Part 1).
2. Write-up updates (Part 1).
3. Prove Conjecture H / D3 (G at d <= 4), or G in general, which gives MH and then the complete combinatorial algorithm
   poly(n)(2beta+1)^{n(n-1)/2}.
4. A polynomial bound for the (accelerated) descent; a bound on D0.
5. d <= C(n)(M+1).
6. Abundant mutation-acyclic quivers are acyclic or forks.
7. Port m = 0 certification (W(c)).
8. Bring the golf version up to date with Theorem P, filters and SELECT.

## F. Practical lessons
- Subagents cannot create files named REPORT.md or AUDIT.md. Tell them to put reports under a heading in NOTES.md and
  to give the full text in the final message; the parent saves the file.
- `pkill -f PATTERN` can match and kill the calling shell. Use `pgrep -f '^python3 script.py'` and kill by PID.
- The weekly usage limit killed 2 agents. Resume them from their NOTES.md.
- `docs/moonshots/tools/tp_classes.py` truncates sys.argv on import (a legacy hack): capture argv before importing it.
- A shared cached Rho accumulates refinement, so every later sign test gets slower: scope caches per call.
- For long validations, cache reference answers to a file (`validate_auto_results.jsonl`) instead of rerunning the slow
  Rust full search.
- The Rust full search (`--orders all`) can take more than 600 s on rank 6-7 NO inputs; auto settles these instantly.
- The old background tests (path recovery, large-entry YES, rank-5 |b| <= 2 exact vs float) died overnight without
  results (cause unknown). They are superseded by the auto validations.
- Neville ATP and FN COQ sources are in `docs/moonshots/tools/papers/`; compiled builds (with .aux label numbers) are in
  the scratchpad ne_build/fn_build.
