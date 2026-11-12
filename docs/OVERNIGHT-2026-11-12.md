# Overnight summary, 2026-11-12

Everything below is committed in `~/math/quiver-mutation` (git log has the details). The write-up `writeup/acyclicity.pdf` now has 33 pages.

## Theory (write-up)

### Section 7, "Proper cyclic orders suffice"
**Theorem P (former Conjecture P), proved.** The closure of every seed order is the totally proper cyclic ordering.
- Proof idea: Neville's U_t = (A_t − B_t)/2 equals C_tᵀU₀C_t, which our Prop seedorder makes unitriangular.
- Then [Ne, Lemma 4.7] gives wiggle equivalence.

**Corollary 7.4.** It suffices to try one order per class of Λ(B). If Λ(B) is empty, the answer is NO.

**Example 7.7.** Conjecture P′ ("n rotations of one order suffice") is false. Counterexample: a triangle 0→1, 1⇉2, 2⇉0 with tail 3→2, 4→3.

**Lemma `lem:reject` (n+1 rule).** An order with n+1 bad grid values is not a seed order for the slice quiver Q₁. This is the audit-repaired form.

**Proposition `prop:anyclass` (from the classes moonshot, audited).** Every class of Λ(B) transports onto the root system like a seed order.

**Corollary `cor:R2`.** n+1 stuck or zero grid values at ONE class mean NO, without using Theorem M.

**Lemma `lem:gset` (Theorem W(a) of the window moonshot, audited).**
- Certify succeeds at exponent m iff θρ^{2m} ∈ G(σ), and G(σ) is computable from λ± alone.
- Classes with G(σ) = ∅ never certify, so they are skipped.

### Section 6.6, "A depth bound for the descent" (descent moonshot, audited)
- **Theorem `thm:depth`:** the number of steps is at most the total Brink–Howlett depth of the c-vectors.
- **Corollary `cor:6n4`:** T(B) ≤ (n(1+β))^{6n⁴}. The old bound was 8n⁵.
- **Proposition `prop:lowerbound`:** on the (2, k, k+2) triangles the plain descent needs at least (β−2)/2 steps.

### Fixes
- Neville and FN theorem numbers were verified by compiling their sources (labels taken from the .aux files).
- The old "naive proper order" NO test is now flagged as not justified by [Ne]: it differs from the FN notion on 11 of 5304 rank-5 samples, all of which are NO anyway.

## Solver: `mutation_acyclic.py`, new default `orders='auto'`
It always returns YES or NO; the guarantees are in Remark `rem:auto`. The pipeline:
1. NO filters: the vortex filter [Ne, Thm 4.4] and the triangle filter (BBH + BMR).
2. A combinatorial YES fast path: unfork, then a plateau search; a success is an explicit mutation sequence.
3. Λ(B) classes, with a fast flip-BFS construction for n ≥ 9.
4. G-set pruning.
5. Interleaved descents with the n+1 rule and R2.
6. Late filters: 4-vertex subquivers, and the Coxeter-polynomial candidates (Neville's M formula, branch and bound).

`orders='all'` (the old full search) is still available.

### Validation, all with 0 disagreements

| Set | Quivers | Time |
|---|---|---|
| Stored exact results + hard rank-5 cases + random n = 5..7 against the Rust full search | 619 | 6 s in total |
| All rank-4 quivers with \|b\| ≤ 5, against the forks agent's combinatorial decider (NO* checked by Rust) | 38,025 | 34 s |
| Random rank-5 quivers with \|b\| ≤ 2, same reference | 5,304 | 26 s |

- The hard rank-5 cases (c4, c9, and the ones that took more than 900 s) are now under 0.2 s each.
- Triangle-with-tail quivers with 1536 classes take 12 s; before the G-pruning, the version with 384 classes took 375 s.

## Moonshot reports: `docs/moonshots/*/REPORT.md` and the audit in `docs/moonshots/audit/AUDIT.md`

| Moonshot | Findings |
|---|---|
| **descent** | Depth potential; lower bound; accelerated descent (6–20 iterations on affine families; poly(n, log β) only conjectured). |
| **classes** | One descent at one class suffices. The right class is a fixed point of the sign test; exactly one class passes, which is conjectured and held in 328 of 328 tests. A selection iteration whose time hardly grows with the number of classes (n = 13 with 3072 classes: 3.6 s). The general complexity is open (it is in NP, and polynomial for bounded treewidth). |
| **window** | G(σ) gives m = 0 certification for the Q₁ class (W(c), modulo Theorem M, (H5)). Neville-M branch and bound for candidates: c4 in 0.3 s instead of about 60 s. Caps; coverage of the NO filters. |
| **forks** | Unforking is provably polynomial in β and monotone in mutation-acyclic classes. Rank 3 complete. **Conjecture MH**: every quiver reaches an acyclic quiver without exceeding its own max\|b\|; verified exhaustively for rank 4 with \|b\| ≤ 5. Under MH, an algorithm in poly(n)·(2β+1)^{n(n−1)/2}. |
| **audit** | Everything the algorithm relies on holds. Two claims are false: the descent agent's n+1 rule as worded, and the window agent's θ normalisation. Neither changes any decision. |

## Rust and WASM: done
- The auto pipeline, including R2, is ported to `rust/src/auto.rs`. It is the default in the static binary `rust/dist/mutation-acyclic` (1.2 MB, self-test 49/49) and in the WASM build used by `quiver3.html`; the JS fallback runs `all`.
- Rust and Python auto give identical answers, reasons, paths and statistics on the 619 validation quivers, 2160 random quivers (rank 3–10) and many targeted sets.
- Timings: Rust auto takes 0.16 s for all 619 (Python 5.45 s, now 1.7 s). The old all-orders runs took hours, with timeouts.

## Finite-type search, later the same night
- The Python `finite_search` now works up to isomorphism, using canonical forms (colour refinement plus individualization).
- All 1755 rank-7 |b| ≤ 1 inputs from the big random scans take 34 s in total, at most 6 s each. The Rust labelled search took up to 104 s and 2.6 GB.
- Cross-check against the Rust answers on all 1755: 0 disagreements (`docs/moonshots/integration/fs7/`).
- Rust has not yet been updated to mirror this: answers are the same, finite-search paths may differ.

## Later results
**Rust:**
- The finite search now works up to isomorphism, mirroring Python.
- The strict Rust/Python checks show 0 differences on all six sets.
- The 1755 rank-7 set takes 6 s and 14 MB in total; single quivers previously took up to 104 s and 2.6 GB.
- The static binary and the WASM build (copied to `phylliida.github.io/wasm`) are rebuilt.

**MH moonshot (`docs/moonshots/mh/REPORT.md`):**
- Conjecture G (geodesic monotonicity) implies MH.
- PROVED: G holds for d ≤ 2, at forks, in rank 3, and in every class containing a key (Theorem K, any rank).
- 0 counterexamples in about 80 M nodes of exact balls (rank 4/5) and in walks of rank 4–7.

**Selection moonshot (`docs/moonshots/select/REPORT.md`):**
- **Conjecture U is PROVED modulo Lemma D.** Lemma D says that the dual basis of the c-vectors consists of the classes of lifted cluster-tilting summands; it follows from NZ C = G^{−T} and Fu–Keller g-vector = index, but the sign convention has only been checked numerically.
- **Perron rule:** the passing class is obtained from one eigenvector z at one class, by reversing the edges between vertices of opposite sign. This is polynomial selection.
- The classes with G ≠ ∅ form a chain of at most n+1 nested cuts (this uses Theorem M).
- A new NO rule (Perron failure).
- On tails with n = 15 (12288 classes), selection takes 0.2 s against 175 s for G-pruning.
- It would also replace the sketched τ-shift lemma, giving Theorem B modulo Theorem M and Lemma D.

**Geo moonshot (`docs/moonshots/geo/REPORT.md`):**
- Theorem K, Lemma D1 and Lemma WF were independently audited: CORRECT, with 4 small fixes.
- **PROVED: Conjecture G holds for every quiver within distance 3 of an acyclic quiver** (Lemma D2 / Theorem G3); G″ and SK(1) hold for d ≤ 2.
- Lemma T1 (cluster category): the vertices never used by a geodesic span an acyclic subquiver.
- Conjecture H implies G″, which implies G, which implies MH. "D3" (H for words of length 3) would give G at d ≤ 4.
- 0 counterexamples to H on exact rank-4 balls (d = 3, 4) and about 1 M random geodesic words.
- In the bound d ≤ C(n)(M+1), the constant C(n) must grow with n.

**Interruption:** both agents were cut off once by the weekly usage limit (it reset at 11:00) and were resumed from their notes.

**Audit of the selection proofs (`docs/moonshots/audit2/AUDIT.md`), finished about 12:00:**
- No false claims and no serious gaps.
- **Lemma D is TRUE, with ε = −1, and has a complete proof**: Fu–Keller §6 (Prop 6.2, Thm 6.3) in right-module conventions, the anti-equivalence Ψ = τ⁻¹D, and NZ C = G^{−T}. The original proof had a convention slip: read literally it gives ε = +1, which the A₂ example refutes.
- Theorem 1 (unique passing class; Perron rule): CORRECT. Theorem 2 (chain of at most n+1 certifying classes, using Theorem M): correct, with minor gaps.
- SELECT is polynomial after two fixes: use ℤ-basis cycles for the FN linear program, and skip the Schur–Cohn test, whose bit size grows exponentially and which SELECT does not need.
- The new NO rules are sound.
- **Consequence: Lemma tau-shift is now proved (via Lemma D), so Theorem B holds modulo Theorem M alone.**
- Eight concrete fixes are listed.
- Independent tests: 11,700 + 10,800 Lemma D checks and 696 Theorem 1/2 instances, 0 failures.

No agents are running.

## Open questions and next steps
1. Prove MH. That would give a complete combinatorial algorithm with a much better bound.
2. A polynomial bound for the accelerated descent, or a poly(n, β) bound for D₀.
3. Polynomial-time class selection (the complexity of SIGNPASS).
4. Port SELECT (Perron rule) into the solver, with the audit fixes. It is polynomial selection and replaces the n! / class enumeration. Also port m = 0 certification and one descent at one class.
6. Write Theorem P′-selection (Theorems 1 and 2), Lemma D and the τ-shift upgrade into the write-up, with the audit2 fixes.
5. The golf version and the JS fallback still run the old all-orders algorithm.
