# Collatz in quiver mutation (Lean, standard axioms only)

A pair of 134-vertex quivers encodes the existence of a nontrivial positive Collatz cycle. See the
[construction and exporter](CYCLE-134.md). The cyclic-shift pair has 190 vertices and a 24-digit maximum.
The 198-vertex pair with 20-digit weights uses an order-four matrix to swap the two group copies.
See the [198-vertex construction and matrices](TWENTY-DIGITS.md), the [cyclic-shift construction](CYCLIC-SHIFT.md),
and the [period-two construction](SHORT-NORMS.md).

Source idea: external prover log `prover-logs/collatz quiver.txt`, lines ~529–1012. The soundness proof is the 1-D
analogue of our Aanderaa–Cohen argument (`WordProblem/BaseGroup`, `HNN`, `Tower`, `AanderaaCohen`).

| file | result |
|---|---|
| `Collatz/Map.lean` | `collatz n = if n % 2 = 0 then n/2 else 3n+1`; `natCast_mem_compOne_iff`: the undirected component of 1 under `2k ↔ k`, `2k+1 ↔ 6k+4` meets ℕ exactly in the integers that reach 1 |
| `Collatz/Base.lean` | 1-D base group `FreeGroup ℤ ⋊ Multiplicative ℤ` (`b_n = aⁿ b a⁻ⁿ`), affine maps, goodness |
| `Collatz/Group.lean` | HNN tower (t: `b_{2k} ↦ b_k`, s: `b_{2k+1} ↦ b_{6k+4}`), c-extension; `collatz_ac_main` |
| `Collatz/Presentation.lean` | `G_C = ⟨a,b,t,s,c \| 7 relators⟩` (`collatzRels`); **`isTrivial_collatz_iff : IsTrivial collatzRels [c, aⁿbaⁿ⁻¹] ↔ ∃ k, collatz^[k] n = 1`**; `[c,b] ≠ 1` |
| `Collatz/FiniteQuotients.lean` | **`finite_quotient_comm`**: every hom to a finite group kills `[c, b_n]` for every integer n (whether or not n reaches 1); `not_residuallyFinite` |
| `Collatz/Quiver.lean` | `collatz_quiver_iff'`: `(∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSource (collatzTarget n)`, **199 vertices** (two generators + SC1); direct 5-generator family 391; linear-time evaluator `collatzTarget_eq_fast` (entries ≈ 190 digits for n = 1) |
| `Collatz/QuiverSC2.lean` | `collatz_quiverSC2_iff` with SC2: **196 vertices** (`collatzSC2_size`) |
| `Collatz/Binary.lean` | binary spelling `W(0)=1, W(1)=a, W(n)=a^{n mod 2} t W(⌊n/2⌋) t⁻¹` (= `aⁿ` via `t a t⁻¹ = a²`, length ≤ 3 log₂ n + 1); **`isTrivial_collatzWordBin_iff`** for `collatzWordBin n = [c, W(n) b W(n)⁻¹]` |
| `Collatz/Fast2.lean` | generic linear-time evaluators for SC1/SC2 (any `rels`, `ρ`, `u`): `quiverOfSC{1,2}_{XTP,YTP}_eq`; **`collatzSourceSC2_eq_fast`**, **`collatzTargetSC2_eq_fast`**, binary targets `collatzTargetBinSC2` with **`collatz_quiverBinSC2_iff`**, **`collatzTargetBinSC2_eq_fast`** (and SC1 `collatzTargetBin`, `collatz_quiverBin_iff`) |
| `Collatz/Decimal.lean` | verified subquadratic decimal printer: `intReprFast_eq : intReprFast z = toString z` |
| `Exec/ExportCollatz.lean` | `lake exe collatzquiver` (below); `rowsSC2_source`, `rowsSC2_targetBin`, … : the exported rows are the rows of the committed quivers |

Notes:
- Collatz itself is the Π₂ statement `∀ n ≥ 1, MutEquiv collatzSourceSC2 (collatzTargetSC2 n)`: one fixed source,
  a computable family of targets.
- Finite-quotient blindness: no finite quotient (hence, by Mal'cev, no finite-dimensional linear representation) of
  `G_C` can distinguish a Collatz counterexample in this encoding.
- Not formalized (from the log): the 98-vertex small-cancellation version (needs the free-product C'(1/6) embedding
  theorem; entries up to ~1,900 digits) and its congruence-approximation corollary.

## Exporter: `lake exe collatzquiver`

```
cd lean && lake build collatzquiver          # binary: lean/.lake/build/bin/collatzquiver
lake exe collatzquiver <n> [--sc1] [--source] [--unary] [--out FILE]
```

* default: stage-2 architecture (N = 196), **binary** spelling, target quiver for `n`
  (`Collatz.collatz_quiverBinSC2_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceSC2 (collatzTargetBinSC2 n)`);
* `--source`: the fixed source quiver (`n` optional); `--sc1`: stage 1 (N = 199); `--unary`: the spelling
  `[c, aⁿ b a⁻ⁿ]` (`collatz_quiverSC2_iff`, resp. `collatz_quiver_iff'`); `--out FILE` instead of stdout.
* JSON fields: `architecture`, `N`, `n`, `kind`, `theorem`, `statement`, `evaluator` (the equality theorem
  between the committed quiver and the evaluated one), `spelling`, `frozen`, `data` (SC1 also `guard`), `note`,
  `max_digits`, `matrix` (rows of integers, in full). Indices: main component `0 … 191` (normal `i` = index / 4);
  SC2 data rows `192–195` (= the frozen block); SC1 markers `192, 193`, data rows `194–197`, guard `198`.
  `MutEquiv` mutates every vertex; the frozen block is self-frozen by the gcd argument. Source and target differ
  only in the data rows/columns.
* The matrices are computed by `fastSC2` / `fastSC1` (`Collatz/Fast2.lean`), proven equal to `collatzSourceSC2`,
  `collatzTargetBinSC2 n`, `collatzTargetSC2 n`, `collatzSource`, `collatzTargetBin n`, `collatzTarget n`
  (`rowsSC2_source`, `rowsSC2_targetBin`, … in `Exec/ExportCollatz.lean`); integers are printed by
  `Decimal.intReprFast` (`= toString`, proven).
* Reading in Python: entries exceed CPython's default 4300-digit limit for large `n`; call
  `sys.set_int_max_str_digits(0)` before `json.load`.
* Checks: `python3 -I docs/collatz/check_export.py` (skew-symmetry, evenness, N, differences only in data
  rows/columns, binary = unary for n = 0, 1, SC1/SC2 data rows proportional, 38 entries against `#eval`s of the
  raw definitions, timings).

Max entry digits and wall time per export (whole process, 2026-11-30):

| export | max digits | size | wall |
|---|---|---|---|
| SC2 source | 231 | 2.5 MB | 1.3 s |
| SC2 binary n = 0 / 1 / 3 / 27 | 274 / 356 / 641 / 1465 | 2.7 / 2.8 / 3.2 / 4.5 MB | 1.3–1.6 s |
| SC2 binary n = 2^20 / 10^9 | 4606 / 7626 | 9.3 / 13.9 MB | 2.3 / 4.3 s |
| SC2 unary n = 1 / 3 / 27 | 356 / 539 / 2736 | 2.8 / 3.1 / 6.4 MB | 1.3–1.9 s |
| SC1 (same n) | ≈ SC2 − 2 digits | ≈ SC2 | ≈ SC2 |

(Binary gives larger entries than unary for small n — `t` costs 22 letters on two generators, `a` 14 — e.g.
n = 4: 762 vs 631 digits, n = 7: 946 vs 905; from n = 8 on it is smaller: n = 8: 975 vs 997, n = 16: 1189 vs 1729.
Binary entries grow like `O(log n)`, unary like `O(n)`.)

Examples (`docs/collatz/examples/`, SC2, binary): `sc2_source.json` (2.5 MB), `sc2_target_n0.json` (2.7 MB),
`sc2_target_n1.json` (2.8 MB), `sc2_target_n3.json` (3.2 MB), `sc2_target_n27.json` (4.5 MB).
