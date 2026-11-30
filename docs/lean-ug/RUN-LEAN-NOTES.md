# Making decidePoly runnable (2026-11-29)

Task: fast compiled implementations of hot matrix functions via proved `@[csimp]` equations; measure `#eval`;
differential tests against independent deciders.

## Log
* Start: reading DecideFinal.lean and its pipeline.
* Finding: memoizing inside a function returning `Mat n` is useless: the compiler eta-expands definitions of
  function type (IR of `def memo M : Mat n := let a := …; fun i j => …` has arity 4 and rebuilds `a` per access).
  Matrices are shared only when stored as data: `arrMat (matArr M)` inside an `Option`/pair/`Costed.val`.
  New file `MatArr.lean` (`matArr`, `@[noinline] arrMat`, `arrMat_matArr`, vector versions).
* csimp 1: `UnitAlgoDefs.mutG_eq_mutGFast : @mutG = @mutGFast` (mutated matrix materialized at every game step).
  Effect: `decideUnitC` on the Markov quiver: > 60 s → ~0.1 s (plus ~6 s to load the library);
  `decidePoly` on A5, mutated D5: ~0.2–0.5 s.
* Wild branch (`decidePW'`, reached by every wild or NO input): `SelC.candidatesC` on W2 = [[0,3],[-3,0]] 1.6 s,
  on Markov > 34 s; one `runOne'` on W2 > 34 s. Cause: exact signs by bisection to the Liouville threshold
  `1/X^m` (`Exact.signOf`/`signCost`), e.g. n = 3: m = 20, X ≈ 2^280, ≈ 6000 bisection steps on ~10⁵-bit
  rationals per query, in the IR interpreter (`#eval` interprets project code; a native `lake exe` would need C
  compilation of the whole Mathlib import closure).

## Results (2026-11-29)

* **csimp lemmas added** (proved equations, standard axioms): `UnitAlgo.mutG_eq_mutGFast` only (plus the helper
  lemma `arrMat_matArr`). csimp lemmas for `mutate`, `mutateSeq`, `relabel`, … would not help (see eta-expansion
  above): any fast version of a function *returning* `Mat n` is recomputed at every entry access.
* **Fast now** (time of `#eval!` beyond the ~6 s library load): every input whose components all pass
  `decideUnitC` (finite/affine type, and many wild mutation-acyclic inputs with entries ≤ 2):
  A5, mutated D5 ≈ 0.2–0.5 s; E8, mutated E8, A10, mutated A10, D̃7, Ã5 (n = 6–10) 0.1–1 s; mutated D̃7 ≈ 4.5 s;
  300 random inputs (n ≤ 5) through `decideUnitC` in < 1 s total; `decideUnitC` on Markov 0.1 s (was > 60 s).
* **Not runnable in practice**: the wild branch `decidePW'` (every wild input with `decideUnitC = false`, and every
  NO input). On W2 = [[0,3],[-3,0]]: SELECT 1.6 s, but one `findThickC` (first ACCEL-R iteration) ≈ 18 s and
  `topC` ≈ 3 s: the binary searches over `[0, 2E+1]` with `E = eW ≈ 2^565` call the exact oracle hundreds of times,
  each a Liouville-threshold bisection on big rationals in the IR interpreter. A scratch copy of `accelC` with
  memoized states (not in the project) did not finish 1000 steps in 94 s, so closures are not the bottleneck
  there. Markov: SELECT's `perronSignC` > 34 s. The Lean exponential decider `decideSimpleC` does not finish on A2
  in 34 s either.
* **Differential tests** (`lean/scripts/diff_decide.py`, oracle: the exact Python decider `mutation_acyclic.py`;
  `sage` is not installed): two batches of 300 random connected inputs (seeds 1, 2; n = 2–5; random skew matrices
  and random mutations of random acyclic quivers with known seed type).
  - `decideUnitC`: 450 `true` answers, all Python YES (0 unsound); all 107 inputs with a finite/affine seed
    (PSD Cartan form) get `true` (0 incomplete).
  - `decidePoly` on the 450 inputs with `decideUnitC = true`: 450/450 agree with Python.
  - The other 150 inputs (138 Python YES, 12 Python NO; e.g. Markov, weight-3 pairs) need the wild branch and were
    not run to completion; no disagreement observed anywhere.
