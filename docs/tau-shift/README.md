# Toward removing `clusterModel_exists`: numerics (2026-11-14)

`clusterModel_exists` is used (through Lemma D and `τ_C`) for one combinatorial fact, the
**re-rooting formula**: with `d(ks)` the `χ₀`-dual basis of the `c`-vectors of `seedOf B0 ks`
(Lean `dvec`), and `srcRound = [0, …, n-1]`,

    d(srcRound ++ ks)_k = p_i     if d(ks)_k = -p_i,
                          Φ d(ks)_k   otherwise.

Scripts (run as `python3 -I script.py SEED reroot.py`; exact arithmetic, Lean's mutation convention):

* `reroot.py`: the formula holds in 7260/7260 cases (713 exceptional), random connected wild
  acyclic quivers, `n = 3..5`, weights `≤ 2`, random `ks` of length `≤ 8`.
* `step.py`: the naive one-step version on `c`-vectors (re-rooting at a source `i` acts by `s_i`,
  `±e_i ↦ ∓e_i`) is **false** (1796/16792 failures): one exceptional `d`-vector changes all
  `c`-vectors, so the right objects are the `d`-vectors.
* `signs.py`: along an induction on `ks`, the mutation sign `sign(c_k)` differs between the two
  patterns in 343/1250 steps; 262 of these have `c_k = ±p_i`, but 57 have no exceptional vector near
  `k`. A direct induction needs a richer invariant (a combinatorial model of rigid objects and their
  compatibility), e.g. Reading–Speyer's Cambrian frameworks.
