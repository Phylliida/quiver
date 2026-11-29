# SELECT stage in Lean: progress notes

Goal: `select_stage` in `lean/QuiverMutation/SelectStage.lean`: a computable `candidates : Mat n → List (Perm (Fin n))`
of polynomially bounded length containing a seed order (transport data from an acyclic connected wild seed) that
passes the `λ₊` test of `cert_stage`.

## 2026-11-29 plan
- Only the `λ₊` side is needed: Theorem 1 (`perronNO_cls`) says the Perron-rule class from any `o₀ ∈ Λ(B')`
  passes the `λ₊` test. So the list has length 1 (Theorem 2 / Theorem M not needed).
- Barrier 1 (element of Λ): new computable pipeline
  (a) BFS walks from vertex 0 (connected), (b) `cycTgt`: winding target of a closed walk by splitting at repeated
  vertices and chords (equals the wrap sum of any `o ∈ Λ`), (c) `κ(u,v) = cycTgt(root→u→v→root)`,
  (d) Bellman-Ford on the difference constraints of `windingorder` with fuel from a spread bound,
  (e) a computable rank sort, and `windingorder_sound` re-proved for it.
- Barrier 2 (Perron signs): exact signs via the existing computable `Exact.signOf` at `t = ρ` (q = 1), with
  inputs from `seed_oracle_inputs`; the Perron vector of `o₀` is `U₀^{-T}` times an adjugate row of
  `ρI − Φ_in(o₀)` (transport for `o₀` from `fn_wiggle` + `transport_of_moves`).
- Barrier 3 (linear extension): the same Bellman-Ford solver on `1 ≤ Y_w − Y_v ≤ n` for the Perron orientation,
  then the rank sort. Every linear extension works (same orientation ⇒ companion conjugated by a permutation).

## 2026-11-29 progress
- DONE `SelectLambda.lean` (builds, no sorry): `cwTgt` + `wsum_eta_cwTgt`, `bfs`/`walk_spec`, `kap`/`kap_period`
  (step (2)), `bfIter_feasible` (Bellman–Ford with early stop; potential argument, fuel from `walk_spread`),
  `sortBy`/`opos_sortBy_lt`, `windingorder_sound_of`, `lambdaOrder`, `lambdaOrder_inLambda`.
  `#eval` works (e.g. the 5-vertex example of ex:rotations gives `[1,4,3,2,0]`, which is in Λ).
- NEXT `SelectSigns.lean`: exact Perron signs at `lambdaOrder` via `Exact.signOf` (q = 1, t = ρ, bracket [0, rowS]),
  Perron-rule linear extension `perronExt`.
