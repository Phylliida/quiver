# Polynomial-time real-root test in Lean: progress journal

Goal: `rootTestC B v : Costed Bool` deciding `IsRealRoot (cartan B) v` (skew `B`) with cost polynomial in
`n` and bit sizes; `checkC'` and `decidePW'` built on it. Files: `lean/QuiverMutation/RootTest.lean` (main) and
`lean/QuiverMutation/RootTest/*.lean`, plus the checker/decider files.

## 2026-11-29 design decisions

* **Affine route: reuse `Affine.affMacroF`.** It already handles every component of `P` (short simulation for
  positive definite components, fueled fast path for affine ones), with soundness (`affMacroF_reach`: a legal play),
  completeness (`affMacroF_spec`: `Reach ∧ EndP` under a height bound) and an every-input cost bound
  (`cost_affMacroF_le`, `CF ≤ CFPS`). Writing a new affine endpoint computation (null vector, rounding modulo `L`,
  alcove fold, lifting) would duplicate ~8k lines of `Affine/`. The translation is small:
  - φ = (1,…,1) (heights = coordinate sums, `hmin = 1`), an exact integer oracle `oneO` of cost `n + 1`;
  - **compressed frame**: `S = P = T`, `y ∈ D∖T`, `Γ y = compress x` (`x` on `T`, `1` at `y`, `0` elsewhere),
    `Γ σ = e_σ` for `σ ≠ y`, pairing matrix `A'` = `A` on `T×T`, `A' σ y = A' y σ = c_σ = Σ_{k∉T} A σ k x_k`.
    Then `bil A' (compress z) e_σ = (A z)_σ` for `z = x` off `T`, the Gram matrix of `T` is `A_T`, and firing
    `σ ∈ T` is the reflection `s_σ`. Entries of `A'` are `≤ 3X + 2` on EVERY input (from the definition of `T`),
    so the macro's cost does not depend on `β`: the root test cost is polynomial in `n` and `size X` only.
    (This also avoids needing entry bounds on the certificate's `B⁰` inside `decidePW'`.)
  - In the compressed frame a T-position stop (`ev(Γ y) ≤ posR`) is impossible on real roots, so `EndP` gives
    `(A x')_σ ≤ 0` on `T`.
* **ε = 1/1000**: `T = {i : x_i > 0, −1000 (A x)_i ≤ x_i}`. Gap lemma (any ε < 1/231): with the pattern witness
  `(K, w)` and `j₀` minimizing `x_j / w_j`, `z = w_{j₀} x − x_{j₀} w` gives `Σ_{j∈T} A_{j₀ j} z_j ≤ 0` (signs) and
  `1000 Σ_{j∈T} A_{j₀ j} z_j ≥ (1000 − w_{j₀}) x_{j₀} > 0`.
* **Progress** with relative drop `2000/2001` (not `1/(1+ε)`): if `2001 x'_j ≥ 2000 x_j` for all `j`, then
  `(A x')_i < 0` on `D∖T`, so `(x', x') < 0`. Potential `Ψ(x) = Σ ψ(x_i)`, `ψ(t) = min{k : t·2000^k < 2001^k}`,
  `ψ(t) ≤ 2000·size t + 1` (Bernoulli `(1 + 1/2000)^2000 ≥ 2`).
* **Terminal acceptance** (`T = D`): `D` PSD (gap lemma) and connected (checked with `Affine.compOf`, characterized
  by `mem_compOf_iff`) ⇒ a nonnegative norm-2 vector supported in `D` is a real root (descent; the reflected vector
  can only go negative at the fired coordinate, and then the norm is `≥ (p,p) + 2m² ≥ 4`).
* **Connected support of real roots** (for completeness of the connectivity check): induction on height.
* The fold result `x'` is checked `0 ≤ x' ≤ x` (rejecting otherwise): this keeps the cost bound independent of
  skewness; on skew inputs the check never fails on the way to an accepted real root.

## Progress
- `RootTest/Math.lean` compiles (no sorry): `psdOn_of_small` (gap lemma), `pair_zero_of_null`, `pos_of_proper`,
  `realRoot_of_psd_conn` (terminal acceptance), `nonneg_reflect`, `root_split`, `conn_of_root`, `progress`,
  `pair_lt_of_root` (no T-position stop), `Kd = 2000`, `two_mul_pow_le` (Bernoulli, generic `m` — numerals like
  `2001^2000` make `norm_num`/`decide` time out), `psi`, `psi_le/mono/lt`, `Psi`, `Psi_lt`, `Psi_le`.
- Next: `RootTest/Frame.lean`: oracle `oneO` for φ = 1, `compress`, `cmat`, `frameV`, Frame/PsdSpan, Reach
  translation (`reach_frame`), pairing identity, entry bound `|cmat| ≤ 3X + 2`.
- `RootTest/Frame.lean` compiles: `isign` (computable sign; `SignType.sign` on ℤ picks a noncomputable
  decidability instance), `oneR` (computable raw oracle) / `oneO` (exact, noncomputable wrapper, `toRawO = oneR`
  by rfl), `compress`, `cvec`, `cmat`, `frameV`, `expand`, `cmat_pair`, `cmat_gram`, `frame_fire`, `reach_frame`,
  `frame_ok`, `psdSpan_frame`, `ev_compress`, `expand_compress`, `offsum_eq`, `abs_cmat_le`.
  Pitfall: `Reach` is ambiguous (`QuiverMutation.Reach` exists); write `Affine.Reach`.
- `RootTest.lean` correctness compiles: `smallSet`, `supp`, `connB` (+ sound/complete via `mem_compOf_iff`),
  `cPhase`, `loopC`, `cPreR`, `posPart`, `fuelX`, `rootTestC`; `loopC_sound`, `loopC_complete`, **`rootTestC_iff`**,
  **`val_rootTestC`**. Pitfall: `split_ifs` on `if ¬P then .. else ..` swaps branches; use `by_cases` + `if_pos/neg`.
- Next: cost (`phaseB`, `cost_loopC_le`, `RP`, `cost_rootTestC_le`), then a two-base closed form
  `≤ Z^a·Y^b` (Z = n+2, Y = n+s+2) keeping the degree in `s` at 3 (CFPS is quadratic in its bit-size args).
- Cost compiles: `phaseB`, `smallV_frame`, `cost_loopC_le`, `cost_rootTestC_le'`, `size_mul_le`, `fuelX_le`,
  `CFPS_mono`, `phaseP`, **`RP n s`**, **`cost_rootTestC_le`** (`≤ RP n (size X)`, every `B`).
  `#print axioms`: rootTestC_iff, val_rootTestC, cost_rootTestC_le → [propext, Classical.choice, Quot.sound].
- `#eval` sanity (tiny inputs only; larger ones are slow because function-typed `Mat`/`Vec` are recomputed
  lazily, not an algorithmic issue — do not run long evals): Kronecker b=2: (1,0),(2,1),(3,2) true, (1,1) false;
  b=3: (3,1),(8,3),(3,8) true, (2,1) false (agrees with `isRealRootB`).
- Planned closed form (two bases Z = n+2, Y = n+s+2): CFPS(n, s+2, s+1, n+s, n+1) ≤ Z^40 Y^2, RP n s ≤ Z^57 Y^3.
- `RootTestPoly.lean`: two-base bookkeeping (`qw/qm/qa/qz/qy`, statements `x ≤ Z^a Y^b`), `CFPS_le2`
  (`≤ Z^40 Y^2` for `n+2 ≤ Z`, `Co ≤ Z`, bit sizes `≤ Z² Y`), **`RP_le : RP n s ≤ (n+2)^57 (n+s+2)^3`**,
  `cost_rootTestC_poly`.
- `CheckRoot.lean`: `checkC'`, **`val_checkC'`** (`= (checkC c B).val`; skew `B0`: `val_rootTestC`, else both
  conjunctions false), `val_checkC'_eq_check`, **`cost_checkC'_le`** (`≤ checkBase n + n · RP n (size X)` for rows in
  `matBox n X`; independent of `B0`).
- `DecideWildRoot.lean`: `tryG'`, `searchC'`, `certStageC'`, `runOne'`, `runSeed'`, `decidePW' = candidatesC >>=
  anyL · runSeed'` (SELECT charged, as `SelC.decidePWS`); **`val_decidePW'`**, `decidePW'_sound`,
  `decidePW'_complete`; structured costs `cTry'/cSearch'/cCert'/cRun'/cSeed'/costW'`, `cost_decidePW'_le`
  (`≤ SelP + costW'`), `costW'_split` (`costW' = costP + rootW' · RP n (size capW)`, by `ring`), `rootW'_le`
  (`≤ Z^17`), `RP_capW_le` (`≤ Z^105`, via `size capW ≤ Z^15`), **`cost_decidePW'_poly`**:
  `(decidePW' B').cost ≤ PolW' n s = 2^19 (n+1)^18 (s+1)^3 + (n+s+3)^269 + (n+s+3)^122`, `s = size (maxAbs B')`.
  (The `Z^269` term is `costP_decidePW_le` of `DecideWildPoly`, unchanged; the root tests now cost `Z^122`
  instead of `Z^23 · 2^(Z^14)`.)
- Imports added to `lean/QuiverMutation.lean`; `lake build QuiverMutation` succeeds. No sorry/axiom/native_decide/
  admit in the new files. `#print axioms` = [propext, Classical.choice, Quot.sound] for rootTestC_iff,
  val_rootTestC, cost_rootTestC_le, RP_le, cost_rootTestC_poly, val_checkC', cost_checkC'_le, val_decidePW',
  decidePW'_sound, decidePW'_complete, cost_decidePW'_le, costW'_split, cost_decidePW'_poly.

## Final status (2026-11-29): all deliverables done

Phase count: `n (2000·Xs + 1) + 1` with `Xs = size(height x) ≤ size n + size X` (`fuelX_le` uses the cruder
`size n ≤ n`), i.e. `O(n (s + log n))` phases. Per phase: `cPhase n = 4n⁵ + 10n² + 10n` plus one macro call
`≤ CF n (3X+2) (X+1) Xs (n+1) ≤ CFPS n (s+2) (s+1) (n+s) (n+1)`.
`RP n s = cPreR n + (4(n+s) + 4 + (n(2000(n+s)+1)+1)·(cPhase n + CFPS n (s+2) (s+1) (n+s) (n+1)))`,
`cPreR n = 4n² + 6n + 4`.
