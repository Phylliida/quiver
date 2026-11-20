# Lean verification plan for `is_mutation_acyclic.sage`

Status 2026-11-20: milestones 1 (model, `lean/QuiverMutation/UserImpl/Model.lean`), 2 ((Y),
`UserImpl/Yes.lean`, theorem `yes`) and 3 ((N)+(T), `UserImpl/No.lean`, including the stretch goal
(c) and the window (d)) done; `lake build QuiverMutation.UserImpl.No` passes with no warnings in
these files. Journal: `user-impl/lean-journal.md`. Summary of milestone 3 at the end of this file
("Milestone 3: results").

## The code and its diffs

- `268e453`: the user's code, as received.
- `451108b`: the minimal fixes.
  1. `beacon_vector` takes `U` as an argument. Before, it read a global `U`, so the result depended on
     a variable outside the function.
  2. The final test is `tri_order(Γ U Γᵀ) is not None and certify(U, Γ) is not None`, replacing
     `R.is_acyclic()`.

Two earlier suggestions are dropped as unnecessary:
- the "stuck" check, because `tri_order` already rejects a positive entry above the diagonal, so a
  stuck end fails the test;
- the check that ρ is real and > 1, because after fix 2 no false YES is possible, and on YES instances
  ρ is real and > 1 automatically (H5).

## What is true, and what will be proved

Notation: `U` is an integer upper unitriangular matrix, `B = Uᵀ − U` (the code's `B`), and
`c = −U⁻¹Uᵀ`.

**(Y) YES is correct, unconditionally.** For every `U`, every `s`, every beacon (even a wrong one) and
every `mmax`: if the program returns `True`, then `B` is mutation-acyclic.
- Proof: `theoremA`. The rows of `C_vectors` are reached by the moves `γ_i ↦ ±s_{γ_j}γ_i`, so the
  invariant `Reachable` holds.
  - `tri_order` gives `π` with `Gram(Γ∘π)` upper unitriangular and `≤ 0` above the diagonal.
  - `certify` gives `m`, `g = ±1` and `r` with `Σ r_k,a γ_a = g c^m e_k`, rows nonzero and
    sign-coherent, and `StOk`.
- Axioms: none beyond Lean's standard ones.

**(N) NO is correct, under the user's assumptions.** Let `B` be mutation equivalent to a connected wild
acyclic quiver. Then there is an order σ (the "best class") such that, among any `n+1` distinct
positive rationals `s`, at least one has the following property. For `U = companionAt B σ` and any
eigenvector choice Sage can make, the descent halts, and the program returns `True` once `mmax` is
large enough.
- Proof: `TF.theoremB` (terminal states are obtuse and unitriangular, and `CertifyOK` holds with some
  `m ∈ ℤ`), plus
  - `descend` is a `DStep`;
  - `tri_order` is complete;
  - `certify` finds every `m` with `|m| ≤ mmax`;
  - Sage's eigenvalue choice is `ρ` and `ρ⁻¹`, by strict dominance (H5).
- Axioms: currently `clusterModel_exists` and `fuKeller_gvec_mutation`, through `TF.signstable`.
  Both are being removed (`docs/axiom-removal/`). (N) then needs no axioms beyond Lean's standard ones.
- Stretch goal: replace "there is σ" by "every σ in the class `O⁺` selected by the Perron rule", using
  `select_*'` and `anyclass_lambda`.

**(T) Termination.**
- Proved on YES instances under the assumptions of (N).
- On NO instances the `while True` loop is **not** proved to terminate, and termination is open in
  general. Writeup: "Termination of the practical algorithms: proved at Lorentzian orders (Proposition
  `lorentz`)." The user removed the step cap knowingly.
- What (Y) gives on NO instances: if the program halts, it returns `False`.

**Out of scope:**
- Dynkin and affine classes. There all eigenvalues of `c` lie on the unit circle, so the "Eigen tie"
  assert fires and the program gives no answer.
- Floating point. `s=1.12` is a Sage float; pass `s=28/25` for exact arithmetic. The model is exact,
  with `s` rational.

## Lean model (to be written in `lean/QuiverMutation/UserImpl/`)

Each Sage function becomes one Lean definition, named after it, with the same tests in the same
order.
- `reflect A x y = x - bil A x y • y`.
- `normalize ψ c = if ev ψ c < 0 then -c else c`. This is `normPos`.
- `descend A ψ C`: the first pair `(i, j)` in `itertools.product` order, with `i ≠ j` and
  `|ψ(r)| < ψ(C_i)`.
- `tri_order`: the greedy minimum candidate, as in Sage.
- `st_ok`.
- `certify U Γ mmax : Option ℤ`, with `C_m = (c^m)ᵀ Γ⁻¹` over `ℚ` and the loop order
  `0, 1, −1, 2, −2, …`.
- `is_mutation_acyclic` is a relation `Returns U ψ mmax b`: some number of `descend` steps reaches a
  state where `descend` gives nothing, and `b` is the final test.
- `beacon_vector` is a relation `BeaconOK U s ψ`. It holds for real `v₊`, `v₋` that are left
  eigenvectors of `c` for:
  - `λ₊`, of strictly largest modulus among the complex roots of `charpoly c` (the "Eigen tie" assert);
  - `λ₋`, of smallest modulus.

  The relative sign follows the sign rule, `w·U⁻ᵀw ≠ 0`, and `ψ = s v₊ + s⁻¹ v₋`.

## Milestones

1. **Model.** `UserImpl/Model.lean`, with the faithfulness lemmas `descend_dstep` (each step of
   `descend` is a `DStep`, and `descend = none` iff there is no `DStep`), `tri_order_sound`,
   `tri_order_complete`, `certify_sound` and `certify_complete`.
2. **(Y)** `UserImpl/Yes.lean`.
3. **(N)+(T)** `UserImpl/No.lean`. It includes Sage's eigenvalue choice
   (`BeaconOK → λ₊ = ρ ∧ λ₋ = ρ⁻¹ ∧` the sign rule of `TF.theoremB`).

## Milestone 3: results

### Model change (faithful, needed for (N))
`BeaconOK` was too weak: `TF.theoremB` picks `s` after the eigenvectors (the bad values of `s` depend
on `-κ₋/κ₊`, i.e. on the relative scale of `v₊`, `v₋`), and the old `BeaconOK` allowed any scaling,
so every `s` admitted a beacon at a bad effective parameter (`s a v₊ + s⁻¹ b v₋` is the beacon at
`s√(a/b)`). Sage's `eigenvectors_left()` returns echelonized kernel bases (first nonzero entry `1`,
computed over the number field `ℚ[α]` and mapped into `QQbar`) BEFORE `s` is read. `Model.lean` now
has `signForm U w = w·U⁻ᵀw`, `IsEchelon`, `EigenOK U λ₊ λ₋ v₊ v₋` (the `s`-independent data and all
asserts), `beaconOf U s v₊ v₋` (sign flip with the OLD `w·x`, then `s v₊ + s⁻¹ v₋`), and
`BeaconOK U s ψ := 0 < s ∧ ∃ λ± v±, EigenOK ∧ IsEchelon v₊ ∧ IsEchelon v₋ ∧ ψ = beaconOf U s v₊ v₋`.
(Y) is unaffected (it ignores the beacon).

### Theorems (`UserImpl/No.lean`)
Hypotheses throughout: `B⁰` skew, upper labelled, connected, wild; `mutateSeq ks B⁰ = relabel π B`;
`U = companionAt B σ`.
- (a) `eigenOK_lambda`, `eigenOK_theoremB`: if `charpoly c_U = charpoly Φ_{B⁰}`, every `EigenOK`
  datum has `λ₊ = ρ`, `λ₋ = ρ⁻¹`, and `v₊`, `v₋' = sageVm` (after the flip) satisfy exactly the
  hypotheses of `TF.theoremB` (eigen-equations, `v₊ + v₋' = χ_U(x₀,-)`, `χ_U(x₀,x₀) > 0`).
  `eigenOK_unique` (echelon vectors are unique), `beaconOK_exists` (no assert fails, every `s > 0`).
  Standard axioms only.
- (b) `no`: `∃ σ, ∀ S (n+1 distinct positive rationals), ∃ s ∈ S, ∃ M, (∃ ψ, BeaconOK U s ψ) ∧
  ∀ ψ, BeaconOK U s ψ → NoInfiniteDescent U ψ ∧ Halts U ψ ∧ ∀ mmax ≥ M, Returns U ψ mmax true`.
  Also `no_runsWith` (`RunsWith … true ∧ ¬ RunsWith … false` for `mmax ≥ M`) and `no_of_eigenOK`
  (every `s`-independent eigen choice, no echelon form needed). Axioms: `clusterModel_exists`,
  `fuKeller_gvec_mutation` (through `TF.theoremB` → `TF.signstable`).
- (c) `no_best_class`: for EVERY `σ ∈ Λ(B)` (`InLambda B σ`) with `SageSelected U` (Sage's `v₊`
  passes the `λ₊` sign test, i.e. `σ ∈ O⁺`, or `v₋` the `λ₋` test, `σ ∈ O⁻`):
  `∀ S, ∃ s ∈ S, (∃ ψ, BeaconOK U s ψ) ∧ ∀ λ± v±, EigenOK → IsEchelon v₊ → IsEchelon v₋ →
  NoInfiniteDescent ∧ Halts ∧ ∀ mmax ≥ sageWindow s λ₊ v₊ v₋, Returns U (beaconOf U s v₊ v₋) mmax
  true`. **Standard axioms only** (`theoremB_at` reruns `TF.theoremB`'s proof at the given order with
  the transport of `isTransport_of_inLambda'`; the sign test replaces the sign-stable seed, which was
  the only use of the cluster category). `halts_lambda`: (T) and `tri_order` success at every
  `σ ∈ Λ(B)` with no test (standard axioms). `selected_plus_exists`, `selected_plus_sameOr`,
  `no_plus_class` (Theorem `select`, literature axioms): `O⁺` is nonempty and is a single class
  (`SameOr`: orders up to exchanges of adjacent unjoined vertices).
  Not done: the class `O⁺` described as "orders SameOr to `TF.theoremB`'s seed order" — that order
  passes the `λ₋` test (it is in `O⁻`, which in general differs from `O⁺`); both are covered by
  `SageSelected`.
- (d) see below. `certify_window` (from `gset`, `certify_stable_big/small`), `certify_window_exact`.

### (d) The `certify` window: exact formula and proposed Sage diff
For Sage's data `λ₊` (`lam_plus`), `v₊`, `v₋` (echelonized; the sign flip does not matter) and `s`,
put `r_k = |v₋_k / v₊_k|` (all entries nonzero), `R_max = max r_k`, `R_min = min r_k`, and

    M(U, s, v₊, v₋) = least M ∈ ℕ with  s²·λ₊^(2M) > R_max  and  s²·λ₊^(-2M) < R_min
                    = max(0, ⌊log(R_max/s²) / (2 log λ₊)⌋ + 1, ⌊log(s²/R_min) / (2 log λ₊)⌋ + 1).

(Lean: `sageWindow s λ₊ v₊ v₋ = window (s²) λ₊ v₊ v₋`, `WindowOK`.) Why it works (Lemma `gset`): at
the exit, `θ = s²` makes `θλ₊ + λ₋'` positive on the family, row `k` of `C_m` has the sign of
`s²λ₊^{2m}v₊_k + v₋'_k`, and beyond `±M` these patterns are constant (`sgn v₊` for `m ≥ M`,
`sgn v₋'` for `m ≤ -M`), so the verdict at any `|m| > M` equals the verdict at `±M`.
- `certify_window_exact` (no assumption on `B`): if `λ₊ > 0`, no entry of `v±` is `0`, no final
  height is `0` and `tri_order` succeeds, then `certify(U, Γ, M') ≠ None` for all `M' ≥ M` as soon
  as `certify` succeeds for some window. So the computed window gives the answer of an unbounded
  search. (`λ₋ = λ₊⁻¹` and `λ₊ > 1` follow from the asserts alone: `eigenOK_lm_eq`.)
- On the instances of (c), `no_best_class` gives `True` for every `mmax ≥ M`.

Proposed minimal Sage diff (not applied to the `.sage` file):

    def certify_window(lam_plus, v_plus, v_minus, s):
        # least M with s^2*lam_plus^(2M) above and s^2*lam_plus^(-2M) below all |v_minus[k]/v_plus[k]|
        if any(x == 0 for x in v_plus) or any(x == 0 for x in v_minus): return 40
        r = [abs(v_minus[k]/v_plus[k]) for k in range(len(v_plus))]
        M = 0
        while not (s^2*lam_plus^(2*M) > max(r) and s^2*lam_plus^(-2*M) < min(r)):
            M += 1
        return M

    -    beacon_vector = s*v_plus + (1/s)*v_minus
    -    return beacon_vector
    +    beacon_vector = s*v_plus + (1/s)*v_minus
    +    return beacon_vector, certify_window(lam_plus, v_plus, v_minus, s)
    ...
    -    beacon = beacon_vector(-U**-1 * U.T, s, U)
    +    beacon, mmax = beacon_vector(-U**-1 * U.T, s, U)
    ...
    -    ok = tri_order(C_vectors * U * C_vectors.T) is not None and certify(U, C_vectors) is not None
    +    ok = tri_order(C_vectors * U * C_vectors.T) is not None and certify(U, C_vectors, mmax) is not None

(With `s` rational the comparisons are exact in `QQbar`. The fallback `40` for zero entries is
harmless: any window is sound by (Y), and zero entries do not occur at the orders of (c).)
Optional, to make the user's "best class" assumption checkable: assert the `λ₊` sign test
(`st_ok(U, sgn v_plus)` or `st_ok(U, -sgn v_plus)`, no zero entry); by `no_best_class` the program is
then complete on mutation-acyclic wild input, with standard axioms only.
