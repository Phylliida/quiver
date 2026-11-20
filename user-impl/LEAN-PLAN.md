# Lean verification plan for `is_mutation_acyclic.sage`

Status 2026-11-20: milestones 1 (model, `lean/QuiverMutation/UserImpl/Model.lean`) and 2 ((Y), `UserImpl/Yes.lean`, theorem `yes`) done; `lake build QuiverMutation.UserImpl.Yes` passes, axioms propext/Classical.choice/Quot.sound only. Milestone 3 ((N)+(T)) not started. Journal: `user-impl/lean-journal.md`.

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
