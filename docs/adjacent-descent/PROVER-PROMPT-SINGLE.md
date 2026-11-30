# Prover prompt: one descent parameter instead of a grid

This prompt is self-contained. **[proved]** marks a statement with a complete proof, which you may use.

## 0. The goal

In the setting of §1–§2, give a procedure that computes from the input `U` alone, in time polynomial in `n`
and `L = log₂(M + 2)`, a single real parameter `s > 0`. It must have the following property for every input
`B` that is mutation-acyclic of wild type, at the selected order and the correct sign choice (§2): the value
`u(s)` is **δ-good** with
$$\log(1/\delta)\ \le\ p(n, L)$$
for an explicit polynomial `p`.
* `s` may be rational, or a real algebraic number with an explicit integer minimal polynomial of polynomial
  size together with an isolating interval.
* The parameter must not depend on the unknown transport `L` of §2 or on the unknown seed `Q₀`.

**Only a complete answer is wanted.**
* The answer must specify the parameter and prove `log(1/δ) ≤ p(n, L)` for **every** mutation-acyclic wild
  input, with `p` explicit and polynomial in both `n` and `L`.
* The following are **not wanted**, and an answer consisting of them will not be used:
  * bounds that are polynomial in `L` but exponential in `n` (these are already known);
  * results for special classes of inputs (fixed rank, small entries, and the like);
  * arguments that some particular candidate parameter fails;
  * descriptions of where an argument stops.
* If a case remains open, keep working on it until it is closed, and then write up the complete proof.

**Why this matters.**
* The known polynomial-time algorithm runs its accelerated descent at `2n+1` parameters
  `s_j = ρ^{j/(2n+1)}`. Pigeonhole guarantees only that one of them is good, with margin
  `δ = log ρ/(2(2n+1))`.
* The descent's cost depends on `δ` only through `log(1/δ)` (§3). So a single parameter with polynomial
  `log(1/δ)` keeps polynomial time, removes the grid, and keeps all sign tests in a field of degree `O(n)`.

## 1. The acyclic side

* **The seed.** `Q₀` is an acyclic wild quiver on `n` vertices, upper labelled, with symmetric Cartan form
  `(x,y) = xᵀ cartan(Q₀) y` and Euler form `χ₀`.
* **The Coxeter transformation.** `Φ` is the Coxeter transformation of `Q₀`. It has a simple real eigenvalue
  `ρ > 1` that strictly dominates every other eigenvalue in modulus. Let `y⁺`, `y⁻` be positive right
  eigenvectors for `ρ` and `ρ⁻¹`, and `ℓ⁺`, `ℓ⁻` the corresponding left eigen-covectors.
* **[proved] The axis functionals.** There are linear functionals `p`, `q` on `ℤⁿ`, built from `ℓ⁻`, `ℓ⁺`, such
  that `φ_u = u·q − p` for `u > 0`, and the following hold.
  * **Transjective roots.** The real roots `±[X]`, where `X` runs over the preprojective objects `τ^{−m}P_i`
    and the shifted preinjectives (`m ≥ 0`, `i = 1,…,n`), have `p(X)q(X) > 0`. Put `u(X) = p(X)/q(X)`. Then
    `φ_u(±[X]) = ±q(X)(u − u(X))`, and `φ_u > 0` on all other (regular) real roots.
  * **Walls.** `u(τ^{−m}P_i) = ρ^{−2m}u(P_i)` with `u(P_i) = ρ^{−2}y⁻_i/y⁺_i`, and similarly on the
    preinjective side. So the set of walls `u(𝒯)` is a union of at most `n` geometric progressions with ratio
    `ρ²`: at most `n` residues modulo `2 log ρ` in the variable `log u`.
  * **Genericity.** `φ_u` is generic (nonzero on all real roots, with finite inversion set) iff `u ∉ u(𝒯)`.
* **Definition.** `u > 0` is **δ-good** if `|log u − log u(X)| ≥ δ` for every wall `u(X)`.
* **[proved] Heights.** If `u` is δ-good, every simple root `π` of the chamber of `φ_u` has
  `φ_u(π)/√u ≥ min(δ, 2)·√|p(π)q(π)|`.
* **[proved] Size of the seed.** `Q₀` can be taken with entries `|q_ij| ≤ n + n(1+M)^n`, where `M` bounds the
  input entries.
* **[proved] Spectral gap.** `ρ ≥ 1 + 1/1000`.

## 2. The input side

* **Companion.** `B` is the input, and `U` is its companion at the selected order: upper unitriangular with
  `U_ij = −b_ij` for `i < j`. Put `χ_U(x,y) = xᵀUy` and `c = −U⁻¹Uᵀ`.
* **[proved] Transport.** There is an integer isometry `L : (ℤⁿ, χ_U) → (ℤⁿ, χ₀)` with `LcL⁻¹ = Φ`. It is not
  known to the algorithm. The best bound we know on its entries is doubly exponential in `n` (independent of
  `M`).
* **Eigen-covectors.** `λ₊`, `λ₋` are nonzero rows of `adj(c − ρI)` and `adj(c − ρ⁻¹I)`. Their entries are
  integer polynomials of degree `< n` in `ρ^{±1}` with coefficient `ℓ₁`-norm `≤ H = n!(2(M+1))^n`. Similarly
  `z₊`, `z₋` are nonzero columns.
* **[proved] Relation to the axis.**
  * `λ_± ∘ L⁻¹ = κ_± ℓ^±` for real `κ_±` with `κ₊κ₋ < 0`, and
    `κ₊κ₋ = κ(Q₀,σ) := χ_U(z₊,z₋)/χ₀(y⁻,y⁺)`.
  * For `s > 0`, `(sλ₊ + s⁻¹λ₋) ∘ L⁻¹ = ±√(|κ₊κ₋|/u(s))·φ_{u(s)}` with `u(s) = |κ₋|/(|κ₊|s²)`.
  * There are four sign choices, `±(sλ₊ + εs⁻¹λ₋)`, because the relative normalization of `λ₊`, `λ₋` is not
    determined. The completeness argument uses the correct one.
* **[proved] Walls in input terms.** `u(s)` is a wall iff `ψ_s = sλ₊ + s⁻¹λ₋` vanishes on a real root `z` with
  `Lz ∈ ±[𝒯]`, i.e. iff `s² = −λ₋(z)/λ₊(z)` for such a `z`. Replacing `z` by `c^{±1}z` multiplies this ratio by
  `ρ^{∓2}`.
* **[proved] An algebraic beacon is never on a wall.** If `s²` has degree `> n` over `ℚ`, for example
  `s² = 2^{1/(n+1)}`, then `u(s)` is not a wall. This is because `|κ₋/κ₊|` and all wall values lie in
  `ℚ(ρ)`, a field of degree `≤ n`.

## 3. How the margin enters the cost [proved]

The accelerated descent at the parameter `s` reaches the simple system after a number of macro-steps
polynomial in `n` and `X = log₂(H₀/h_min)`.
* `H₀` is the largest starting height, `≤ 2ρ·max_a|λ_±(e_a)|`.
* `h_min` is the least simple-root height, `≥ min(δ,2)·√(…)`, where `(…)` is a positive quantity with
  polynomially bounded `log` (by §1, *Heights*).

So `X ≤ poly(n, L) + log₂(1/δ)`. All entry caps, exponent caps and sign-test precisions are polynomial in `X`
and `L`. A parameter with `log(1/δ) ≤ p(n, L)` therefore gives a polynomial algorithm with one parameter (and
the four sign choices).

## 4. Barriers

1. **The transport is unknown.** `L`, `κ₊/κ₋` individually, and the representatives `L⁻¹[P_i]` are not
   computable from `U`. Only `κ₊κ₋` and the field `ℚ(ρ)` are. The best bound we know on the entries of `L` is
   doubly exponential in `n`. So Liouville estimates that need heights of `|κ₋/κ₊|` or of `L⁻¹[P_i]` give
   `log(1/δ)` exponential in `n`, though polynomial in `L`, unless those heights are bounded better.
2. **Walls are not listed.** The `n` wall residues modulo `2 log ρ` are not known to be computable from the
   input. Values such as `−λ₋(e_k)/λ₊(e_k)` (the input's standard basis) are walls only if `Le_k` is
   transjective, which need not hold; `Le_k` can be regular.
3. **A fixed beacon has no uniform `1/poly` margin.** The walls are algebraic points of `ℝ/(2 log ρ)ℤ`
   determined by the input. Nothing prevents an input from placing a wall extremely close to a fixed `u(s)`.
   So a fixed `s` can at best have margin `2^{−poly}` from an algebraic separation argument, and an adaptive
   `s` needs some computable information about the wall residues.
4. **Sign choices.** The parameter must work for the correct one of the four sign choices; the algorithm does
   not know which one that is. Running all four at one parameter is acceptable.
