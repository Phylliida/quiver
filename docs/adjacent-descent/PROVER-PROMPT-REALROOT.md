# Prover prompt: a polynomial-time real-root test for acyclic quivers

## Setting
Let `Q` be an acyclic quiver on `n` vertices with at most `β` arrows between any two vertices. Let
`A = (a_ij)` be its symmetric generalized Cartan matrix: `a_ii = 2` and `a_ij = −(number of arrows between i and
j)` for `i ≠ j`. Let `(x, y) = xᵀ A y` be the symmetric bilinear form on `ℤⁿ` and `e_1, …, e_n` the standard basis.

* The simple reflections are `s_i(x) = x − (x, e_i) e_i`, and `W = ⟨s_1, …, s_n⟩` is the Weyl group.
* The real roots are `Δ_re = W · {e_1, …, e_n}`. Every real root is positive (all entries `≥ 0`) or negative, and has
  `(x, x) = 2`.

The classical test for a positive vector `v` is descent:
* while some `i` has `(v, e_i) > 0`, replace `v` by `s_i(v)`;
* `v` is a real root iff this process reaches some `e_k`.

Each step lowers the height `Σ v_i` by at least `1`. So the number of steps can be about the height, which is
exponential in the bit size of `v`. For example, in the Kronecker quiver (`n = 2`, two arrows) the real root
`(k, k+1)` needs about `k` steps.

## Goal
Give an algorithm that, on input `Q` and `v ∈ ℤⁿ` with entries of bit size `≤ s`, decides whether `v ∈ Δ_re`. It
must use a number of arithmetic operations on integers of bit size `poly(n, log β, s)` that is itself bounded by
`poly(n, log β, s)`. Prove that it is correct and runs within this time bound.

## Barriers
1. **Rank 2 is Euclid, rank `≥ 3` is not obviously.** On a rank-2 subquiver the alternating reflections
   `s_i s_j s_i …` act linearly on the pair, so long runs can be jumped in closed form, as in the Euclidean
   algorithm.
   * In rank `≥ 3` the descent can switch between many reflections.
   * Long runs need not stay inside one rank-2 subsystem.
   * A potential function is needed that each accelerated step decreases by a constant factor or a constant
     amount on a logarithmic scale.
2. **Choice of descent direction.** Greedy descent (largest `(v, e_i)`, or any fixed rule) may not be accelerable.
   The algorithm may reflect in any real root it has already certified, not only in simple ones. It may also
   order its steps by a generic linear functional `φ : ℤⁿ → ℝ` (one with `φ(x) ≠ 0` for every real root `x`) in
   place of the height.
3. **Imaginary and non-root vectors.** Vectors with `(v, v) = 2` need not be roots, so the algorithm must also reject
   correctly within the time bound. Kac's fundamental set gives the obstruction: `v` with connected support and
   `(v, e_i) ≤ 0` for all `i` is an imaginary root.
4. **Bit sizes.** Intermediate vectors must stay of polynomial bit size. Descent keeps `v` positive and lowers
   height, which helps; accelerated jumps must preserve this.

## A technique that works for a related problem (stated in full; use it or not)
**Related problem.** Let `φ : ℤⁿ → ℝ` be linear with `φ(x) ≠ 0` for every real root `x`. Call a real root
*`φ`-positive* if `φ(x) > 0`.

The *simple system* of `φ` is the unique `n`-tuple of `φ`-positive real roots `π_1, …, π_n` such that every
`φ`-positive real root is a nonnegative integer combination of the `π_i`. It is `w(e_1), …, w(e_n)` for some
`w ∈ W`, up to order.

Consider tuples `(x_1, …, x_n)` of `φ`-positive real roots of the form `x_i = u(e_{τ(i)})` up to sign, for some
`u ∈ W` and permutation `τ`. The basic move picks `i ≠ j` with `(x_i, x_j) > 0` and replaces `x_j` by
`±s_{x_i}(x_j) = ±(x_j − (x_j, x_i) x_i)`, with the sign chosen so the result is `φ`-positive, provided that
lowers `φ(x_j)`.

**Acceleration** groups basic moves into two kinds of macro-steps.
* **Pair macro-step.** All consecutive moves inside the rank-2 lattice `ℤx_i + ℤx_j` form one macro-step. They act
  by a `2 × 2` integer matrix whose power can be found by binary search on `φ`-values, as in the Euclidean
  algorithm.
* **Reduction macro-step.** Take a vector `y` and a set `S` of tuple members with pairwise pairings `≤ 0`. Reduce
  `y` by reflections in members of `S` until `(y, s) ≤ 0` for all `s ∈ S` or no further `φ`-decrease is
  possible. Consecutive reflections in a subset `P ⊆ S` on which the form is positive semidefinite are simulated
  in closed form: a positive-definite `P` allows only boundedly many steps, and an affine `P` is handled through
  its null root.

**Proved fact for the related problem.** Suppose every `φ`-positive real root has `φ ≥ h > 0`, and the initial
tuple has all `φ(x_i) ≤ H`. Then the accelerated descent reaches the simple system of `φ` in `poly(n, log(H/h))`
macro-steps.

The proof uses a potential `Ψ = Σ_i log₂(φ(x_i)/h)`:
* each pair macro-step lowers `Ψ` by a constant;
* each reduction is charged to the drop of `log₂ φ(y)`;
* a combinatorial lemma bounds the number of reduction macro-steps that make little progress in a phase by
  `poly(n)·log(H/h)`.

**For the present goal**, the open question is whether a single-vector analogue of this technique decides
real-rootness of one vector `v` in polynomial time. An example would be a reduction of `v` against the simple
roots of its support, with closed-form macro-steps on positive-semidefinite and affine sub-supports and a
logarithmic potential. You must prove its correctness, including correct rejection of non-roots, and its
polynomial bound.
