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
2. **Choice of descent direction.** Greedy descent (largest `(v, e_i)`, or any rule) may not be accelerable. An
   allowed alternative is to reflect in non-simple real roots that the algorithm has already certified, or to
   descend with respect to a generic linear functional `φ` instead of the height.
3. **Imaginary and non-root vectors.** Vectors with `(v, v) = 2` need not be roots, so the algorithm must also reject
   correctly within the time bound. Kac's fundamental set gives the obstruction: `v` with connected support and
   `(v, e_i) ≤ 0` for all `i` is an imaginary root.
4. **Bit sizes.** Intermediate vectors must stay of polynomial bit size. Descent keeps `v` positive and lowers
   height, which helps; accelerated jumps must preserve this.

## Possibly useful
In the companion project, an accelerated descent for *bases* (families of real roots) with respect to a generic
functional `φ` runs in polynomially many macro-steps. Its charging argument puts `log` of heights into a
potential. The macro-steps are:
* thick pair moves, a Euclidean quotient computed by binary search;
* reductions of one vector modulo a set `S` with pairwise nonpositive pairings, by plays of `y` against `S` with a
  positive-semidefinite/affine macro.

A single-vector analogue, for example a reduction of `v` against the simple roots of its support with macro-steps
on positive-semidefinite and affine sub-supports, is a natural candidate. Proving its potential bound is the task.
