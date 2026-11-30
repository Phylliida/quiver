# Prover prompt: a low-degree polynomial-time algorithm for mutation-acyclicity

This prompt is self-contained.
* **[proved]** marks a statement we have a complete proof of. You may use it as given, and you may also
  change the algorithms it refers to, provided you reprove whatever your changes need.
* Everything else is definitions, the goal, or the obstacles we know about.

## 0. The goal

**Input:** an integer skew-symmetric matrix `B ∈ ℤ^{n×n}`. Put `M = max |b_ij|` and `L = log₂(M + 2)`.

**Goal:** give a deterministic algorithm that decides whether `B` is mutation-acyclic (§1). Prove that it is
correct on every input and that it uses `Õ(n⁸ L²)` bit operations on every input.
* `Õ` hides factors polylogarithmic in `n` and `L`.
* Multiplying two `k`-bit integers may be counted as `Õ(k)` bit operations.
* All constants in the bound must be explicit, and every bit size the algorithm handles must be bounded
  explicitly.

**Only a complete answer is wanted.**
* The answer must give the full algorithm, prove it correct on every input, and prove the `Õ(n⁸L²)` bound
  on every input.
* The following are **not wanted**, and an answer consisting of them will not be used:
  * improvements to individual stages without the full bound;
  * results for special classes of inputs;
  * descriptions of where an argument stops.
* If a stage remains above the bound, keep working on it until it fits, and then write up the complete
  algorithm and proof.

A polynomial-time algorithm is already known and proved (§3). Its proved bounds are far above `n⁸ L²`: it
handles integers of up to `6n⁵ L` bits and evaluates signs in a number field of degree about `4n²`. The task is
an algorithm and analysis that reach the stated degree. You may keep, change or replace any stage of §3.

## 1. Definitions

* **Mutation** at `k`: `μ_k(B)_ij = −b_ij` if `k ∈ {i, j}`, and otherwise
  `b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊` (with `[x]₊ = max(x, 0)`).
* `B` is **acyclic** if some ordering of the vertices makes `b_ij ≥ 0` for all `i < j`.
* `B` is **mutation-acyclic** if some finite sequence of mutations makes it acyclic.
* **Companion.** For a linear order of the vertices, relabel so the order is `1 < ⋯ < n`. The companion is the
  upper unitriangular `U` with `U_ij = −b_ij` for `i < j`.
  * `χ(x,y) = xᵀUy` and `A = U + Uᵀ`.
  * `c = −U⁻¹Uᵀ` is the Coxeter transformation: an integer matrix with `cᵀAc = A` and characteristic polynomial
    `det(xU + Uᵀ)`.
* **Cartan matrix.** For an acyclic quiver `Q`, `cartan(Q)` has `2` on the diagonal and `−|q_ij|` off it.
  * Its form is `(x,y) = xᵀ cartan(Q) y`, with simple reflections `s_i(x) = x − (x,e_i)e_i`.
  * The Weyl group is `W = ⟨s_i⟩`, and the real roots are `Δ_re = W·{e_i}`. Each real root is positive or
    negative.
* **Types.** A connected acyclic `Q` is of **finite/affine type** if its Cartan form is positive semidefinite,
  and **wild** otherwise.

## 2. The parts that are already cheap [proved]

1. **Components.** `B` is mutation-acyclic iff each connected component is. Components are found in `O(n²)`
   operations.
2. **Type.** Fix a connected mutation-acyclic `B`. All its acyclic mutation-equivalent quivers have the same
   type.
   * For finite/affine type, every quiver in the mutation class has all `|b_ij| ≤ 2`.
   * For a connected acyclic wild `Q`, the Coxeter transformation of `Q` has a simple real eigenvalue `ρ > 1`
     that strictly dominates all other eigenvalues in modulus.
   * The Cartan form of an acyclic `Q` fails to be positive semidefinite iff its Coxeter transformation has an
     eigenvalue of modulus `> 1`.
3. **The finite/affine branch.** It runs in `O(n⁶)` mutations on matrices with entries in `[−2, 2]`, so in
   `O(n⁸)` bit operations.
   * **Source game** for a vertex set `H` on which `B` is acyclic, a vertex `d ∉ H`, and `z_i = b_di`. Repeat
     the following:
     * pick `i ∈ H` with `z_i > 0` whose strict `H`-ancestors all have `z = 0`;
     * mutate those ancestors in topological order (each is then a source of `H`), and then mutate `i`.

     On `z` this is the numbers game on `cartan(H)`. It stops successfully when no `i ∈ H` has `z_i > 0`;
     then `d` is a sink and `H ∪ {d}` is acyclic.
   * **Algorithm, for each choice of `v`.**
     * Make the other vertices acyclic one vertex at a time: each new vertex `u` runs the source game with
       `d = u`.
     * Then insert `v` the same way.
     * If that final game blocks, it does so at a unique `p` with `z_p > 0`; run the source game on
       `V ∖ {p}` with `d = p`.
     * Abandon as soon as some `|b_ij| > 2`, and finish with an acyclicity check.
   * **Guarantees.** On inputs of finite/affine type, some `v` succeeds. Each game has at most `n³` positive
     firings. A success gives an explicit mutation sequence to an acyclic quiver, so the answer is sound
     without any theorem.

So the open part is **connected inputs whose acyclic seeds are wild**. These are the subject of §3 and of the
goal.

## 3. The known polynomial algorithm for the wild case

Let `B` be connected and `Θ = n(1 + M)ⁿ`; every eigenvalue `μ` of every companion's `c` has
`Θ⁻¹ ≤ |μ| ≤ Θ`.

**3.1 Order selection** [proved]. A polynomial procedure computes at most one linear order `σ` of the
vertices. It uses polynomially many exact sign tests on polynomial-size elements of a real number field of degree
`≤ n`; its internals are not needed here. If `B` is mutation-acyclic and wild, then at the companion `U` of
`σ`:
* there is an integer isometry `L : (ℤⁿ, χ) → (ℤⁿ, χ_{Q₀})` onto the lattice of an acyclic wild quiver `Q₀`,
  with `L c L⁻¹ = Φ` the Coxeter transformation of `Q₀`;
* `c` has the simple, strictly dominant real eigenvalue `ρ > 1`.

The algorithm also needs, from the companion `U`:
* **Eigen-covectors.** `λ₊`, `λ₋` are nonzero rows of `adj(c − ρI)` and `adj(c − ρ⁻¹I)`. Their entries are
  integer polynomials of degree `< n` in `ρ^{±1}`, with coefficients `≤ (n−1)!(1 + max|c_ij|)^{n−1}`.
* **Functionals.** For `j = 0,…,2n` put `s_j = ρ^{j/(2n+1)}` and `ψ_j = ±(s_j λ₊ + ε s_j⁻¹ λ₋)`, with the
  signs `±, ε ∈ {±1}`. That makes `4(2n+1)` candidate functionals.
* **Guarantee [proved].** For at least one candidate, and the algorithm cannot tell which in advance,
  `ψ_j ∘ L⁻¹`:
  * is nonzero on every real root of `Q₀`;
  * is positive on exactly one Weyl chamber `wΔ⁺`;
  * has a finite inversion set.

**3.2 States and accelerated descent.**
* **States.** A state is an ordered basis `Γ = (γ₁,…,γₙ)` of `ℤⁿ` whose χ-Gram matrix
  `G_ab = χ(γ_a, γ_b)` is upper unitriangular. In every state reached from the start by moves, each `γ_a`
  corresponds under `L` to a real root of `Q₀`.
* **Heights and start.** The height of `γ_a` is `ψ(γ_a) > 0`. The start is `γ_i = ±e_i`, with signs that make
  the heights positive.
* **Basic move.** Pick a pair `a < b` with `α = G_ab > 0` and no index between them linked to both. Replace
  `γ_b` by `±(γ_b − αγ_a)` (or `γ_a` by `±(γ_a − αγ_b)`), reorder so the Gram matrix stays unitriangular,
  and choose the sign that keeps the height positive. The move is **admissible** iff the replaced height
  strictly decreases.
* **Obtuse states.** A state is obtuse if all off-diagonal Gram entries are `≤ 0`. Under `L`, an obtuse
  state reached by admissible moves is the simple system of `ψ`.

Basic moves can take exponentially many steps, so the algorithm groups them:
* **Pair macro-step.** A maximal run of basic moves inside the lattice `ℤγ_a + ℤγ_b` acts by a `2×2` integer
  matrix power. The exponent is found by binary search on heights, as in Euclid's algorithm.
* **Reduction macro-step.** Take a vector `y` and a set `S` of state vectors with pairwise pairings `≤ 0`.
  Reduce `y` by reflections in `S` while its height drops. Runs inside a positive semidefinite subset `P ⊆ S`
  are done in closed form:
  * if `P` is positive definite, only boundedly many steps are possible;
  * if `P` is affine, the steps go through the null root.

**[proved]** Suppose every `ψ`-positive real root has height `≥ h > 0` and every starting height is `≤ H`.
Then the accelerated descent reaches the simple system in `poly(n, log(H/h))` macro-steps.
* The proof uses the potential `Ψ = Σ_a log₂(ψ(γ_a)/h)`.
* Each pair macro-step lowers `Ψ` by a constant, and each reduction is charged to the drop in `log₂ ψ(y)`.
* A combinatorial lemma bounds the number of low-progress reductions in a phase by `poly(n)·log(H/h)`.

**3.3 The proved size bounds**, at the good candidate:
* **Heights.** Every height lies in `[h_*, H^*]`, with `log(H^*/h_*) ≤ 5n⁴L`.
* **Entries.** Every integer vector the run meets has entries `≤ E_*`, with `log E_* ≤ 6n⁵L`.
* **Other caps.** The run aborts at an explicit macro-step cap or entry cap. At the other candidates, aborting
  is harmless, because YES answers carry exact certificates (§3.5).

**3.4 Exact sign tests** [proved]. Every decision is the sign of `ψ_j(z)` for a computed integer vector `z`,
or an exact integer comparison.
* **Bracketing `ρ`.** `a > ρ` iff every coefficient of `f(a + X)` is strictly positive, where
  `f = det(XI − c)`. Bisection on `[1, Θ+1]` brackets `ρ`, and `t = ρ^{1/(2n+1)}` is bracketed through
  `a^{2n+1}`.
* **Liouville.** `ψ_j(z)` times a known denominator is an integer Laurent polynomial in `t`, an algebraic
  integer of degree `d ≤ n(2n+1)` whose conjugates have modulus `≤ X`. If it is nonzero, its modulus is
  `≥ X^{1−d}`. So evaluating at a dyadic approximation of `t` with `P = O(d log X)` bits decides the sign.
  The test certifies zero by a threshold.
* **Euclidean floors.** `⌊ψ(x)/ψ(δ)⌋` is found by binary search.
* **[proved] Base-field form.** Multiply the query by `s_jρ^{n−1} > 0`. Its sign is then `sgn F(ρ)` for the
  integer polynomial `F = X^{2j}A(X)^q + D(X)^q`, where `q = 2n+1` and `A`, `D` come from the adjugate rows.
  * This holds because `sgn(u+v) = sgn(u^q + v^q)` for odd `q`, ties included.
  * The threshold is `|F(ρ)| ≥ ‖F‖₁^{−(n−1)}H^{−deg F}` when `F(ρ) ≠ 0`.
  * This removes the extension field but not the cost: `log‖F‖₁ ≈ q·log C`, so the precision is still about
    `n²` times the query's bit size.

**3.5 The certificate.**
* **[proved] Speyer–Thomas test.** Let `B⁰` be acyclic and upper labelled. Suppose there are vectors
  `r_1,…,r_n ∈ ℤⁿ` and a relabelling `π` such that:
  * every `r_a` is a real root of `cartan(B⁰)`;
  * `(r_a, r_b) ≤ 0` whenever `r_a`, `r_b` are both positive or both negative;
  * no negative `r_a` comes before a positive `r_b`;
  * `s_{r_1} ⋯ s_{r_n}` is the Coxeter transformation of `B⁰`;
  * `b_{π(a)π(b)} = r_aᵀ B⁰ r_b` for all `a, b`.

  Then `B` is mutation-acyclic. Conversely, the c-vectors of any seed give such vectors.
* **Construction from an obtuse state `Γ`.** Take `B⁰` from the Gram matrix of `Γ`: `b⁰_ab = −G_ab` for
  `a < b`. The rows `r_k` are the coordinates in `Γ` of `g·c^m e_k`, for a fixed integer matrix `g` and an
  exponent `m ≥ 0`. For all sufficiently large `m` they are nonzero and sign-coherent with sign pattern
  `± sgn λ₊`, and the test passes.
* **Choice of `m`.** The algorithm takes the least `m` with `s_j²ρ^{2m}` in a union of at most `n` intervals
  whose endpoints are `−λ₋(e_k)/λ₊(e_k)`.
* **[proved] Spectral gap.** If `B` is mutation-acyclic and wild, then `ρ ≥ 1 + 1/1000`.
  * Let `Q₀` have companion `I − N`, and let `ν` be the adjacency spectral radius of `N + Nᵀ`. Then
    `ν ≥ 2 + 1/1000`: otherwise a positive integer approximation `x` of the Perron vector has `T = D` in the
    real-root test below, which would make the Cartan form positive semidefinite.
  * The function `p(r) = spr((rN + Nᵀ)/(r+1))` is `≥ 1` at `r = 1.001` and tends to `0` as `r → ∞`.
  * At the crossing `r*`, Perron–Frobenius gives `det(r*(I − N) + (I − N)ᵀ) = 0`, so `r* ≥ 1.001` is a
    Coxeter eigenvalue.
* **[proved] Endpoint sizes.**
  * The identity `adj(c − xI) = (−1)^{n−1} adj(Uᵀ + xU) U` holds, using `det U = 1`.
  * The entries of the adjugate, and `f = det(xU + Uᵀ)`, have coefficient `ℓ₁`-norm `≤ H = n!(2(M+1))^n`.
  * For a nonzero entry `P`, `H^{−2(n−1)} ≤ |P(ρ^{±1})| ≤ H^n`, by the Mahler measure `≤ ‖f‖₁` and the norm
    `≥ 1`. So every finite endpoint is `≤ H^{3n}`.
* **[proved] Exponent and powers.**
  * The least valid `m` satisfies `(m − 1)log₂ρ ≤ (3/2)n⌈log₂H⌉`, hence
    `m ≤ m_max = 1 + 1502n⌈log₂H⌉ = O(n²(L + log n))`.
  * By `Σ_k Zᵏcᵏ = adj(U + ZUᵀ)U / det(I − Zc)`, every entry of `cᵏ` for `k ≤ m` is
    `≤ H(m_max + n)ⁿ ρ^m`, i.e. it has `O(n²(L + log n))` bits.
  * So `c^m` costs `Õ(n⁵L)` bit operations by binary powering.
  * On other candidates the powering stage is aborted at these caps.
* **[proved] Real-root test.** The test for `r_a` is polynomial: `O(n(s+1))` phases, where `s` is the bit size
  of `r_a`.
  * **Precheck.** Reject unless `x` is nonzero, has all entries of one sign (negate it if they are all
    `≤ 0`), and has `(x, x) = 2`. Real roots have norm `2`, and the phases below can accept norm-`0`
    vectors, e.g. `(1,1,0)` on `1 ⇉ 2 → 3`.
  * Then `x ≥ 0` has support `D`, and `B_D = 2I − cartan` is restricted to `D`. Each phase:
  1. Reject if `D` is disconnected.
  2. Let `T = {i ∈ D : (B_D x)_i ≤ (2 + 1/1000) x_i}`. Every component of `T` is positive semidefinite. If
     `T = D`, accept.
  3. Otherwise fold each component of `T`: fire `i` while `(x, e_i) > 0`. This takes `(|C|+1)³` firings on a
     positive definite component, and `O(n³)` steps on an affine one (reduce modulo the null root, then fold
     into the alcove).
  4. Reject if the result has a negative coordinate.

  Each phase lowers `Σ log(1 + x_i)` by a constant unless the vector's norm becomes negative.

**3.6 Correctness of §3 [proved].**
* **Sound:** YES answers are validated by the exact Speyer–Thomas test.
* **Complete:** for mutation-acyclic wild `B`, the good candidate finishes within the caps, its endpoint gives
  a valid `m`, and the test passes.

## 4. Where the known algorithm loses (barriers)

1. **Field degree.** The grid `s_j = ρ^{j/(2n+1)}` puts every sign test in a field of degree up to
   `n(2n+1)`.
   * The Liouville precision is therefore about `n²` times the bit size of each query. Reducing to the base
     field (§3.4) does not change this, because the coefficients grow by the factor `q` instead.
   * The grid exists because only one of `2n+1` parameters is guaranteed to be good. Goodness is a margin
     `δ = log ρ/(2(2n+1))` in the parameter `u = A/t^{2j}`.
   * The `4` sign choices exist because the relative normalization of `λ₊`, `λ₋` is not determined.
2. **Number of runs.** Running all `4(2n+1)` candidates multiplies everything by `Θ(n)`.
3. **Entry and height bounds.** The proved bounds `log E_* ≤ 6n⁵L` and `log(H^*/h_*) ≤ 5n⁴L` come from:
   * Liouville estimates in the degree-`n(2n+1)` field;
   * closed-form caps for the chamber geometry of `ψ_j ∘ L⁻¹`.

   They are not known to be tight. A run with `6n⁵L`-bit entries alone exceeds the goal. They were derived
   before the spectral gap `ρ ≥ 1 + 1/1000` of §3.5 was known; they use only `ρ − 1 ≥ (Θ+1)^{1−n}`.
4. **Macro-step count.** The count is `poly(n)·log(H/h)` with an unoptimized `poly(n)`. Each macro-step costs
   `O(n²)` arithmetic operations plus sign tests.
5. **Root tests.** The checker runs `n` real-root tests on vectors whose bit size is that of `c^m` in the
   basis `Γ`.
6. **Plain descent is too slow.** Without acceleration a run can take about `M/2` basic moves, e.g. on rank-2
   Kronecker-type pieces. Any algorithm must group moves or certify differently.
7. **NO answers.** A NO answer has no certificate. The bound must hold on NO inputs too. Caps derived from
   size estimates are allowed for that purpose.

## 5. What to deliver

* The algorithm, completely specified: every stage and every cap with its explicit value.
* A proof that it decides mutation-acyclicity on every input. YES answers must be sound, and every
  mutation-acyclic input must be accepted.
* A proof of the `Õ(n⁸ L²)` bound on bit operations, with:
  * explicit bounds on every bit size and every count (runs, macro-steps, sign tests, matrix powers, root
    tests);
  * the cost of each stage stated separately.
