# Running time of adjacent descent (2026-11-29, in progress; v2)

**Question (user):** bound the number of iterations the program takes before it answers YES or NO, ideally
polynomially.

**Setting.** The program is the one proved to halt and answer correctly in Lean:
* `AdjFullRunsWith`, with Pair, Tri, R1, Flip, J, `b < 0` and path shadow;
* no entry cap;
* the eigenspace check.

`T(n, M)` is the largest number of iterations over inputs of size `n` with `max |U_ij| ≤ M`.

## 0. What is impossible, and the two sensible targets

**Lower bound [proved; `PROVER-PROMPT-STEPBOUND.md` §5].** The family `U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]]` (`k` even) is
mutation-acyclic and needs `k/2 + 1` moves under **any** sequence of moves, not only first-found. So
`T(3, M) ≥ M/2 − O(1)`. The plain program is therefore exponential in the bit size of the input, and no
analysis can make it polynomial.

The cause is an affine stretch. The pair `(2, 3)` has `A = −2`, a Kronecker pair, and along it vectors grow only
linearly, so the run walks down it one step at a time.

**Targets.**
* **(A) Pseudo-polynomial**, for the program as given: `T(n, M) ≤ f(n)·M^{g(n)}`, using structural rules only,
  with no cap or size threshold. This is the question of `PROVER-PROMPT-STEPBOUND.md`.
* **(B) Polynomial time**, for an accelerated program that simulates the plain one exactly (same states, same
  answer) but jumps through affine stretches in closed form. It is counted in macro-iterations, each costing
  polynomial time.

(B) needs everything (A) needs on the NO side, plus a macro-step theory of first-found descent. So (A) comes
first.

## 1. Known bounds

* **YES runs: `(2E + 1)^{n²} = (nM)^{O(n⁸)}`.** States never repeat, and every YES-run vector has entries
  `≤ E` (CAP).
* **NO runs:** only a tower-type bound (round 7, `PROVER-INSIGHTS.md` R7). It has three compounding blow-ups:
  * coordinate propagation `F^a(X)`;
  * pigeonhole over Gram matrices, with return maps of entry size `(1 + K)^q`;
  * floors from box enumeration.
* `decidePoly` is polynomial (`mutationAcyclic_in_P`). It is a different algorithm, which uses a budget and a
  certificate stage, so it says nothing about how fast the structural rules fire.

## 2. Theorem for Salem-type inputs [sketch; mine; needs checking]

**Definitions.**
* `f_ρ` is the minimal polynomial of `ρ` over `ℚ`.
* The input is **Salem-type** if every root of `f_ρ` other than `ρ^{±1}` lies on the unit circle. Then `f_ρ` is
  reciprocal: a circle root `z` satisfies `z̄ = 1/z`, so `f_ρ` and its reciprocal `f_ρ*` share a root, hence are
  equal. So `τ : ρ ↦ ρ⁻¹` is an automorphism of `K = ℚ(ρ)`.
* Salem-type covers every rank-3 input (there `χ_c = (t+1)(t² − bt + 1)`), every Lorentzian input, and more.
  Nothing about the signature of `A` or about the other factors of `χ_c` is needed.

**Notation.**
* `h_i(t)` is the height of particle `i` at time `t`.
* `Λ(t) = min_i h_i(t)`. Heights never increase, so `Λ(t)` is also the minimum over `[0, t]`.
* `H` is the largest start height, `H ≤ (nM)^{O(n)}`.
* `A_t` is the symmetric Gram matrix, `E_t` the ordered Euler Gram matrix (upper unitriangular), and
  `c_E = −E⁻¹Eᵀ`.

### Lemma G (Gram bound; every input)
While Pair and Flip are silent, `|A_t(a, b)| ≤ M + 2K + 4K³` with `K = H/Λ(t) + 1`.

**Proof.** Fix `t` and put `l = Λ(t)`, so every height on `[0, t]` is `≥ l`.
* **Positive entries.** Pair silence gives `A(a, b) < h_a/h_b + h_b/h_a < K`; in particular every move
  coefficient `α < K`.
* **Depth.** Put `d(a) = 2(H − h_a)/l`, which lies in `[0, 2H/l]` and never decreases. For a move of `m` with
  pivot `p`:
  * **subtraction** `m' = m − αp`: `d(m') ≥ d(m) + 2`, since the height drops by `αh_p ≥ l`;
  * **flip with `α = 1`:** `d(m') ≥ d(p) + 1`, since `h_{m'} = h_p − h_m < h_p/2`;
  * **flip with `α ≥ 2`:** `d(m') ≥ d(m)`.
* **Claim:** `A(a, b) ≥ −β − K²(d(a) + d(b))`, with `β = max(M, 2K)`, by induction over the moves. For the pairs
  `(m', k)`:
  * **`k = p`:** `A(m', p) = ∓α ≥ −K`.
  * **Subtraction:** `A(m', k) = A(m, k) − αA(p, k)`. This is `≥ A(m, k)` if `A(p, k) ≤ 0`, and otherwise
    `> A(m, k) − K²`; the depth of `m'` gained 2.
  * **Flip with `α = 1`:** `A(m', k) = A(p, k) − A(m, k) ≥ A(p, k) − K`, and `d(m') ≥ d(p) + 1`.
  * **Flip with `α ≥ 2`:**
    * if `A(p, k) ≥ −1`, then `A(m', k) ≥ −2K`;
    * if `A(p, k) ≤ −2`, Flip silence gives `A(u, k) ≤ 0` for `u = 2m − αp` (using `A(u, p) = 0`), i.e.
      `A(m', k) ≥ A(m, k)`.

  Pairs not involving `m'` only gain slack, because depths never decrease.

### The `μ`-parametrization (every input)
* **Setup.** Let `x = λ₊∘C` and `y = λ₋∘C`. These are left eigenvectors of `c_E` for `ρ` and `ρ⁻¹`. Let
  `e±(E)` be the normalized versions (first nonzero entry 1). Then `x = μe₊` and `y = νe₋`, with
  `μν = Π(E) := π/(e₊E⁻¹e₋ᵀ)`, where `π = λ₊U⁻¹λ₋ᵀ`.
* **Heights.** The height row is `h(μ) = sμe₊ + Π(E)e₋/(sμ)`, a function of `(E, μ)` alone.
* **Determinism.** The next move, every rule test, the new Gram matrix and the factor `μ'/μ` all depend
  only on `(E, μ)`, with finitely many thresholds per `E`.
* **Same Gram.** Two states with the same `E` differ by `g ∈ G = {g ∈ GL_n(ℤ) : gᵀUg = U}`. By Lemma P,
  `μ(gC) = a(g)μ(C)`.
* **Window.** Positivity and `h ≤ H` confine `log|μ|` to a window of length
  `L = O(log H + n³ log(nD))` (nonzero eigenvector entries are `≥ (nD)^{−O(n²)}`), independent of `Λ`.

### Lemma O (count; Salem-type)
* **One visited state per `(E, μ)`.** The total height strictly decreases.
* **Discreteness.** On the `f_ρ`-component, `g` acts by `u ∈ ℚ(ρ)` with `uτ(u) = 1`. So
  `|σ_i(u)| = 1` at every circle place, and `a(G) = ±a₀^ℤ` is discrete, with
  `log₂ a₀ ≥ 1/(18n²)` (R15.2).
* **Count.** Visited states with Gram entries `≤ D` number at most `(2D + 1)^{n(n−1)/2}·2(1 + 26n²L)`.

### Lemma F (floors; Salem-type)
* **Norm identity.** `y = λ₋∘C = ετ(λ₊)∘C = ετ(x)`, so `ν = ετ(μ)`. At a circle place `σ_i` we have
  `σ_i∘τ = (complex conjugation)∘σ_i`, hence **`|σ_i(μ)|² = εσ_i(Π(E))`, which is determined by `E`.**
  At `ρ` and `ρ⁻¹`, `μ` and `ν = Π/μ` lie in the window.
* **Liouville floor.** So every conjugate of `μ` is bounded in terms of `E`. Hence
  `J(M_B) = h_B E_B⁻¹ h_Bᵀ = αμ² + β + γ/μ²` (with `α`, `β`, `γ` determined by `E`) is an element of
  `ℚ(ρ, s²)` of degree `≤ n(n+1)`, with bounded house. It is positive, so Liouville gives
  `J(M_B) ≥ (nDH)^{−poly(n)}`.
* **Recursion.** Feed this into the recursion of R7.2:
  * when the top `j` particles stay `≥ l` and the next one drops below `l/3`, the bottom group's lattice is
    frozen;
  * path-shadow silence gives `max_B h² ≥ J(M_B)/(k(1 + wk))`;
  * the Gram matrix at the split time comes from Lemma G plus one move.

  The result is `Λ ≥ (nMH)^{−n^{O(n)}}`.

**No coordinates are needed.** Lemma C of v1 (definite `R`) is not needed.

### Theorem (target)
On Salem-type inputs, the program as given (no cap, structural rules only) halts within `(nM)^{n^{O(n)}}`
iterations, for YES and NO inputs alike.

**To check:**
1. **The window:** every sign pattern of `e±`.
2. **Discreteness:** the action on the `f_ρ`-component, and the case `a(G) = {±1}`.
3. **Floors:**
   * the recursion constants;
   * the split-time Gram (one move past Lemma G);
   * the case `|B| = 1`. There the particle is frozen, and its height is itself `h_b(μ)`, so Liouville
     applies directly.
4. **Liouville:** the denominators of `λ±` and of `e±(E)`.

## 3. The open case: `f_ρ` has another root off the unit circle

This first happens in rank 4 (quartic `f_ρ` with four real roots, signature `(2,2)`).

**What fails.**
* `G_f` has rank `r ≥ 2`, so `a(G)` can be dense: the count per Gram fails.
* At an off-circle place `w ≠ ρ^{±1}`, only the product `σ_w(μ)σ_{τw}(μ)` is fixed: the floors fail.
* These blind parameters drift by at most `O(n² log D)` per step.

**Dynamical reduction (every input).** The run modulo `G` is an orbit of a deterministic
piecewise-translation map on `{(E, u = log|μ|)}`:
* it has `P = poly(n)` pieces per `E`;
* it has a strictly decreasing Lyapunov function `F_E(u) = A_E e^u + B_E e^{−u}`, the total height.

**Consequence.** On each branch of `F_E` the visited `u` values are monotone, so every threshold is crossed at
most once per branch. Between crossings the orbit is exactly periodic, with period `≤ N_G P` and translation
`c_ℓ = log|κ_ℓ|`, where `κ_ℓ = a(Y)` for the automorphism `Y` closing the cycle. So
`T ≤ poly(N_G P)·W/c_min`, with `N_G = (2D + 1)^{n²/2}`.
* **Salem-type:** `c_min ≥ log a₀`.
* **Otherwise:** `κ_ℓ` is a unit `≠ 1` with house `≤ D^{O(n²N_G P)}`, so Liouville gives only `exp(D^{O(n²)})`;
  floors degrade in the same way, so the bound is a tower of height `O(n)`.
* Baker's theorem gives a lower bound polynomial in the exponents, but with constants depending on the
  fundamental units of `ℚ(ρ)`, whose heights can be `exp((nM)^{O(n²)})`.

So the open problem is a Diophantine one:
* short realizable cycles must not have `κ` too close to 1;
* orbits must not approach thresholds too closely.

This is handed to the prover (`PROVER-PROMPT-TIMEBOUND.md`).

## 4. Polynomial time (target B), later

* **The macro.** One macro is the maximal block of first-found moves inside an affine stretch.
  * Along an affine pair, heights and Gram entries are linear in the number of steps, and the rule tests are
    polynomial in it. So the exit step is a least root, computable in closed form.
  * Affine parabolics of higher rank need a periodicity detector, as in the fueled affine macro of ACCEL-R.
* **YES side.** We need a polynomial count of macro-iterations in `(n, X)` for **first-found**. ACCEL-R gives
  `n¹³X²` for its own strategy; first-found is open (see the DESCENT program).
* **NO side.** Lemma O counts states, which is inherently pseudo-polynomial. Target B needs a geometric
  height loss per macro instead.
