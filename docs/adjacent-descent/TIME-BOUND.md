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
* `H` is the largest start height, `H ≤ (nM)^{O(n²)}`.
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

  The result is `Λ ≥ (nMH)^{−n^{O(2ⁿ)}}` (corrected from `n^{O(n)}`; see §2.1, item 3).

**No coordinates are needed.** Lemma C of v1 (definite `R`) is not needed.

### Theorem (target)
On Salem-type inputs, the program as given (no cap, structural rules only) halts within `(nM)^{n^{O(2ⁿ)}}`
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

## 2.1 Detailed check of items 1–4 (2026-11-29, by me)

**Item 0: running states have positive heights.** If some height is 0, the set of zero-height particles is
height-lower and has `J = 0`, so rule J fires at once. So while the program runs, every height is `> 0`, and
`Λ(0) ≥ (nM)^{−O(n²)}` (Liouville on `ψ(e_i)`).

**Item 1: the window. [OK]**
* **Setup.** Fix `E`. Put `α = s·e₊(E)` and `β = Π(E)·e₋(E)/s`, so `h_i(μ) = α_iμ + β_i/μ`. For `μ < 0`, replace
  `(α, β, μ)` by `(−α, −β, |μ|)`; this costs a factor 2 in counts.
* **Upper end.** Take `i` with `α_i ≠ 0` (one exists, since `e₊ ≠ 0`).
  * If `α_i > 0`, then `h_i ≤ H` gives `μ ≤ max(1, (H + |β_i|)/α_i)`.
  * If `α_i < 0`, then `h_i ≥ 0` forces `β_i > 0` and `μ² ≤ β_i/|α_i|`.
* **Lower end.** The same argument, applied to `1/μ` with any `j` such that `β_j ≠ 0`.
* **Length.**
  `W ≤ 2 log(2 + H + ‖α‖_∞ + ‖β‖_∞) + log(1/min_{α_i≠0}|α_i|) + log(1/min_{β_j≠0}|β_j|)`.
* **Sizes.**
  * `c_E = −E⁻¹Eᵀ` is an integer matrix with entries `≤ (2nD)^{n+1}`, and its characteristic polynomial is
    `χ_c`.
  * `e₊` is a row of `adj(ρI − c_E)` divided by one of its entries. The entries are `p(ρ)` with
    `p ∈ ℤ[t]`, `deg p < n` and coefficients `C_p ≤ (2nD)^{O(n²)}`.
  * `ρ^{±1}` are algebraic integers, since `χ_c` is monic with constant term `±1`. So a nonzero `p(ρ)` has
    `|p(ρ)| ≥ (nC_pρ^{n−1})^{−(n−1)}`, because its norm is a nonzero integer.
  * The same holds for `e₋`, for `q(E) = e₊E⁻¹e₋ᵀ` (nonzero, since `μνq = π ≠ 0`) and for `π`. Also
    `log ρ ≤ O(n log(nM))`.
* **Result.** `W = O(log(2 + H) + n³ log(nDM))`.

**Item 2: discreteness. [OK]**
* **`a` is a unit of `K`.** For `g ∈ G`, `λ₊g = aλ₊` with `a ∈ K = ℚ(ρ)`. Also `a` is an eigenvalue of the
  integer matrix `gᵀ`, and `g⁻¹` is integral, so `a` is a unit.
* **Conjugates of `a`.** Applying an embedding `σ` gives `σ(λ₊)g = σ(a)σ(λ₊)`, so `σ(a)` is the eigenvalue of `g`
  on the `σ(ρ)`-eigencovector.
* **`aτ(a) = 1`.** In the Salem-type case, `τ(λ₊)` is a left `ρ⁻¹`-eigenvector with first nonzero entry 1, so
  `λ₋ = ετ(λ₊)`. Applying `τ` to `λ₊g = aλ₊` gives `λ₋g = τ(a)λ₋`. Lemma P gives `λ₋g = a⁻¹λ₋`. Hence
  `aτ(a) = 1`.
* **Circle places.** There `σ∘τ = conj∘σ`, since both send `ρ ↦ 1/σ(ρ) = conj σ(ρ)`. So
  `|σ(a)|² = σ(aτ(a)) = 1`. The only real places are `ρ` and `ρ⁻¹`.
* **Discreteness.** `a(G)` is a subgroup of `ℝ^×`. Its elements with `|a| ∈ [½, 2]` are algebraic integers of
  degree `≤ n` whose conjugates all have modulus `≤ 2`, so they are finitely many. Hence `|a(G)|` is cyclic,
  generated by some `a₀ ≥ 1`.
* **Gap.** If `a₀ > 1`, pick `g` with `|a(g)| = a₀`. Then `a(g²) = a₀²` is a simple, strictly dominant real root
  of its minimal polynomial (its conjugates are `a₀^{−2}` and numbers of modulus 1), of degree `≤ n`. R15.2 gives
  `log₂ a₀ ≥ 1/(36n²)`.
* **Count.** At most `2(1 + 36n²W)` visited states per Gram matrix.

**Item 3: floors and the recursion. [OK with a CORRECTED exponent]**
* **Norm identity.** `ν = ετ(μ)`, because `y = ετ(x)` and `τ(e₊(E)) = e₋(E)`. So:
  * `|τ(μ)| = |Π|/|μ|`;
  * `|σ(μ)|² = |σ(Π(E))|` at each circle place.

  So `house(μ) ≤ exp(O(log(2 + H) + n³ log(nDM)))`.
* **Bottom group.** `J(M_B) ∈ L = ℚ(ρ, s²)`, with `[L : ℚ] ≤ n(n+1)`. Each embedding sends `s² ↦ ζs²`
  (`|ζ| = 1`), so every conjugate is bounded via `house(μ)` and the `E`-data.
* **Liouville.** Write `J = A/B` with `A` and `B` algebraic integers. Then `|N(A)| ≥ 1` gives
  `J ≥ (house(B)·max_φ|φ(J)|)^{−[L:ℚ]}`. So `log(1/J(M_B)) = O(n⁵ log(nDMH))`.
* **Path-shadow floor.**
  * For `|B| ≥ 2`: `b ≥ 0` (else `b < 0` fires), and `w ≤ (b + 1)^k ≤ (nD)^{O(n²)}`. Silence of the path shadow
    on the height-lower `B` gives `max_B h² ≥ J/(k + wk²)`.
  * For `|B| = 1`: the particle never moves, and `J({b}) = h_b²`.
* **Split-time Gram.** `D_{t_s} ≤ (1 + K)·D_{t_s−1}`, with `D_{t_s−1}` from Lemma G at `Λ(t_s − 1)`.
* **The recursion needs a pre-floor.**
  * **Definition.** A `(j, l)`-stretch starting at `t₀` has `h_[j] ≥ l` throughout, and the pre-floor is
    `λ₀ ≤ Λ(t₀ − 1)`, or `Λ(0)` when `t₀ = 0`.
  * **The split.** Split at the first `t_s` with `h_[j+1] < l/3`.
  * **First part.** It is a `(j+1, l/3)`-stretch with the same pre-floor.
  * **Second part.** It is a `(j+1, φ(λ'))`-stretch with pre-floor `λ' = min(λ₀, floor of the first part)`.
    Here `φ(λ)` is the path-shadow floor computed from `D(λ)`, and `L(φ(λ)) ≤ cn⁵L(λ)`, where
    `L(λ) = log(nMH/λ)`.
  * **Base case.** `Φ_n(l, λ₀) = l`.
* **Why the exponent changes.** Writing `L(Φ_j) ≤ A_j·max(L(l), L(λ₀))` gives `A_j ≤ cn⁵A_{j+1}²`: floors
  compound over **every earlier split in time**, and there are up to `2ⁿ` of them, not just over ancestors. So
  `A_1 = n^{O(2ⁿ)}`, and `Λ ≥ (nMH)^{−n^{O(2ⁿ)}}`.
* **Top level.** Path shadow on the full set (vacuously height-lower; `n ≥ 2`) gives
  `h_[1] ≥ φ₁ = (nM)^{−O(n³)}`.

**Item 4: Liouville denominators. [OK]** Covered by the `N(A)/N(B)` form in item 3. The denominators come from
the normalizing entries `p_{i₀}(ρ)` of `λ±` and from those of `e±(E)`; these are algebraic integers of bounded
house.

**Corrected theorem.** On Salem-type inputs, `T(n, M) ≤ (nM)^{n^{O(2ⁿ)}}`. This is still of the form
`f(n)·M^{g(n)}`. The squaring could be avoided only if the split floor did not depend on the global minimum
before the split. It does, through `D` (via Lemma G and the window).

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
