# Running time of adjacent descent (2026-11-29, in progress)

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

## 2. A new route for Lorentzian inputs [sketch; mine; needs checking]

**Lorentzian** means `A = U + Uᵀ` is nondegenerate of signature `(n−1, 1)` or `(1, n−1)`. This covers every
nondegenerate rank-3 input.

**Notation.**
* `h_i(t)` is the height of particle `i` at time `t`.
* `Λ(t) = min_i h_i(t)`. Heights never increase, so `Λ(t)` is also the minimum over all of `[0, t]`.
* `H` is the largest start height, with `H ≤ (nM)^{O(n)}` (R15 endpoint bounds).
* `A_t` is the symmetric Gram matrix and `E_t` the ordered Euler Gram matrix (upper unitriangular).

### Lemma G (Gram bound; every input, any signature)

**Statement.** While Pair and Flip are silent, every entry at time `t` satisfies
`|A_t(a, b)| ≤ M + 2K + 4K³` with `K = H/Λ(t) + 1`, i.e. `M + O((H/Λ)³)`.

**Proof.** Fix `t` and put `l = Λ(t)`. On `[0, t]` every height is `≥ l`.
* **Positive entries.** Pair silence gives `A(a, b) < h_a/h_b + h_b/h_a < K` whenever `A(a, b) > 0`. In
  particular every move coefficient satisfies `α < K`.
* **Depth.** Put `d(a) = 2(H − h_a)/l`, which lies in `[0, 2H/l]` and never decreases. A move of `m` with
  pivot `p` behaves as follows:
  * **Subtraction** `m' = m − αp`: the height drops by `αh_p ≥ l`, so `d(m') ≥ d(m) + 2`.
  * **Flip with `α = 1`:** here `h_m < h_p < 2h_m` and `h_{m'} = h_p − h_m < h_p/2`, so `d(m') ≥ d(p) + 1`.
  * **Flip with `α ≥ 2`:** `d(m') ≥ d(m)`.
* **Claim:** `A(a, b) ≥ −β − K²(d(a) + d(b))`, with `β = max(M, 2K)`, by induction over the moves. Pairs that do
  not involve `m'` only gain slack. For the pairs `(m', k)`:
  * **`k = p`:** `A(m', p) = ∓α ≥ −K`.
  * **Subtraction:** `A(m', k) = A(m, k) − αA(p, k)`. This is `≥ A(m, k)` if `A(p, k) ≤ 0`, and otherwise
    `> A(m, k) − K²`. Either way the claim holds, because `d(m')` gained 2.
  * **Flip with `α = 1`:** `A(m', k) = A(p, k) − A(m, k) ≥ A(p, k) − K`, and `d(m') ≥ d(p) + 1`.
  * **Flip with `α ≥ 2`:**
    * If `A(p, k) ≥ −1`, then `A(m', k) ≥ −α − K ≥ −2K`.
    * If `A(p, k) ≤ −2`, Flip silence gives `A(u, p + k) ≤ 0` with `u = 2m − αp`. Since `A(u, p) = 0`, this
      says `A(u, k) ≤ 0`, i.e. `A(m', k) ≥ A(m, k)`, and `d(m') ≥ d(m)`.

**What it fixes.** Compared with R7.1, nothing compounds across bins or stretches. The Gram is polynomial in
`H/Λ`.

### Lemma O (orbit count)

**States with the same Gram differ by an automorphism.** If two states `C` and `C'` have the same ordered
Euler Gram `E`, then `g = C'C⁻¹` satisfies `gᵀUg = U`. So `g` lies in
`G = {g ∈ GL_n(ℤ) : gᵀUg = U}`, and it commutes with `c`. By Lemma P (Lean `lemmaP`, using `EigenCheck` and
`λ±² ≠ 1`), `λ₊g = aλ₊` and `λ₋g = a⁻¹λ₋`. So the height row of `gC` is `s·a·x + y/(s·a)`, where
`x = λ₊∘C` and `y = λ₋∘C`.

**Consequences:**
* **(a) One visited state per pair `(E, a)`.** An automorphism with `a = 1` preserves every height, and
  the total height strictly decreases along the run, so two such states are never both visited.
* **(b) Window.** We have `x ∝ e₊(c_E)` and `y ∝ e₋(c_E)`, the eigenvectors of `c_E = −E⁻¹Eᵀ`, and the product
  of the two scales is `π/(e₊E⁻¹e₋ᵀ)`, with `π = λ₊U⁻¹λ₋ᵀ`. So positivity of all heights together with `h ≤ H`
  confine `log|a|` to a window of length `L = O(log H + n²·log(nD))`, which does **not** depend on `Λ`.
  Nonzero eigenvector entries are `≥ (nD)^{−O(n²)}`.
* **(c) Lorentzian case.** Let `P` be the `λ±` plane, of signature `(1, 1)`. Then `A` is definite on the
  rest `R = P^⊥`, and `G` acts on `R` orthogonally. So `a(G) ⊂ ℝ^×` is discrete, equal to `±a₀^ℤ`:
  * the elements with `|a| ≤ 2` form a bounded set of integer matrices, hence a finite one;
  * `a₀` is a simple, strictly dominant root of `χ_g`, so `log₂ a₀ ≥ 1/(18n²)` (R15.2).

  So a window contains at most `2 + 36n²L` values of `a`.

**Count.** Every visited state with Gram entries `≤ D` lies among
`(2D + 1)^{n(n−1)/2}·(2 + 36n²L)` possibilities.

### Lemma C (coordinates; Lorentzian)

If a state has Gram entries `≤ D` and heights `≤ H`, its vectors have coordinates `≤ (nMDH)^{poly(n)}`.
* By (b), `λ±(γ)` are bounded.
* `A_R(γ) = 2 − A_P(γ)` is bounded, and `A_R` is definite with constant `(nM)^{−O(n)}`.

### Lemma F (floors)

This follows the recursion of R7.2, with the bounds above in place of `F^a` and box enumeration.

**Setup.** Split at the first time the `(j+1)`-st largest height falls below `l/3` while the top `j` stay
`≥ l`. The bottom group `B` then never uses a top pivot. So its lattice `M_B` is frozen, and `J(M_B)` and
`b(M_B)` are constant.

**The floor.** Path-shadow silence gives `max_B h² ≥ J(M_B)/(k(1 + wk))`, since
`J = Σh_i² + Σ_{i<j} P_ij h_i h_j ≤ Σh_i² + wΣ_{i<j} h_i h_j`. Here:
* `J(M_B) ∈ ℚ(ρ, s²)`, of degree `≤ n(n+1)`, and is positive;
* Liouville applies with the coordinates from Lemma C at the split time;
* the Gram there comes from Lemma G, plus one move of growth.

**Result.** `Λ ≥ (nMH)^{−n^{O(n)}}`.

### Theorem (target)

For Lorentzian inputs, the program as given halts within `(nM)^{n^{O(n)}}` iterations on YES and NO inputs alike.
* It uses only Pair, Flip, J, `b < 0` and path shadow.
* It needs no cap and no calibrated rule.
* By Lemma G, `D = O(M + (H/Λ)³)`. Combine Lemma O's count with Lemma F's floor.

This would be the first bound of the form `f(n)·M^{g(n)}` for the structural rules. Here `g(n) = n^{O(n)}`;
the tower came from coordinate propagation, which Lemma C removes.

**To check:**
1. **Lemma O(b):** the window needs some coordinate with `x_i ≠ 0` for the upper end of `a`, and some
   coordinate with `y_i ≠ 0` for the lower end. Every sign pattern has to be checked.
2. **Lemma O(c):** the case `a(G) = {±1}`; and that `a₀ > 1` really is simple and dominant in `χ_g`. The other
   eigenvalues of `g` lie on the unit circle because `g` is orthogonal on a definite `R`.
3. **Lemma F:** the bottom group's floor uses coordinates at the split time. These are controlled by Lemma C,
   which needs the Gram there; Lemma G gives that via `Λ` just before the split, and one move adds a factor
   `(1 + K)`. Then write out the recursion constants.
4. **Liouville for `J`:** denominators of `λ±` (they come from adjugate rows) and the degree.

## 3. Where general signatures break

If `R` is indefinite, `G` can act hyperbolically on `R`, in directions `ψ` cannot see. Then:
* `a(G)` need not be discrete, so the count per Gram in (c) fails;
* Lemma C fails, because coordinates are no longer controlled by the Gram and heights.

This is the quantitative face of the blind directions in STEPBOUND §6. The qualitative proof (Theorem C⁺)
does not care, because it uses only one-sided convergence on the pencil. A rate needs a new idea, for
example:
* auxiliary potentials from the other off-circle eigencovectors (used in the analysis only), or
* Baker-type bounds for `|a − 1|`. These are effective, but need control of exponent sizes.

## 4. Polynomial time (target B), later

* **The macro.** One macro is the maximal block of first-found moves inside an affine stretch.
  * Along an affine pair, heights and Gram entries are linear in the number of steps, and the rule tests are
    polynomial in it. So the exit step is a least root, computable in closed form.
  * Affine parabolics of higher rank need a periodicity detector, as in the fueled affine macro of ACCEL-R.
* **YES side.** We need a polynomial count of macro-iterations in `(n, X)` for **first-found**. ACCEL-R gives
  `n¹³X²` for its own strategy; first-found is open (see the DESCENT program).
* **NO side.** Lemma O counts states, which is inherently pseudo-polynomial. Target B needs a geometric
  height loss per macro instead.
