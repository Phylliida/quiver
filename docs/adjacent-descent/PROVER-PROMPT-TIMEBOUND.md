# Prover prompt: a pseudo-polynomial step bound for adjacent descent (the non-Salem case)

You are asked to prove an explicit **worst-case bound on the number of iterations** of a short
deterministic algorithm that decides mutation-acyclicity of quivers.
* The algorithm is known to halt on every input, and to answer correctly.
* A bound of the required form is already proved for a large class of inputs (§4).
* You are asked to prove it for **all** inputs.

This prompt is self-contained.
* **[proved]** marks a statement with a complete proof, which you may use.
* **[proved; check]** marks our own recent proofs, given here in enough detail to check. Check them rather than
  trust them.
* **[data]** marks numerical evidence.

## 0. The task

Find explicit functions `f(n)` and `g(n)`, and prove the following. Let `U` be any `n × n` integer upper
unitriangular matrix with `max |U_ij| ≤ M` on which the program's assertions pass (§1–§2). Then the program of
§1–§2 halts within `f(n)·M^{g(n)}` iterations.

**Only a complete proof is wanted.**
* **Every input in the domain must be covered:** every rank `n`, every signature of `A = U + Uᵀ`, every
  factorization of the characteristic polynomial of `c`. That includes, in particular, the inputs on which the
  minimal polynomial of `ρ` has roots off the unit circle other than `ρ^{±1}`. These are the open case (§5).
* **Already settled (§4), so do not resubmit:** inputs on which every root of the minimal polynomial of `ρ`
  other than `ρ^{±1}` lies on the unit circle. This covers every input of rank 3. The tools of §4 are yours to
  use.
* **The following are not wanted**, and an answer consisting of them will not be used:
  * proofs for special classes, such as fixed rank (for example `n = 4`), signature `(2,2)` only, irreducible
    characteristic polynomial only, or generic inputs only;
  * bounds not of the form `f(n)·M^{g(n)}`, in particular bounds that are doubly exponential or of tower type in
    `M`;
  * bounds that rely on an entry cap, a step counter, or any rule calibrated by a size estimate (see the end of
    this section);
  * lower-bound examples;
  * descriptions of where an argument stops.
* If your argument leaves a case open, keep working on that case until it is closed, and then write up the
  complete proof.

**Bound the program as given.** You may not add a step counter, an entry cap, or any size threshold. You may
add a new **structural** stopping rule, under four conditions:
* its definition uses only the current state (and the run so far), `U` and `ψ`;
* no constant derived from a size estimate enters it (no cap, no Liouville or norm bound, no rounding of `ψ` at a
  precision chosen from such a bound);
* it costs polynomial time per step;
* you prove it sound by the principle of §3.

**Why the target has this shape.** Polynomial in `log M` is impossible. The input
`U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]]` (`k` even) is mutation-acyclic and needs `k/2 + 1` moves
under any sequence of moves [proved]. So `T(3, M) ≥ M/2` roughly.

---

## 1. The algorithm

### Data

* The input is an integer **upper unitriangular** `n × n` matrix `U`, obtained from the quiver; think of
  it as an Euler form.
* `χ(x,y) = xᵀUy` and `A = U + Uᵀ`. So `A` is symmetric with diagonal 2, and `χ(x,x) = A(x,x)/2`.
* `c = −U⁻¹Uᵀ` is the Coxeter transformation. It equals `s_{e₁} ⋯ s_{eₙ}`, where
  `s_v(x) = x − A(x,v)v`, and it preserves `A`. Its characteristic polynomial `χ_c(t) = det(tU + Uᵀ)`
  is reciprocal.

### The beacon

* `ρ` is the eigenvalue of `c` of largest modulus. It is assumed simple, real and strictly dominant;
  the program asserts this.
* `λ₊` and `λ₋` are left eigenvectors (covectors) for `ρ` and `ρ⁻¹`. Each is normalized so that its
  first nonzero entry is 1, so the entries lie in `K = Q(ρ)`.
* The relative sign follows the **sign rule** `χ(x,x) > 0` for `x = U^{−T}(λ₊ + λ₋)ᵀ`.
* The beacon is `ψ = sλ₊ + λ₋/s` with **`s² = 2^{1/(n+1)}`**, which has degree `n + 1` over `Q`.
* The **height** of an integer vector `z` is `ψ(z)`.

### States, moves and the first-found rule

* A **state** is an ordered basis `(γ₁, …, γₙ)` of `Zⁿ` whose χ-Gram matrix `G_ab = χ(γ_a, γ_b)` is
  **upper unitriangular**. Every state vector is then a real root, `A(γ,γ) = 2`.
* The start is `γ_i = ±e_i`, with signs chosen so that all heights are positive. Heights stay positive.
* **Precedence:** `≺` is the transitive closure of the relation "`a < b` and `G_ab ≠ 0`". A pair
  `a < b` is wiggle-adjacent if there is no `r` with `a ≺ r ≺ b`.
* **Moves** at a wiggle-adjacent pair with `α := G_ab > 0`. Put `L = {r ∈ (a,b) : r ≺ b}` and let `R` be
  the rest of `(a,b)`. Reorder as `[0..a) + L + [a, b] + R + (b..n)`, and put the moved pair at positions
  `p = a + |L|` and `p + 1`. The two moves are:
  * `σ`: `γ_b ← ±(γ_b − αγ_a)`, placed before `γ_a`;
  * `σ⁻¹`: `γ_a ← ±(γ_a − αγ_b)`, placed after `γ_b`.
* A move is **admissible** iff `|ψ(γ_moved − αγ_pivot)| < ψ(γ_moved)`, i.e. the replaced height strictly
  decreases. The sign `±` makes the new height positive.
* **First-found:** scan pairs `(a,b)` in lexicographic order, try `σ` before `σ⁻¹`, and take the first
  admissible move.
* **Halting without a rule:** the run halts when no admissible move exists. The output is YES iff the
  final χ-Gram has all off-diagonal entries `≤ 0` ("obtuse") and a final certificate check passes.

Reference implementation of one move (Sage):

```python
def descend_adjacent(C, beacon, U):
    n = C.nrows(); G = C * U * C.T
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a,b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a,b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = C[moved] - al*C[pivot]
            if abs(r*beacon) < C[moved]*beacon:
                v = r if r*beacon > 0 else -r
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return (a, b), matrix(rows)
    return False      # halt
```

An **iteration** is one evaluation of the rules of §2 followed by one move. `T(n, M)` counts iterations.

---


## 2. The stopping rules and assertions

**Assertions before the loop:**
* `ρ` is real, simple and strictly dominant, with `ρ² ≠ 1`;
* the left eigenspaces of `c` for `ρ` and `ρ⁻¹` are one-dimensional.

Inputs failing an assertion are outside the domain. Below, `ρ > 1`; the case `ρ < −1` is identical with `|ρ|`.

**The rules.** At every state, with `h_i = ψ(γ_i)`, `A_ij = A(γ_i, γ_j)` and
`E = (χ(γ_i, γ_j))` (upper unitriangular), the program answers NO if any of the following fires. They are
checked before each move.

* **Pair.** `h_i² + h_j² − A_ij h_i h_j ≤ 0` for some `i ≠ j`.
* **Tri.** Three state vectors have `|A_ij| = |A_ik| = |A_jk| = 2` and `A_ij A_ik A_jk = 8`.
* **Flip.** Take the move that first-found selects, before it is applied. Suppose it is a flip
  `m' = αp − m` (`m` the moved vector, `p` the pivot) with `α ≥ 2`. Put `u = 2m − αp`. Fire if some other
  state vector `k` has `A(p, k) ≤ −2` and `A(u, p + k) > 0`.
* **Height-lower sets.** A set `S` of positions is height-lower if every height in `S` is strictly smaller than
  every height outside `S`. For such an `S`, taken in state order, let:
  * `E_S` be its χ-Gram (upper unitriangular), with inverse `P = E_S⁻¹`;
  * `h_S` be its height row, and `k = |S|`;
  * `J(S) = h_S P h_Sᵀ`, and `b(S) = k − tr(P E_Sᵀ)`, which is an integer.
* **J.** `J(S) ≤ 0` for some nonempty height-lower `S`.
* **`b < 0`.** `b(S) < 0` for some height-lower `S`.
* **Path shadow.** For some height-lower `S` with `k ≥ 2` and `b(S) ≥ 0`, with `m = ⌊√b⌋` and
  `w = m(1 + m)^{k−2}`: `Σ_{i∈S} h_i² + w Σ_{i<j in S} h_i h_j < J(S)`.

**Invariance [proved].** `J(S)` and `b(S)` depend only on the lattice `span_ℤ S`, not on the basis. `J` is
the χ-dual norm of `ψ` restricted to the span, and `b = k + tr(c_S)` with `c_S = −E_S⁻¹E_Sᵀ`.

**Cost.** Polynomial per iteration, in exact arithmetic over `ℚ(ρ, s)`.

---

## 3. What is proved about the program [proved]

* **Basic invariants.** Gram matrices stay upper unitriangular. Every state vector is a real root
  (`A(γ, γ) = 2`). Heights stay `≥ 0`, each particle's height (a vector followed through the moves) never
  increases, and **the total height strictly decreases**.
* **Correctness.** A YES answer is correct. On a mutation-acyclic input, at the relevant ordering and the
  program's `s`, no rule fires and the run ends obtuse.
* **Soundness principle (obtuse shadow).** Suppose a run ends obtuse. Then its final basis is the simple
  modules of `kQ` for an acyclic quiver `Q`, and `ψ > 0` on all positive roots. For any visited state and any
  subset `S` of it, `S` is a complete exceptional sequence in a wide subcategory equivalent to `mod kQ_S`.
  So there are a nonnegative integral invertible `C` and a nonnegative integral strictly upper triangular
  `N` with `E_S = C(I − N)Cᵀ` and `h_S = Cd`, where `d > 0` (the simple heights). A new rule is sound if it
  can never fire in this situation.
* **Halting (qualitative).** Suppose a run were infinite. Then the following holds:
  * Each particle has a limit height; `Z` is the set of particles with limit 0.
  * **If `Z ≠ ∅`:**
    * eventually `Z`-particles use only `Z`-pivots, so their lattice and its `J`, `b` are constant;
    * then J, `b < 0` or the path shadow fires, because the `Z`-heights tend to 0;
    * silence of the path shadow gives `J(S) ≤ Σh_i² + wΣh_ih_j`.
  * **If `Z = ∅`:**
    * Pair and Flip silence bound the Gram matrix;
    * finitely many Gram matrices then contradict Theorem C⁺ below.
* **Lemma P.** Let `g ∈ GL_n(ℤ)` with `gᵀUg = U`. Then `g` commutes with `c`, and `λ₊g = aλ₊`, `λ₋g = a⁻¹λ₋`
  for some real `a ≠ 0`.
  * The first two facts follow from simplicity.
  * The exponent `−1` holds because `π = λ₊U⁻¹λ₋ᵀ ≠ 0` is `g`-invariant.
* **Theorem C⁺.** A run whose Gram matrices take finitely many values is finite.
  * **Setup.** A Gram matrix recurs at times `τ_k`, with states `M_k·S₀` for automorphisms `M_k`. Then
    `ψ∘M_k = s a_k λ₊ + λ₋/(s a_k)` lies on the pencil.
  * **Limit orbit.** By compactness the parameters `a_k` converge, from one side, to some `a_∞`. For
    parameters on that side close to `a_∞`, the run from `S₀` follows a fixed move sequence (the limit
    orbit) for as many steps as one likes.
  * **Pigeonhole.** At `θ_∞ = pen(a_∞)` the heights along the limit orbit are permuted, since their total is
    the limit of the total height. Pigeonhole on (Gram matrix, `θ_∞`-heights) gives an automorphism fixing
    `θ_∞`.
  * **Contradiction.** By Lemma P it fixes the whole pencil, so two actual times have equal total height, a
    contradiction.
  * **No rate.** The argument is qualitative.

---

## 4. The settled case: a step bound when `ρ` is Salem-type [proved; check]

**Notation.**
* `f_ρ` is the minimal polynomial of `ρ` over `ℚ`. The input is **Salem-type** if every root of `f_ρ` other
  than `ρ^{±1}` lies on the unit circle.
* For a state at time `t`, `Λ(t)` is its least height. Since heights never increase, `Λ(t)` is also the least
  height on `[0, t]`.
* `H` is the largest start height; `H ≤ (nM)^{O(n²)}` (adjugate entries at `ρ^{±1}`, divided by the normalizing entry, which is bounded below by its norm).
* `D` is the largest absolute value of an off-diagonal Gram entry.

### 4.1 Lemma G (Gram bound; every input)

**Statement.** While Pair and Flip are silent, every entry at time `t` satisfies
`|A_t(a, b)| ≤ M + 2K + 4K³`, where `K = H/Λ(t) + 1`.

**Proof.** Fix `t` and put `l = Λ(t)`; every height on `[0, t]` is `≥ l`.
* **Positive entries.** Pair silence gives `A(a, b) < h_a/h_b + h_b/h_a < K` whenever `A(a, b) > 0`. In
  particular every move coefficient satisfies `α < K`.
* **Depth.** Put `d(a) = 2(H − h_a)/l`, which lies in `[0, 2H/l]` and never decreases. For a move of `m` with
  pivot `p`:
  * **subtraction** `m' = m − αp`: `d(m') ≥ d(m) + 2`, since the height drops by `αh_p ≥ l`;
  * **flip with `α = 1`:** `d(m') ≥ d(p) + 1`, since `h_m < h_p < 2h_m` and `h_{m'} = h_p − h_m < h_p/2`;
  * **flip with `α ≥ 2`:** `d(m') ≥ d(m)`.
* **Claim:** `A(a, b) ≥ −β − K²(d(a) + d(b))`, with `β = max(M, 2K)`, by induction over the moves. For the pairs
  `(m', k)`:
  * **`k = p`:** `A(m', p) = ∓α ≥ −K`.
  * **Subtraction:** `A(m', k) = A(m, k) − αA(p, k)`. This is `≥ A(m, k)` if `A(p, k) ≤ 0`, and otherwise
    `> A(m, k) − K²`; the depth gained 2.
  * **Flip with `α = 1`:** `A(m', k) = A(p, k) − A(m, k) ≥ A(p, k) − K`, and `d(m') ≥ d(p) + 1`.
  * **Flip with `α ≥ 2`:**
    * if `A(p, k) ≥ −1`, then `A(m', k) ≥ −α − K ≥ −2K`;
    * if `A(p, k) ≤ −2`, Flip silence gives `A(u, p + k) ≤ 0`. Since `A(u, p) = 2α − 2α = 0`, this means
      `A(u, k) ≤ 0`, i.e. `A(m', k) = αA(p, k) − A(m, k) ≥ A(m, k)`.

  Pairs not involving `m'` only gain slack, because depths never decrease.

So the Gram matrix is polynomial in `H/Λ`, and nothing compounds over time.

### 4.2 The `μ`-parametrization and determinism (every input)

* **Setup.** For a state `C` (columns `γ_i`) with Euler Gram `E`, the vectors `x = λ₊∘C` and `y = λ₋∘C` are
  left eigenvectors of `c_E = −E⁻¹Eᵀ = C⁻¹cC` for `ρ` and `ρ⁻¹`. Let `e±(E)` be the normalized ones (first
  nonzero entry 1). Then `x = μe₊` and `y = νe₋`, and the invariance of `π` gives
  `μν = Π(E) := π/(e₊E⁻¹e₋ᵀ)`.
* **Heights.** The height row is `h(μ) = sμe₊ + Π(E)e₋/(sμ)`, a function of `(E, μ)` only. The total height
  is `F_E(μ) = A_E μ + B_E/μ`.
* **Determinism.** The selected move, the sign choice, every rule test, the next Gram matrix `E'` and the
  ratio `μ'/μ` are all functions of `(E, μ)`.
  * For fixed `E`, each test is the sign of a Laurent polynomial in `μ` of degree `≤ 2`, so it changes at
    `O(1)` points.
  * So `μ`-space splits into `P = poly(n)` pieces on which the step is constant.
* **Same Gram.** Two states with the same `E` differ by `g = C'C⁻¹ ∈ G = {g ∈ GL_n(ℤ) : gᵀUg = U}`, and
  `μ(C') = a(g)μ(C)` by Lemma P.
  * Heights depend on `(E, μ)` alone, and total height strictly decreases, so **at most one visited state
    has a given `(E, μ)`**.
* **Window.** Positivity of all heights, together with `h ≤ H`, confines `log|μ|` to an interval of length
  `W = O(log(2 + H) + n³ log(nDM))`, which does not depend on `Λ`.
  * For the upper end, use any `i` with `e₊_i ≠ 0`; for the lower end, any `j` with `e₋_j ≠ 0`.
  * Nonzero entries of `e±(E)` are `≥ (nD)^{−O(n²)}`, since they are ratios of adjugate entries of an integer
    matrix of size `(nD)^{O(n)}`.

### 4.3 Lemma O (count; Salem-type)

* **`G` acts on the `f_ρ`-part by units.** On `ker f_ρ(c)`, `g` acts as multiplication by an algebraic
  integer `u ∈ ℚ(ρ)`, with `a(g) = u` at `ρ`.
  * For Salem-type inputs `f_ρ` is reciprocal, since a circle root `z` has `z̄ = 1/z`, so `f_ρ` and its
    reciprocal share a root. So `τ : ρ ↦ ρ⁻¹` is an automorphism of `ℚ(ρ)`.
  * Preserving `χ` forces `uτ(u) = 1`. So `|σ(u)| = 1` at every circle place `σ`.
* **Discreteness.** Elements with `|a| ∈ [½, 2]` have all conjugates bounded, so they are finitely many. So
  `a(G) = ±a₀^ℤ`, where `a₀ > 1` is a simple, strictly dominant root of a monic integer polynomial of degree
  `≤ n`.
* **Gap.** Such a root satisfies `log₂ a₀ ≥ 1/(18n²)` (a general Perron-gap lemma [proved]).
* **Count.** By §4.2 the visited states with Gram matrix `E` have distinct `μ ∈ μ₀·a(G)` inside a window of
  length `W`. So visited states with Gram entries `≤ D` number at most
  `(2D + 1)^{n(n−1)/2}·2(1 + 26n²W)`.

### 4.4 Lemma F (floors; Salem-type)

* **Norm identity.** `y = λ₋∘C = ετ(λ₊)∘C = ετ(x)` (`ε = ±1` from the sign rule), so `ν = ετ(μ)`.
  * At a circle place `σ` we have `σ∘τ = (complex conjugation)∘σ`, hence **`|σ(μ)|² = εσ(Π(E))`**, which is
    determined by `E`.
  * At `ρ`, `μ` lies in the window. At `ρ⁻¹`, `τ(μ) = εΠ/μ`.
  * So **every conjugate of `μ` is bounded by `(nDH)^{poly(n)}`**, although the coordinates of the state
    vectors are not.
* **Frozen groups.** Suppose the `j` largest heights stay `≥ l`, and the `(j+1)`-st falls below `l/3` at time
  `t_s`. From `t_s` on, the bottom group `B` never uses a top pivot, since a move needs `0 < αh_p < 2h_m`. So
  its lattice is frozen, and `J(M_B)` is constant.
* **Floor.** `J(M_B) = h_B E_B⁻¹ h_Bᵀ = αμ² + β + γ/μ²`, where `α, β, γ` are determined by `E_{t_s}`. It lies in
  `ℚ(ρ, s²)` (degree `≤ n(n+1)`), is positive (J is silent), and has bounded conjugates. So Liouville gives
  `J(M_B) ≥ (nD_{t_s}H)^{−poly(n)}`.
  * Path-shadow silence then gives `max_B h² ≥ J(M_B)/(k(1 + wk))`.
  * A single frozen particle has constant height `h_b(μ)`, and Liouville applies to it directly.
* **Gram at the split.** `D_{t_s}` is controlled by Lemma G at `t_s − 1`, plus one move (factor `1 + K`).
* **Recursion.**
  * **Stretches.** A `(j, l)`-stretch has `h_[j] ≥ l` throughout and a pre-floor `λ₀ ≤ Λ(t₀ − 1)` (with
    `λ₀ = Λ(0)` when `t₀ = 0`). Split it at the first `t_s` with `h_[j+1] < l/3`:
    * the first part is a `(j+1, l/3)`-stretch with the same pre-floor;
    * the second part is a `(j+1, φ(λ'))`-stretch with pre-floor `λ' = min(λ₀, floor of the first part)`.

    Here `φ(λ)` is the floor computed with `D` taken from Lemma G at `λ`.
  * **Growth.** With `L(λ) = log(nMH/λ)` we have `L(φ(λ)) ≤ cn⁵·L(λ)`.
  * **Compounding.** Floors compound over every earlier split in time, and there are up to `2ⁿ` of them. So the
    least height of the whole run is `Λ ≥ (nMH)^{−n^{O(2ⁿ)}}`.
  * **Top level.** Path shadow on the full set gives `h_[1] ≥ (nM)^{−O(n³)}`.
  * **Positive heights.** Running states have all heights `> 0`: a zero height makes J fire on the set of
    zero-height particles.

### 4.5 Theorem [proved; check]

On Salem-type inputs the program halts within `(nM)^{n^{O(2ⁿ)}}` iterations, on YES and NO inputs alike.
* Lemma F gives `Λ`.
* Lemma G gives `D = O(M + (H/Λ)³)`.
* Lemma O counts the states.

---

## 5. The open case, and why §4 does not reach it

Here `f_ρ` has a root off the unit circle other than `ρ^{±1}`, possibly non-reciprocal. This first happens in
rank 4: a quartic `f_ρ` with four real roots, where `A` has signature `(2,2)`.

**What breaks.**
* **(B1) Counting.** The unit group acting on the `f_ρ`-part has rank `r ≥ 2`, so `a(G)` can be dense in
  `ℝ^×`. Infinitely many states share a Gram matrix and a window, and the count of §4.3 fails.
* **(B2) Floors.** At an off-circle place `w ≠ ρ^{±1}`, only the product `σ_w(μ)σ_{w'}(μ)` is fixed by `E`
  (`w'` the partner place). The individual conjugates, the "blind parameters", are not, and Liouville for
  `J(M_B)` needs them.
* **(B3) Naive closure fails.**
  * Each step multiplies `μ` by a factor determined by `(E, move)`, whose conjugates are `≤ (nD)^{O(n²)}`. So
    blind parameters drift by `O(n² log(nD))` per step.
  * Baker's theorem then separates the `a`-values in a window polynomially in the drift. So visits per Gram
    are `≤ poly(t)` after `t` steps, and floors are `≥ exp(−O(t))`.
  * Both give `T ≤ (stuff)·poly(T)`, which bounds nothing.
* **(B4) Baker's constants depend on the input.** They involve the heights of fundamental units of `ℚ(ρ)`,
  which can be `exp((nM)^{O(n²)})`, so they do not give `M^{g(n)}`.

**A useful picture [proved: the two facts below].** By §4.2 the run modulo `G` is an orbit of a deterministic
map on pairs `(E, log|μ|)`:
* it has `P = poly(n)` pieces per `E`, and is a translation in `log|μ|` on each piece;
* the total height `F_E` is a strictly decreasing Lyapunov function.

The two facts:
* **(i) Short candidate periods.** Any `N_G P + 1` consecutive steps (`N_G` the number of Gram matrices)
  repeat a pair (Gram matrix, piece). From there the orbit repeats the same moves, translated by
  `c = log|a(Y)|`, until some visit lands in a different piece. Here `Y` is the automorphism relating the two
  states.
* **(ii) Long stretches need `a(Y)` near 1.** A stretch of `m` exact repetitions keeps `log|μ|` in the window,
  so `m·|log|a(Y)|| ≤ W`.

In the Salem-type case `|log a(Y)| ≥ log a₀` bounds every stretch. In the open case a long run needs cycles of
the Gram graph whose automorphism has `a(Y)` extremely close to 1, together with huge blind parameters.
Theorem C⁺ shows qualitatively that this cannot go on forever. What is missing is a rate.

**[data]**
* The rule-free program has known non-terminating runs (ranks 5–10). With a closely related rule set (Pair,
  Flip, J and path shadow, plus two other rules), a rule fires on all of them within 25 steps.
* The heights of vanishing particles decay geometrically.
* YES runs take at most 20 steps on 117 random inputs with entries up to `4·10¹²`.

---

## 6. Pitfalls and dead ends

* **The total height alone gives nothing.** A flip lowers it by `2h_m − αh_p`, which can be arbitrarily small.
* **Counting states with bounded entries** gives only the cap-type bound. Coordinates are not controlled by
  heights and Gram matrices in the open case.
* **Making the qualitative proof effective step by step** gives a tower. Its three sources are:
  * coordinate propagation;
  * pigeonhole over Gram matrices, with return maps of entry size `(1 + K)^q`;
  * floors from box enumeration.

  §4 removes them in the Salem-type case. In the open case the blind parameters bring them back.
* **The Schmidt subspace theorem is ineffective**, so it gives no explicit `T`.
* **Changing `s` cannot help with blind directions.** Every pencil member `σλ₊ + λ₋/σ` vanishes on the
  rational subspace where `ψ` is blind.
* **Potentials of the form `log ψ + c·(hyperbolic distance)`** fail near generic boundary directions of an
  indefinite block of signature `(2,2)`. There, roots with `ψ ≈ ‖z‖⁻¹` are plentiful.

---

## 7. What to report

* The explicit `f(n)` and `g(n)`, with a complete proof covering every input of the domain. Exact statements
  are needed for every cited theorem, with explicit constants for effective Diophantine results.
* For any new structural rule: its exact definition, its soundness proof by the principle of §3, and its cost
  per step.
