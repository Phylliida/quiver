# Prover prompt: a linear-in-X macro-step bound for accelerated root descent

This prompt is self-contained. **[proved]** marks a statement with a complete proof, which you may use.
**[data]** marks numerical evidence.

## 0. The goal

In the setting of §1–§3, give a deterministic descent strategy and prove the following. From any start
state, it reaches the simple system `Π_φ` after at most
$$c\cdot n^k\,(X+1)$$
macro-steps, where:
* `c` and `k` are explicit absolute constants (any fixed `k`; the essential requirement is linearity in `X`);
* `X = log₂(H₀/h_min)`, with `H₀` the largest starting height and `h_min` the least height of a simple root;
* every macro-step is one of the four types of §3 and is computable in time polynomial in `n` and the bit
  size of the current state.

You may choose the strategy freely: which pair or vector to act on, the recursion, and how reductions are
played. The known strategy (§4) has a proved bound of order `n¹³X²`, while the data (§5) shows about
`1.6(X+1)` macro-steps.

**Only a complete proof is wanted.**
* The answer must prove the theorem above for **every** connected symmetric generalized Cartan matrix `A`:
  every rank `n`, every type, wild and indefinite included. It must give explicit `c` and `k`.
* The following are **not wanted**, and an answer consisting of them will not be used:
  * proofs for special classes of `A` (fixed or small rank, restricted multiplicities, positive semidefinite
    `A`, no affine principal submatrix, and the like);
  * additional potentials or charges that pay for only some of the steps;
  * lower-bound examples;
  * descriptions of where an argument stops.
* If your argument leaves a case open, keep working on that case until it is closed, and then write up the
  complete proof.
* **Already settled** (§4), so do not resubmit them:
  * multiplicities in `{0} ∪ ℤ_{≥3}`;
  * no affine principal submatrix;
  * rank `n = 3`;
  * positive semidefinite `A`;
  * target chambers inside, or within ordinary gallery distance `poly(n)(X+1)` of, a proper standard parabolic
    subgroup (§4c, (C5)–(C6));
  * chamber changes `w = uv` with disjoint supports, when the strategy is given the supports (§4c, (C9));
  * the impossibility of charging each reduction to its own drop in `Ψ`.
* Chamber-level statements alone (block decompositions of the chamber change `w`, as in §4c) are also not
  wanted. §4c already contains the strongest one known; what is missing is the transfer to state macro-steps.

## 1. Setting

* **Form and roots.** `A` is a connected symmetric generalized Cartan matrix of size `n`: integers with
  `a_ii = 2` and `a_ij = a_ji ≤ 0`, of any type (wild included).
  * The form on `ℤⁿ` is `⟨x,y⟩ = xᵀAy`, with simple reflections `s_i(x) = x − ⟨x,e_i⟩e_i`.
  * The Weyl group is `W = ⟨s_i⟩`, and the real roots are `Δ_re = W·{e_1,…,e_n}`. Each real root is positive
    or negative, and `s_β(x) = x − ⟨x,β⟩β` for `β ∈ Δ_re`.
* **The functional.** `φ : ℤⁿ → ℝ` is linear with two properties:
  * **generic**: `φ(β) ≠ 0` for every `β ∈ Δ_re`;
  * **finite inversion set**: `{β ∈ Δ_re^+ : φ(β) < 0}` is finite.

  The height is `h = φ`, and `P = {β ∈ Δ_re : φ(β) > 0}`.
* **[proved] Tits cone.**
  * There is `w ∈ W` with `P = wΔ_re^+`, and `Π_φ = {we_1,…,we_n}` is the simple system.
  * Every element of `P` is a nonnegative integer combination of `Π_φ`.
  * For each `C`, only finitely many elements of `P` have height `≤ C`.
  * Consequently every root of `P` has height `≥ h_min = min_{π∈Π_φ} φ(π) > 0`.
* **[proved] Positive pairs.** If `x, y ∈ P` with `⟨x,y⟩ > 0`, then `h(x) ≠ h(y)`.

## 2. States and moves

* **States.** A state is a basis `(γ₁,…,γₙ)` of `ℤⁿ` of roots in `P`, obtained from the start
  `γ_i = ±e_i` (the sign makes it lie in `P`) by moves.
* **Moves.** A move picks `i ≠ j` with `α = ⟨γ_i,γ_j⟩ > 0` and replaces `γ_i` by `ε(γ_i − αγ_j) ∈ P`, with
  the sign `ε = ±1` chosen so the result is in `P`. It is admissible iff the height of position `i` strictly
  decreases.
* **[proved] States stay states.** Moves keep states as bases of roots in `P`.
* **[proved] Obtuse states.** A state reached by moves in which all pairings `⟨γ_i,γ_j⟩`, `i ≠ j`, are `≤ 0` is
  `Π_φ` up to order.
* **[proved] Depth.** Let `ℓ_Π` be the length function of `W` with respect to the reflections
  `{s_π : π ∈ Π_φ}` in the **target** simple roots, not the standard generators `s_i`. `(W, {s_π})` is a Coxeter
  system, since `P = wΔ_re^+` and `s_π = w s_i w⁻¹`. For `β ∈ P` put `dp(β) = min{ℓ_Π(w) : w(β) ∉ P}`. So
  `dp(π) = 1` for `π ∈ Π_φ`, and `dp(β) ≤ ht_Π(β)`, the coefficient sum of `β` in `Π_φ`.
  * The run that always makes the admissible move of largest decrease terminates: the total depth
    `Σ_i dp(γ_i)` drops by at least one at each of its moves.
  * With this definition the starting total is not `n` in general. For example, in type `A₂` with
    `φ(e₁) = −1`, `φ(e₂) = 2`, we have `Π_φ = {−e₁, e₁+e₂}`, and the starting vector `e₂` has depth 2.
  But plain runs can take about `2^X` moves, e.g. on a pair with `⟨x,y⟩ = −2` (an affine `Ã₁` piece).

## 3. Macro-steps (the four allowed types)

Let `x, y` be state vectors with `α = ⟨x,y⟩ > 0` and `h(x) < h(y)`.

1. **Move.** A single admissible move.
2. **Euclidean macro-move** on the pair.
   * If `α = 2` and `h(y) < 2h(x)`, replace `(x,y)` by the canonical roots of the infinite dihedral group
     `⟨s_x, s_y⟩`, in closed form.
   * Otherwise, replace `y` by `±(y − αx)`.
   * It is **thick** if it at least halves the product of the two moved heights.
   * **[proved] (F2)** If `h(y) − αh(x) < 0`, it is thick.
   * **[proved] (F3)** If it is not thick, then `αh(x) < h(y)/2`.

Now let `S` be a set of state vectors with pairwise pairings `≤ 0`, and `y` a further state vector. Put
`p_σ = ⟨y,σ⟩` for `σ ∈ S`.

3. **Firing** at `σ ∈ S`: `y ↦ s_σ(y) = y − p_σσ`. It is allowed iff `p_σ > 0` and `h(y) − p_σh(σ) > 0`.
   * Allowed firings are moves.
   * In coordinates: `p_σ ↦ −p_σ`, `p_τ ↦ p_τ − ⟨σ,τ⟩p_σ` for `τ ≠ σ`, and `h(y) ↦ h(y) − p_σh(σ)`.
   * This is the height-bounded numbers game on the Gram matrix of `S`.
4. **Affine macro-firing.** For `J ⊆ S` whose Gram matrix is connected, positive semidefinite and of corank
   one (affine), replace `y` in one step by the endpoint of a maximal allowed play that fires only nodes of
   `J`. It is computable in closed form: reduce modulo the null root, then fold into the alcove.

**Reductions.**
* A position is a **T-position** if either:
  * `p_σ ≤ 0` for all `σ ∈ S`, or
  * some `σ` has `p_σ > 0` and `p_σh(σ) ≥ h(y)`.
* A **reduction of `y` modulo `S`** is a sequence of firings and affine macro-firings ending at a T-position.

## 4. The known strategy and its proved counts

**ACCEL-R(I)**, for a set `I` of indices, repeats the following:
* If `I` has no positive pair, return.
* Else, if some positive pair in `I` has a thick Euclidean macro-move, perform one: a **thick step**.
* Else, take `y ∈ I` of maximal height, call ACCEL-R(`I ∖ {y}`), then reduce `y` modulo `S = I ∖ {y}`: an
  **episode**.

**[proved] Potential.** Put `Ψ = Σ_i log₂(h(γ_i)/h_min) ≥ 0`. Initially `Ψ ≤ nX`. A thick step lowers `Ψ` by
`≥ 1`.

**[proved] Consecutive episodes.** Suppose an episode of a call ACCEL-R(`I`) has top vector `y_s` at its
start, `y_e` at the end of its reduction, and the call's next step is again an episode. Then some `σ ∈ S` has
`p = ⟨y_e,σ⟩ > 0` and `2p·h(y_e) < h(σ) ≤ h(y_s)`. In particular `h(y_e) < h(y_s)/2`.

**[proved] Accelerated descent count.** Assume reductions modulo `r` vectors use at most `U_r(X)`
macro-firings. Then ACCEL-R(`{1,…,n}`) ends at `Π_φ` after at most
$$nX+(nX+1)\sum_{r=1}^{n-1}U_r(X)$$
macro-steps, with `U₁ = 1` and `U₂(X) = 2X + 3`.
* The thick steps `T` and the reductions directly followed by another episode `D` satisfy `T + D ≤ nX`, by
  the potential.
* At each recursion level, the calls of that level make at most `1 + T + D ≤ 1 + nX` episodes in total.
* An episode at recursion level `ℓ` reduces modulo `n − 1 − ℓ` vectors.

**[proved] Reductions in general rank (uniform growth).** There is a polynomial-time reduction strategy with
`U_r(X) ≤ 2(r + (r+1)^{11}(2m(X) + 2))`, where `m(X)` is the least `m` with `231^{m+1}·2^X < 232^m`, so
`m(X) ≈ 161X`. Ingredients:
* **Pattern lemma.** Every principal subset `P` of `S` whose Gram matrix is not positive semidefinite contains
  a set `K` with `|K| ≤ 10` and integer weights `1 ≤ v_i ≤ 231` such that `Σ_{i∈K} v_i⟨σ_i,σ_j⟩ ≤ −1` for
  `j ∈ K` (a witness).
* **Charging.** The play is cut into phases.
  * In every phase but the last, all nodes of some witness fire.
  * Across such a phase the scalar `Σ_{i∈K} v_i·(fired value at i)` grows by a factor `≥ 232/231`, and it is
    bounded by `2^X`.
  * So each of the at most `(r+1)^{10}` witnesses is charged `O(m(X))` times.
* **Phases.** Inside a phase the support is positive semidefinite: positive definite parts have at most
  `(|C|+1)³` firings, and affine parts are one affine macro-firing each.

Together these give about `n¹³X²` macro-steps for ACCEL-R. This is the bound to beat.

**[proved] Per-reduction charging is impossible.** Take
`A = [[2,−3,−1],[−3,2,−1],[−1,−1,2]]`, an alternating word `w⁻¹` of length `L` in `s₁, s₂`, the covector
`λ = (1, 1, 16^L)` on the simple roots, and `φ = λ∘w⁻¹`.
* Normalizing the first two positions by the rank-2 descent gives `S = {we₁, we₂}`. This can happen inside
  ACCEL-R's own thick steps. Then `y = e₃` is the top vector.
* **The forced reduction.** Work in `w⁻¹`-coordinates, so `S` becomes `{e₁, e₂}`. Let `i₁, i₂, …` be the
  alternating letters, put `v₀ = e₃` and `v_k = s_{i_k}v_{k−1}`. Then `y` sits at `v_L`.
  * **Pairings.** `v_k` pairs to `a_k > 0` with `e_{i_k}` and to `−a_{k+1} < 0` with the other node, where
    `a₁ = 1`, `a₂ = 4` and `a_{k+1} = 3a_k − a_{k−1}`. For example `v₁ = e₃ + e_{i₁}` has pairings `1` and
    `−4`.
  * **Each step.** At `v_k` the only positive pairing is `a_k`, and firing it gives `v_{k−1}`. The firing is
    allowed, since `h(v_{k−1}) ≥ 16^L`. The position is not a T-position, since `a_k·h(e_{i_k}) = a_k < 4^L`.
  * **No jump.** No affine macro-firing exists: the two-node Gram determinant is `4 − 9 = −5`.
  * So the reduction is exactly `L` firings, ending at `v₀` with both pairings `−1`.
* **Bookkeeping.**
  * `h(v_L) = 16^L + Σ_{k≤L} a_k`, with `Σ a_k < 4^L`.
  * The two other starting heights are `< 4^L`, and `h_min = 1`. So `4L ≤ X < 4L + 1`.
  * The reduction lowers `Ψ` by `log₂(1 + Σ a_k/16^L) < 4^{−L}/ln 2`.
* **Inside ACCEL-R.** For `16^L` large, the pair at positions 1, 2 has thick Euclidean macro-moves until it
  reaches `S`, and every pair involving `e₃` stays thin. So this forced reduction is the first episode of
  ACCEL-R.

So no bound of the form "each reduction costs `O(1 + its own drop in Ψ)`" holds. A linear bound must use credit
from earlier steps: here the earlier rank-2 thick steps did the dihedral word that the reduction undoes on `y`.

**[proved] A weighted potential bounds most firings globally.**
* **Definition.** Attach weights `b_i ∈ ℤ_{≥1}` to the positions (initially `1`). Put `F = Σ_i b_i h(γ_i)` and
  $$\mathcal L=n\log_2\frac{F}{n\,h_{\min}}+n\Psi-\sum_i\log_2 b_i .$$
  Then `𝓛 ≥ (n+1)Ψ ≥ 0` by AM–GM, and initially `𝓛 ≤ n(n+1)X`.
* **Firing** of position `i` at position `j`, with pairing `p`: update `b_j ← b_j + p·b_i`. This leaves `F`
  unchanged and lowers `𝓛` by `n·log₂(h_i/(h_i − p·h_j)) + log₂(1 + p·b_i/b_j)`.
* **The other macro-steps never raise `𝓛`.**
  * **Euclidean step without sign flip** (`γ_i ↦ γ_i − αγ_j` with `h_i − αh_j > 0`): use the firing update
    `b_j ← b_j + α·b_i`. Then `F` is unchanged.
  * **Euclidean step with sign flip** (`γ_i ↦ αγ_j − γ_i`, new height `h_i′ = αh_j − h_i > 0`): use the same
    update. Then `F′ = F + 2b_i h_i′`, and with `t = h_i′/h_i ≤ 1/2` (by (F2)) we get
    `F′/F ≤ 1 + 2t ≤ 1/t`.
    * So `n·log₂F` rises by at most `n·log₂(1/t)`, which is exactly the drop of `nΨ`.
    * `−Σ log₂ b_i` does not rise.
  * **Affine macro-firing** of `y = γ_i` over `J`: for each `j ∈ J`, add `b_i·c_j` to `b_j`, where `c_j` is the
    coefficient of `γ_j` in `γ_i − γ_i′` (the total value fired at `j`). Then `F` is unchanged.
  * **Dihedral compression:** weights unchanged. Both new heights are below both old heights, so neither `F`
    nor `Ψ` rises.
* **Consequence.** Over the whole descent, at most `n²(n+1)X` firings satisfy `p·b_i/b_j ≥ 1/n` or
  `p·h_j/h_i ≥ 1/n²`.

**[proved] Coordinate potential.** Let `c_ik` be the coefficient of `π_k ∈ Π_φ` in the state vector `γ_i`, and
put `Q = Σ_{i,k} log₂(1 + c_ik)`. Initially `Q ≤ n²(X+1)`, since `c_ik·h_min ≤ h(γ_i)`.
* **No macro-step of §3 increases any `c_ik`.** The two outputs of a dihedral compression may be matched to the
  two inputs in either order.
  * Let `𝓒` be the open cone of functionals positive on `Π_φ`. Every `λ ∈ 𝓒` has the same positive roots as
    `φ`.
  * The ordering inside a positive pair is constant on `𝓒`, by connectedness and the positive-pairs lemma. So
    is the branch of each macro-step, because `y − αx` is a real root.
  * Firings, plain Euclidean steps and affine macro-firings subtract nonnegative vectors.
  * A sign-flipped step has `λ(αx − y) ≤ λ(y)/2` for all `λ ∈ 𝓒`, by (F2).
  * A compression has outputs independent of `λ`, each of height `≤` both inputs for all `λ ∈ 𝓒`.
  * Letting `λ` tend to the coordinate functional of `π_k` gives each inequality coordinatewise.
* **Count.** Over the whole run, at most `2ln2·n³(X+1)` macro-steps take some coordinate from `c ≥ 1` to at
  most `(1 − 1/n)c`. Each lowers `Q` by `≥ 1/(2n·ln 2)`, and `Q` never rises.
* In particular a firing of `i` at `j` with value `p` is paid for whenever `p·c_jk ≥ c_ik/n` for some `k` with
  `c_ik > 0`. This covers every firing of the forced reduction above.

**[proved] Repair after a blocked reduction (any rank).** Suppose a reduction of the vector at position `i`
ends at a T-position blocked by position `j` (`p = ⟨y,σ_j⟩ > 0` and `p·h_j ≥ h_i`). Let `a_j` be the total
value fired at `j` in that reduction.
* **Weights.** With the weight update of `𝓛` for each firing, the reduction leaves `b_j = b_j^0 + a_j b_i^0`
  and `b_i = b_i^0`.
* **The repair.** At most two Euclidean macro-moves on the pair `(i, j)`, with the update "add `b_j` to `b_i`",
  lower `𝓛` by at least `log₂(1 + b_j/b_i) ≥ log₂(1 + a_j)`. The bound does not depend on the inherited ratio
  `b_j^0/b_i^0`.
  * If `j` is the taller vector, take the Euclidean step on `j`.
  * Otherwise the blocking inequality forces a sign flip or a compression. A flip with `p ≥ 3` leaves the new
    `h_i′ < h_j`; then take the step on `j`.
  * For a compression, add `b_j` to `b_i` in the bookkeeping: `F′ ≤ 2F`, and by (F2) the compression pays for
    it.
* **Rank 2.** In a reduction modulo two vectors with pairing `−k`, `k ≥ 3`, an alternating play of length `L`
  satisfies `L ≤ 8 + 2log₂(1 + a_j)` for **either** node `j`. So a blocked rank-2 reduction is paid for by its
  repair.
* **The obstacle in rank `≥ 4`.** A long subplay of a reduction modulo `≥ 3` vectors can avoid the node that
  eventually blocks, so its `a_j` is not controlled by the length of the play.

**[proved] Finite-component lemma (any ambient form).** Let `C` be a connected positive definite component, of
rank `d`, of an obtuse set `S` of state vectors. Let `u_C` be the `⟨,⟩`-orthogonal projection of `y` onto
`span C`. Then any reduction of `y` modulo `S` makes at most `4d·⟨u_C,u_C⟩` firings at nodes of `C`.
* Firing at `σ ∈ C` lowers `#{β ∈ R_C^+ : ⟨y,β⟩ > 0}` by exactly one.
* Initially this count is `≤ Σ_{β∈R_C^+}⟨u_C,β⟩² = (2|R_C^+|/d)⟨u_C,u_C⟩`, since `Σ ββᵀ` is scalar on
  `span C`.
* When the ambient form is positive semidefinite, `Σ_C⟨u_C,u_C⟩ ≤ ⟨y,y⟩ = 2`. That gives `U_r ≤ 9r` and
  `≤ 6n³(X+1)`.
* In wild type the remainder `y − Σ_C u_C` can have negative square, so there is no such budget, and
  indefinite components of `S` admit neither count.

**[proved] Block bound (any `A`).** Write a root `β ∈ P` in coordinates `c` with respect to `Π_φ`. Consider an
auxiliary descent: repeatedly reflect `β` in some `π_i ∈ Π_φ` with `⟨β, π_i⟩ > 0`, until `β` is simple. (Such
an `i` exists because `2 = Σ_i c_i⟨β, π_i⟩`.)
* **Bins.** Put `q = 513/512`, and put coordinate `c_i > 0` in bin `⌊log_q c_i⌋` (zero has its own bin).
  Coordinates never increase, so at most `B = n(1 + ⌊X/log₂q⌋)` steps change a bin.
* **Stretches.** Every stretch of steps without a bin change fires a positive semidefinite set `D` of nodes.
  * Let `u_i` be the lower end of node `i`'s bin. At a firing of `i`, `c_i + c_i′ = Σ_{j≠i}(−a_ij)c_j` with
    both `c_i, c_i′ < q·u_i`. So `(A_D u)_i > −2(q−1)u_i` for all `i ∈ D`.
  * If `D` were not PSD, a witness `K ⊆ D` with weights `1 ≤ v ≤ 231` (pattern lemma) gives
    `−Σ_K u_i ≥ vᵀA_K u_K > −2(q−1)·231·Σ_K u_i = −(462/512)Σ_K u_i`, a contradiction.
* So the auxiliary descent has at most `B` bin changes and `B + 1` PSD stretches. Unlike the uniform-growth
  count, there is no factor for the number of witnesses.

**[proved] Multiplicities in `{0} ∪ ℤ_{≥3}`: the largest-decrease descent takes at most `n²(X+1)` moves.**
* **Depth certificate (only when every nonzero `|a_ij| ≥ 3`).** Under that hypothesis, for `β ∈ P` with
  coordinates `c` in `Π_φ` (and `dp` defined with `Π_φ`-length as in §2),
  `dp(β) ≤ Σ_{c_i>0}(1 + log₂c_i) ≤ n(1 + log₂(h(β)/h_min))`. **It is false in general:** for the affine matrix
  `[[2,−2],[−2,2]]`, `φ(e₁) = φ(e₂) = 1`, `δ = e₁ + e₂`, the root `e₁ + mδ` has depth exactly `m + 1`. So depth
  can be exponential in `X` once multiplicity-2 (affine) pieces occur. That is why macro-steps must jump affine
  plays.
  * Build `β` from a simple root by the reversed auxiliary descent.
  * Along it, every index that can increase has a neighbour with coordinate at least as large.
  * With all nonzero `|a_ij| ≥ 3`, an increase at `i` gives `c_i′ ≥ 3M − c_i ≥ 2M ≥ 2c_i`, where `M` is the
    largest neighbour coordinate, and the invariant persists.
  * So each step creates a coordinate or at least doubles one.
* **Count.** Each move of the largest-decrease rule lowers total depth by at least one.

**[proved] No affine principal submatrix: the first-positive-pair descent takes at most
`n(B + 2n²(B+1) + 1)` single moves** (`≈ 355 n⁴X`). The strategy: take the lexicographically first positive
pair and reflect its taller vector in its shorter one, keeping the result in `P`.
* **Short stretches.** Without affine principal submatrices, every PSD stretch of the block bound is positive
  definite. It has at most `(|D|+1)³ ≤ (n+1)³` firings (or `2n²`, using finite positive-root counts).
* **Gallery distance.** Let `d(z)` be the least length of a gallery from the chamber of `Π_φ` to a chamber
  where `z` is negative; this is `dp(z)` of §2. **Only without affine principal submatrices** does the auxiliary
  descent give `d(z) ≤ B + 2n²(B+1) + 1`. With affine pieces `d` can be exponential in `X` (see the depth
  certificate's counterexample).
* **Each move of this strategy lowers `Σ_i d(γ_i)`, for any `A`.**
  * Without a sign flip, a shortest gallery inverting `y` crosses the wall of `x` or inverts `z` earlier.
    Reflecting its suffix gives `d(z) < d(y)`.
  * With a sign flip (`p ≥ 2`), the positive dihedral roots `t_{k+1}y − t_kz` force the wall of `z` to be
    crossed before that of `y`.

## 4b. Macro-depth: a potential that discounts affine stretches (all proved, any `A`)

* **Definitions.** Use `(W, S_Π)` with `S_Π = {s_π : π ∈ Π_φ}`.
  * An **affine parabolic** is a set `J ⊆ Π_φ` whose Gram matrix is connected, PSD and of corank 1.
  * A **macro-word** is a product `g_1⋯g_m`, each **letter** either some `s_π` (`π ∈ Π_φ`) or an arbitrary
    element of some `W_J` with `J` an affine parabolic. `mℓ(w)` is the least number of letters of a macro-word
    equal to `w`.
  * For `β ∈ P`, `md(β) = min{mℓ(w) : w(β) ∉ P}`. Always `md ≤ dp`.
* **[proved] (M1) Polynomial bound.** `md(β) ≤ B_β + (B_β+1)(n + C(n+3,3)) + 1`, with
  `B_β = n(1 + ⌊log₂(h(β)/h_min)/log₂(513/512)⌋)`. So initially `Σ_i md(γ_i) = O(n⁵(X+1))`.
  * Take the auxiliary descent of `β` (§4, block bound). Its product `w_aux` has `w_aux(β) ∉ P`.
  * Between bin changes the fired set `D` is PSD. Its product lies in `W_D = Π_c W_{D_c}` (commuting connected
    components).
  * Each affine component is one letter. The firings of a finite component within a stretch form a legal
    numbers-game play on that positive definite component, so there are at most `C(|D_c|+3,3)` of them
    (classification-free play bound).
* **[proved] (M2) Firings do not increase `md`.** If `y, σ ∈ P`, `p = ⟨y,σ⟩ > 0` and `y′ = y − pσ ∈ P`, then
  `md(y′) ≤ md(y)`.
  * Take an optimal macro-word `w`, expanded into simple letters `s_{π_1}⋯s_{π_N}`.
  * Either `w(y′) ∉ P`, or `w(σ) ∉ P`. In the second case, let `t` be maximal with `s_{π_t}⋯s_{π_N}(σ) ∉ P` and
    put `v = s_{π_{t+1}}⋯s_{π_N}`. Then `v(σ) = π_t`, and `w s_σ` is `w` with the letter `s_{π_t}` deleted.
  * Deleting a simple letter inside an affine letter keeps it an element of the same `W_J`, so `mℓ(w s_σ) ≤ m`.
    And `(w s_σ)(y′) = w(y) ∉ P`.
  * **Strict decrease** happens when the deleted simple letter is a single-letter `g_i = s_π`.
* **[proved] (M3) The other macro-steps do not increase `Σ_i md(γ_i)`.**
  * **Ray fact.** In an infinite dihedral reflection subgroup, with positive roots on two rays along which `φ`
    increases, every `w ∈ W` sends an initial segment of each ray out of `P`. So `md` is nondecreasing along
    each ray.
  * **Sign-flipped Euclidean step** `y ↦ αx − y`: it moves `y` to an earlier root of its ray.
  * **Dihedral compression** (`α = 2`, `x = β₁ + kδ`, `y = x + δ`, outputs `β₁, β₂`): `md(β₁) ≤ md(x)` by the ray
    fact. And `md(β₂) ≤ md(β₁ + δ) ≤ md(y)`, since `β₂` is a firing of `β₁ + δ` (pairing 2), using (M2) and the
    ray fact.
  * **Affine macro-firings** are compositions of firings.
* **[proved] (M4) Runs inside one affine letter come from a PSD set of state vectors.**
  * Track a macro-word for `y`, updated by deletion at each firing. Suppose consecutive firings at
    `σ₁, σ₂, …` all delete inside the same affine letter `g_i ∈ W_J`. The macro-suffix `u = g_{i+1}⋯g_m` stays
    fixed during the run.
  * Each `u(σ_k)` lies in the root system `Φ_J ⊂ span J`, where the form is PSD. **So the Gram matrix of the
    fired vectors is PSD.**
  * **Transported form.** The letter evolves as `g_i ↦ g_i s_{u(σ)}`, with `ℓ_J` decreasing.
* **Consequence.** `Σ_i md(γ_i)` is a nonincreasing potential with initial value `O(n⁵(X+1))`. **A linear
  bound follows from one statement:** for some strategy, the number of macro-steps between consecutive strict
  decreases of `Σ_i md` is bounded by a polynomial in `n`.

## 4c. Chamber-level, sweep and transfer tools (all proved)

Notation for this section:
* For `I ⊆ {1,…,n}`, `W_I = ⟨s_i : i ∈ I⟩` is a standard parabolic subgroup and `A_I` the principal submatrix.
* `ℓ` is the length in the standard generators `s_i`. `w` is the element with `P = wΔ_re^+` (§1). A
  factorization `w = g_1⋯g_t` is **reduced** if `ℓ(w) = Σ_a ℓ(g_a)`.
* For an obtuse set `S` of state vectors, `W_S = ⟨s_σ : σ ∈ S⟩`. It is a Coxeter system with simple system `S`,
  since `S` is linearly independent with pairwise pairings `≤ 0`. A vector `z` is **antidominant on `S`** if
  `⟨z,σ⟩ ≤ 0` for all `σ ∈ S`.

* **[proved] (C1) Antidominant vector.**
  * **Hypotheses:** `A` is connected and not positive semidefinite. `K ⊆ {1,…,n}` and weights `1 ≤ v_i ≤ 231`
    satisfy `Σ_{i∈K} a_{ji}v_i ≤ −1` for `j ∈ K` (such `K` exist by the pattern lemma).
  * **Construction:** put `b_j = 3ⁿv_j` for `j ∈ K`, and `b_j = 3^{n−d(j,K)}` otherwise, where `d` is graph
    distance in the graph of nonzero off-diagonal entries.
  * **Conclusion:** `⟨b,e_j⟩ < 0` for every `j`. Hence `⟨b,β⟩ < 0` for every positive real root `β`, and
    `⟨gb,e_i⟩ > 0 ⟺ ℓ(s_ig) < ℓ(g)` for every `g ∈ W`.
  * **Proof:** on `K` the extra terms are `≤ 0`. Off `K`, a neighbour one step nearer `K` has coefficient
    `≥ 3b_j`.
* **[proved] (C2) Common gallery.**
  * **Hypotheses:** `A` is connected and not positive semidefinite, `P = wΔ_re^+`, and `X` is as in §0.
  * **Conclusion:** every reduced expression of `w` can be cut into at most
    $$t\le 2n\Bigl(1+\frac{(n-1)X+\log_2(231\,n\,3^n(n-1)!)}{\log_2(513/512)}\Bigr)+1$$
    consecutive blocks, each block using only letters from a set `I_a` with `A_{I_a}` positive semidefinite.
    So `w = g_1⋯g_t` reduced, with `g_a ∈ W_{I_a}`.
  * **Proof:**
    * Walk from `wb` to `b` along the reduced expression. By (C1) each step fires a positive pairing, so
      exactly one standard coordinate strictly decreases. All coordinates stay `≥ b_j ≥ 1`.
    * The columns of `w⁻¹` are target coordinates of `±e_j`, so they are bounded by `2^X`. Cofactors bound the
      entries of `w` by `(n−1)!·2^{(n−1)X}`, so the coordinates on the path are `≤ 231n3ⁿ(n−1)!2^{(n−1)X}`.
    * Bin the coordinates by `⌊log_{513/512}⌋`. A bin-stable stretch fires a positive semidefinite set, by the
      pattern-lemma argument of the block bound (§4).
  * The blocks hold simultaneously for all positions. They are chamber-level: consecutive block endpoints need
    not be reachable by admissible moves (see the transfer barrier, §6).
* **[proved] (C3) Word transfer.**
  * **Hypotheses:** `S` is an obtuse set of state vectors, and `y ∈ P` is a further state vector with `y = vz`.
    Here `z` is antidominant on `S`, and `v = u_1⋯u_m` with `u_k ∈ W_{J_k}`, `J_k ⊆ S`, and each Gram matrix of
    `J_k` positive semidefinite. The factorization need not be reduced.
  * **Conclusion:** fold `y` on `J_1`, then on `J_2`, and so on. Fold each finite component by ordinary
    firings (at most `C(d+3,3)` for rank `d`) and each affine component by one affine macro-firing. This
    reaches a T-position in at most `m(|S|+1)³` macro-steps. If no firing is ever blocked, the endpoint is
    `z`.
  * **Proof:** folding `vz` on `J = J_1` gives `v_*z`, with `v_*` the minimal representative of
    `W_Jv = W_J(u_2⋯u_m)`. This is because `v_*z` is antidominant on `J` and the antidominant point of a
    `W_J`-orbit is unique. By the deletion and exchange conditions, `v_*` is a subword of the concatenated words
    of `u_2,…,u_m`, so it still factors over `J_2,…,J_m`. Overshoot past `u_1` is therefore harmless.
* **[proved] (C4) Certificates from a play.**
  * **Hypotheses:** `S` is obtuse with Gram matrix `G`. An ordinary firing play from `y` ends at `z` antidominant
    on `S`. `a_i` is the total value fired at node `i`.
  * **Conclusion:** the firing word, read so that `y = vz`, has a positive semidefinite block decomposition
    with at most `1 + 2Σ_{a_i>0}(1 + ⌊log_{513/512} a_i⌋)` blocks.
  * **Proof:** let `c_i` be the value still to be fired at `i`. Then `c_i + c_i′ ≥ Σ_{j≠i}(−G_ij)c_j`, by
    antidominance of `z`. Then bin as in (C2).
* **[proved] (C5) Parabolic lifting.**
  * **Hypotheses:** `I ⊊ {1,…,n}` is nonempty with `|I| = r`, and `Π_φ = w{e_i}` with `w ∈ W_I`. Positions in
    `I` are normalized in `M` macro-steps.
  * **Conclusion:** the full descent takes at most `M + (n−r)U_r(X)` macro-steps. Each outside position starts
    at `+e_j`, and its one reduction modulo `S = {we_i : i ∈ I}` is never blocked and ends exactly at `we_j`.
  * **Proof:** in target coordinates the `j`-coordinate stays 1. A norm identity (`⟨z,d⟩ + ⟨e_j,d⟩ = 0`, with
    both terms `≤ 0`) and connected support of real roots force the endpoint.
* **[proved] (C6) Additive parabolic lifting.**
  * **Hypotheses:** `I` and `r` are as in (C5), with no condition on `w`. `u ∈ W_I` is the element with
    restricted target system `S = {ue_i : i ∈ I}`, and `d = ℓ(u⁻¹w)`.
  * **Conclusion:** the following strategy takes at most `M + (n−r)U_r(X) + 2nd` macro-steps:
    1. normalize `I`;
    2. reduce each outside `+e_j` once modulo `S`, leaving each `−e_j` untouched;
    3. take largest-decrease single moves.

    If `A_I` is positive semidefinite, the count is `≤ 6r³(X+1) + 2r²(n−r) + 2nd`.
  * **Proof:** a blocked endpoint `y` has `dp(y) ≤ ℓ_Π(s_σ) ≤ 2d+1`, where `σ = ue_i`. An unblocked endpoint is
    `ue_j`, as in (C5).
* **[proved] (C8) Two-sided sweep lemma.**
  * **Hypotheses:**
    * `I, J` are disjoint sets of positions, with fixed integer weights `1 ≤ u_i, v_j ≤ V`, and
      `G = ⟨Σ_{i∈I}u_iγ_i, Σ_{j∈J}v_jγ_j⟩`.
    * A stretch consists only of allowed firings across the cut: `γ_i` fired at `γ_j` (written `i←j`), or
      `j←i`.
    * Throughout the stretch, `{γ_i : i ∈ I}` and `{γ_j : j ∈ J}` are each obtuse.
    * At each firing `i←j`, `⟨γ_j, Σ_{ℓ∈J}v_ℓγ_ℓ⟩ ≤ −1`. At each firing `j←i`, `⟨γ_i, Σ_{k∈I}u_kγ_k⟩ ≤ −1`.
    * A **sweep** is a subinterval in which every cross pair `{i,j}` whose pairing is `> 0` at the sweep's
      start or `< 0` at its end fires at least once, in either direction.
  * **Conclusion:** `G` is nondecreasing on the stretch, and the stretch contains at most
    `2log₂(1 + 2V²n2^X)/log₂(1 + 1/(V+1))` disjoint sweeps. There is no factor for changes of direction.
  * **Proof:**
    * A firing `i←j` of value `p` raises `G` by `≥ u_ip`.
    * Firing the pair `{i,j}` (either direction) negates `p_ij = ⟨γ_i,γ_j⟩`. Every other firing leaves it
      unchanged or raises it, by obtuseness of the sides. So over a sweep with endpoint values `G_0, G_1` and
      edge totals `a_ij`: `G_0 ≤ A_*` and `−G_1 ≤ A_*`, where `A_* = Σu_iv_ja_ij`.
    * `A_* ≤ V(G_1 − G_0)`, and `A_* ≤ H = V²n2^X` since heights only decrease.
    * Then `L(G) = sgn(G)log₂(1 + min(|G|, 2H))` gains `≥ log₂(1 + 1/(V+1))` per sweep.
  * **Limitation:** the case `I = {i}` (one moving root, no reverse firings) needs no hypothesis on `I`. A
    general repair, such as a reverse firing from an isolated top position, need not satisfy the witness
    hypotheses.
* **[proved] (C9) Disjoint-factor transfer.**
  * **Hypotheses:**
    * `w = uv` with `u ∈ W_I`, `v ∈ W_J`, `I ∩ J = ∅` (edges between `I` and `J` allowed), `r = |I|`, `s = |J|`.
    * The restricted problems on `I` (functional `φ`) and on `J` (functional `φ∘u`) are normalized in `M_I` and
      `M_J` macro-steps.
    * The strategy is given `I` and `J`, but no words for `u, v`.
  * **Conclusion:** cost `≤ M_I + M_J + (n−r)U_r(X) + (n−s)U_s(X) + n((n+1)³ + 2)`. If `A_I` and `A_J` are
    positive semidefinite, the cost is `≤ 40n⁴(X+1)`.
  * **Proof:**
    * In `u`-coordinates, a target-negative root of `W_Ie_j` is exactly `e_j`. So after normalizing `I` and
      reducing each outside position once, every blocked position is `s_ie_j` and every negative one is `−e_j`.
    * The set `N` of these `j` gives a finite `W_N`, since `Δ_N^+` lies in the inversion set.
    * On `K = J^c ∪ N`, the target signs are those of the longest element `t` of `W_N`. Largest-decrease single
      moves on `K` reach `t{e_k}` in `≤ |K|(ℓ(t)+2)` moves.
    * The state on `J` is then the signed simple start of the `J`-problem. Normalize it, then reduce each `te_i`
      (`i ∉ J`) once, unblocked.
* **[proved] (C10) Trimming lemma and localized count.**
  * **Hypotheses:** `S` is a connected obtuse set of state vectors, `|S| = r ≥ 2`. `w` is any legal word of
    ordinary firings on `S`, `j ∈ S`, and `a_j` is the total value fired at `j`.
  * **Conclusion:** `w` splits into at most `2r` intervals each omitting some node of `S`, at most `2r` single
    firings, and one central interval in which the total value fired at all nodes is `≤ r2^{r−1}a_j`.
  * **Proof:** between consecutive firings of `k` with values `u, v`, the identity
    `Σ_{ℓ≠k}(−⟨σ_k,σ_ℓ⟩)·(value fired at ℓ in between) = u + v` holds exactly. Trim along a spanning tree rooted
    at `j`.
  * **Localized count:** consider the phase strategy (grow a PSD support `D`, exhaust it with firings and affine
    macro-firings, and close the phase at the first firing that breaks PSD). In any interval with total traffic
    `M`, each witness is charged at most `1 + 2log_{232/231}(1 + 231M)` times, and a phase costs `≤ 2(r+1)⁴`
    macro-steps. So the macro-steps inside the central interval number
    `O((r+1)^{14}·log(1 + r2^{r−1}a_j))`, with no `X`.
  * **Limitation:** the omitted-node intervals are not paid by this.
* **[proved] (C11) Spherical descent sets and longest-element advances.**
  * **Hypotheses:** `g ∈ W`, and `D(g) = {i : φ(ge_i) < 0}`.
  * **Conclusion:** `W_{D(g)}` is finite. Let `w_D` be its longest element.
    * The new walls `gw_De_i` (`i ∈ D`) are, up to sign and order, the old walls `ge_i` (`i ∈ D`).
    * For `j ∉ D`, `gw_De_j` is the antidominant point on `S = {−ge_i : i ∈ D}` of the `W_S`-orbit of `ge_j`. So
      folding `ge_j` on `S` produces `gw_De_j` unless it blocks.
    * If it blocks, then `φ(gw_De_j) < 0`. Continuing the fold virtually only lowers the height.
  * **Proof:** positive roots of `Δ_{D(g)}` map to target-negative roots, and there are only `ℓ(g⁻¹w)` of those.
* **[proved] (C12) Negative outside wall lemma.**
  * **Hypotheses:** `g ∈ W`, and a reduced gallery from `g` toward the target next takes `L` steps with indices in a
    connected affine `I` of rank `r`. `j ∉ I` is adjacent to `I`, with `φ(ge_j) < 0`.
  * **Conclusion:** `L ≤ 8(r−1)²`. More generally (bound (1)): if a standard-positive root `ξ ∉ Φ_I` with
    `φ(gξ) < 0` has in its support a node outside `I` adjacent to `I`, then `L ≤ dp(ξ) + 8(r−1)²`. Here
    `dp(ξ)` is the ordinary depth in `g`-coordinates.
  * **Proof:**
    * Two standard-positive roots that are both target-negative have pairing `≥ −1`; otherwise their dihedral
      subsystem gives infinitely many inversions.
    * So every crossed root `α` has `α′_a ≤ 1` at a node `a` (fold `ξ` on `I`).
    * Modulo `ℤδ` there are `≤ 4(r−1)²` norm-two classes, with `≤ 2` lifts each.
* **[proved] (C13) Delayed-return lemma.**
  * **Hypotheses:**
    * The weights `b` are those of the weighted potential of §4. A transfer `k → l` is an update adding `≥ b_k` to
      `b_l`; firing position `k` at position `l` is one.
    * For each selected reduction `E` of position `i`, a node `j` with `a_j(E) > 0` (the total fired at `j`) has a
      time-ordered transfer path from `j` back to `i` after `E`.
    * The intervals from the start of `E` to the end of its path overlap at most `d` times for each fixed `i`.
  * **Conclusion:** `Σ_E log₂(1 + a_j(E)) ≤ nd(log₂n + (n+1)X)`. With `j` the busiest node and the localized count
    of (C10), these reductions cost `poly(n)·d·(X+1)` macro-steps in total.
  * **Proof:** `b_i` grows by a factor `≥ 1 + a_j(E)` over the interval. `F·2^Ψ` is nonincreasing, so
    `b_i ≤ n2^{(n+1)X}`.
  * **When no return exists:** the interval splits into `≤ n−1` stretches, each with a fixed cut separating `j` from
    `i`, across which no transfer goes from `j`'s side to `i`'s side.
* **[proved] (C14) One-move installation before a long affine block.**
  * **Hypotheses:**
    * `g` is the chamber after a longest-element advance on `D`.
    * Every position except `j ∉ D` holds the target-positive representative of its wall at `g`, and `j` holds the
      root `gβ` at which its fold on `D` blocked, with blocker `ge_d`.
    * The next `L > 16n² + 2` gallery steps use a connected affine `J ∋ j`.
  * **Conclusion:** at most one admissible move yields `|J|` state vectors in `gΦ_J` whose reflections generate
    `gW_Jg⁻¹`. If `D ∩ J = ∅`, they are exactly the target-positive walls `ge_k`, `k ∈ J`.
  * **Proof:**
    * `η = s_dβ ∈ Φ_J`, by (C12)(1) with `dp(η) ≤ ℓ(w_D) + 1`.
    * If `p = ⟨β,e_d⟩ = 1`, reflect `ge_d` at `gβ`. If `p ≥ 2`, flip `gβ` at `ge_d`. This is admissible because
      `ξ = e_d + pη` is target-positive by (C12)(1), and `β + η = (p − 2/p)e_d + (2/p)ξ`.
    * Generation: `θ ∈ W_{D∩J}e_j`, since a virtual fold cannot leave `J`.
* **[proved] (C15) Affine normalization.**
  * **Hypotheses:** `J` is connected affine of rank `r` (in chamber coordinates). `r` target-positive state vectors
    form a lattice basis of `ℤ^J` and generate `W_J` by reflections.
  * **Conclusion:** using only these positions, they reach the target simple system of `Φ_J` in `≤ 10⁶(r+1)^{12}`
    macro-steps, independently of heights and translation lengths.
  * **Proof:**
    * Use the balanced height (`1/D` on the target affine simple roots; the same signs as `φ` on `Φ_J`).
    * Grade by the large finite simple roots of `h − h₀`, where `h₀(δ) = 1` and `|h₀| ≤ 1` on the start.
    * Find an affine obtuse subset: either by grade-decreasing rounds (pairing 2 gives `y − x = δ`, then compress),
      or by ACCEL-R on the zero-grade set, which has polynomial log-height.
    * Enlarge it: one affine macro-firing brings any nonorthogonal outside vector to height `≤ 2` (it must end
      blocked), then make the set obtuse in `≤ D(r+2)` moves.
* **[proved] (C16) Simultaneous transfer.**
  * **Hypotheses:**
    * Virtual chamber coordinates after normalizing `I`, with `λ(e_d) > 0` for `d ∈ I`.
    * Each outside position `l` is synchronized, or holds a positive `β_l ∈ W_Ie_l` whose fold on `I` blocked at
      `d_l ∈ I`, with `p_l = ⟨β_l,e_{d_l}⟩ > 0` and `η_l = β_l − p_le_{d_l}` target-negative. There is no bound on
      the number of such `l` or on their depths.
    * The next `L > 32n²+4` crossings use a connected affine `J` with `J ⊄ I`.
  * **Conclusion:**
    * In `≤ |J∖I|` admissible moves, the state contains a lattice basis of the `J`-subsystem generating `W_J`, with
      no position of `I ∩ J` spent.
    * For each blocked `l ∉ J`, `supp(η_l)` is disjoint from `J` and nonadjacent to it.
  * **Proof:**
    * **Small-coordinate test.** If a standard-positive, target-negative `ξ` has `ξ_b ≤ 1` at some `b ∈ J`, its
      fold on `J` fires `b` at most once, so `ℓ(v) ≤ 8n²+1`. By (C12)(1), `ξ ∈ Φ_J` or `supp ξ ⊆ J^⊥`.
    * **Generators.** `W_Ie_j ∩ Φ_J ⊆ W_{I∩J}e_j`.
    * **No collision.** Two repairs needing the same outside node `d` give the root
      `ξ = s_{η_k}s_{η_j}e_d = e_d + η_j + (1−a)η_k`, where `a = ⟨η_j,η_k⟩ ≤ 0`. Its height is `≤ 0`, but it is
      positive by (C12)(1), since `ℓ ≤ 16n²+2`.
* **[proved] (C17) Exact transport and the reblocking invariant.**
  * **Hypotheses:**
    * Virtual chamber coordinates. A positive state vector `β = η + pe_d` with `η` standard-positive real,
      `λ(η) < 0`, `⟨η,e_d⟩ = −p`, `p ≥ 1`.
    * Invariant `(*)`: `η_i ≥ 2 ⇒ λ(e_i) > 0`.
    * A reduced advance starting with `L > 16n²+1` crossings on a connected affine `J`, whose actual generators
      have been normalized to `S = u{e_i : i ∈ J}`.
  * **Conclusion:**
    * `η ∈ Φ_J`, or `supp η ⊆ J^⊥`.
    * In the second case, folding `β` on `S` is unblocked iff `pλ(ue_d) > −λ(η)`, and then it ends at `η + pe_d`
      in the new coordinates.
    * If it blocks, then `p = 1`, `d` is adjacent to `J`, and the new image `η′ = η + ve_d` (`v ∈ W_J`) satisfies
      `(*)` with `supp η′ ⊋ supp η`. So a discrepancy reblocks fewer than `n` times while its image stays outside
      the blocks.
* **[proved] (C7) Cone picture.**
  * **Hypotheses:** `Γ` is a state, `K(Γ) = ℝ_{≥0}Γ`, and `K(Γ)^* = {f : f(γ) ≥ 0 ∀γ ∈ Γ}` in the dual.
    `D_φ = {f : f(π) > 0 ∀π ∈ Π_φ}` is the dual chamber of `φ`.
  * **Conclusion:**
    * `D_φ ⊆ K(Γ)^*`, with equality of closures exactly at the end.
    * An allowed firing `y ↦ y′ = y − pσ` (`y′ ∈ P`) shrinks `K(Γ)^*`, since `y = y′ + pσ`.
    * `md(γ) = min{mℓ(u) : (φ∘u)(γ) < 0}` (§4b). This is the macro-distance from `φ` to the far side of the
      hyperplane `{f : f(γ) = 0}`, which carries a facet of `K(Γ)^*`.
  * **Reading:** the descent moves the facets of a simplicial cone inward onto the walls of `D_φ`. Gap 2 of §6
    is that a facet can move inward without crossing the boundary of a macro-letter.

## 5. Data

* **[data] Accelerated descent.** In about 33,000 exact ACCEL-R descents with `n = 4` (log-heights `X` up to
  2,567, including adversarial families), every descent took at most 654 macro-steps, at most `1.62(X+1)`.
  Every reduction modulo three vectors took at most 3 macro-steps, and at most 3 consecutive episodes
  occurred.
* **[data] Numbers game.** In 6,000 random height-bounded numbers games of ranks 2 to 7, with adversarial slow
  starts, at most `6.33(log₂max_i|p_i| + 1)` steps were needed.
* **[data] `n = 5`.** With affine macro-firings, reductions modulo four vectors took at most 4 macro-steps in
  17,650 descents. Without them, they took up to 952 steps.

* **[data] Macro-depth proxy.**
  * Setup: ACCEL-R with single firings, run on small wild matrices with affine sub-diagrams (`Ã₁` plus a vertex,
    two `Ã₁`, `Ã₂` plus a vertex, `Ã₁` in a 5-cycle). Take `φ = λ∘w⁻¹` with random words of length up to 60–90.
  * Result: the greedy upper bound for `Σ_i md(γ_i)` never went more than 6 macro-steps without a strict drop.
  * Runs of firings inside affine letters were at most 8 long, and switches between affine letters stayed short.

## 6. Barriers

1. **The `X²`.** The count multiplies the number of episodes (`≤ 1 + nX`) by the worst-case reduction length
   (`U_r(X) = Θ(X)`). Each reduction is bounded on its own, and the example above shows that no reduction can
   be paid for by its own drop in `Ψ`. A linear bound must charge reductions to credit built up earlier, such as
   the weights of `𝓛` or the coordinates of `Q`, neither of which resets between episodes.
   * **By (C13),** reductions whose busiest nodes have timely transfer paths back to the moving position are paid
     for. The unpaid case is repeated expensive traffic across a fixed one-way cut of transfers, without causal
     feedback.
   * **By (C10),** the middle of a blocked reduction costs `O(poly(r)·log(1 + a_j))` for the blocking node `j`,
     and the repair credit pays for that. What remains unpaid are the at most `2r` node-omitting intervals.
     These are plays on proper subsets of `S`, and they have no blocking node of their own.
2. **The remaining step for the macro-depth route (§4b).** The non-strict firings are those whose deletion
   falls inside an affine letter.
   * By (M4), a maximal run of them inside one letter is a play of `y` inside a PSD set of state vectors. A
     strategy that processes PSD sets with affine macro-firings pays `O(n + C(n+3,3))` macro-steps for it.
   * **The obstacle:** runs could switch between different affine letters, or return to a letter, without any
     strict decrease of `md`. Two attempted fixes fail.
     * Costing an affine letter by `1 + log₂(1 + ‖translation part‖)` makes jumps pay, but raises the initial
       bound in (M1) to order `X²`.
     * A maximal state affine play over `J′ ⊆ S` makes `u(y)` antidominant only for the reflection subgroup
       `W′ ⊆ W_J` generated by `u(J′)`. That consumes the letter when `W′` has full rank and finite index, but
       not obviously otherwise.
   * A proof must control how the deletion position moves across the macro-word (it is determined by the last
     point at which `σ` turns negative), or find a different refinement of `md`.
   * **Chamber form of the same gap.** (C2) gives `O(n²X)` positive semidefinite blocks for the whole chamber
     change, for every reduced word. Stripping left descents of any kind keeps the stripped word a subword, so
     the block count never increases, as in (C3). The gap is again a strict decrease: deletions can fall inside
     blocks without emptying one.
   * **Gallery blocks are not state blocks.** A block of (C2) supported on `I_a` after the prefix `g` involves
     the roots `{ge_j : j ∈ I_a}`. An affine macro-firing needs its firing roots to be state vectors, and the
     factorization does not provide them. Iterating (C6) handles the first block but pays ordinary gallery
     distance for the remaining suffix.
   * **Gallery-following with discrepancies (route of (C11)–(C15)).** Follow a virtual reduced gallery by
     longest-element advances on the spherical descent sets.
     * Unblocked outside positions transfer exactly.
     * Blocked ones become discrepancies. By (C12) they arise only in the last `8(r−1)²` steps of an interacting
       affine block.
     * By (C14) and (C15), a single discrepancy entering a long affine block costs polynomially many macro-steps to
       recover that block's target simple system.
     * By (C16), any number of fresh discrepancies is installed on the next long affine block, at one move per
       missing node. By (C17), inherited discrepancies whose images stay outside reblock fewer than `n` times.
     * **Still open on this route:**
       * **installation for inherited images inside the incoming affine subsystem.** Their anchor `e_d` may be
         gone, and distinct unit coordinates are not guaranteed;
       * short blocks: (C12) and (C16)–(C17) need long affine blocks (`L > 32n²+4`). Blocks below that length cost
         `poly(n)` ordinary steps each, but their effect on discrepancies is not yet bounded;
       * a strategy that does not use the virtual chamber `g`, which the algorithm does not know. In a synchronized
         state the pairing signs determine `D(g)` up to complement on each component.
   * **Literal gallery-following fails.** Following a gallery with signed simple systems needs height increases.
     If `ge_i, ge_j` are both target-negative with `a_ij < 0`, crossing the `i`-wall turns the positive
     representative `−ge_j` into `−ge_j + |a_ij|(−ge_i)`, which is taller.
3. **Affine blocks.** The block bound gives at most `B + 1` PSD stretches for any `A`. Only
   affine stretches can be long, about `2^X` firings. They are not directly compressible: their nodes are
   target simple roots, which need not be state vectors, so no affine macro-firing of the state applies to
   them. A proof needs a quantity that discounts affine stretches, as gallery length does not, and that
   provably decreases under macro-steps available in the current state.
4. **The triply small firings.** The firings paid for by neither `𝓛` nor `Q` satisfy all of `b_j > n·p·b_i`,
   `h_i > n²·p·h_j` and `c_ik > n·p·c_jk` for every `k` with `c_ik > 0`. The block bound does not apply to them
   directly: it concerns reflections in target simple roots (single-coordinate updates), whereas such a firing
   subtracts the whole row `p·γ_j`. The firings of an affine macro-firing need the same treatment.
   * Within one reduction, the weight charge at `j` telescopes to `log₂(1 + a_j·b_i/b_j^{start})`, where
     `a_j` is the total value fired at `j`.
   * When `b_j^{start}/b_i` is already large from earlier reductions, even exponential growth of `a_j`
     initially earns little.
   * A proof must show that this inherited ratio cannot be paid for repeatedly, or choose a strategy, or other
     weights, that avoids it.
5. **Low-progress firings.** A firing lowers `h(y)` by `p_σh(σ)`, which can be a tiny fraction of `h(y)`.
   `Ψ` changes by `log₂` of the ratio, so single firings need not lower `Ψ` by a constant. The uniform-growth
   argument handles this per reduction by charging phases to witnesses. Its union bound over all
   `(r+1)^{10}` witnesses, and the ratio `232/231`, produce the large factors.
6. **Affine pieces.** Inside affine parabolic subgroups, plays of length about `2^X` are unavoidable as single
   firings. They must be jumped by affine macro-firings, and a jump can stop partway (at a T-position).
7. **Reductions can follow each other.** A reduction can end with `y` below a partner `σ`. Then the call's next
   step is another episode. The consecutive-episode lemma pays for this through `h(y_e) < h(y_s)/2`, not
   through a thick step.
8. **Wild type.** `A` is typically indefinite (hyperbolic or worse). Arguments by classification of rank-`r`
   Cartan matrices are not available in general rank. The pattern lemma above is classification-free.
9. **Genericity only.** `φ` is generic with finite inversion set; nothing else is known about it. Heights are
   real numbers with ratios bounded only through `X`.
