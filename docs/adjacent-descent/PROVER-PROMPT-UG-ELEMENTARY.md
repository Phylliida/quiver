# Prover prompt: a classification-free proof of uniform growth (Conjecture UG)

> **Status (2026-11-28): solved** by round 10 (`PROVER-INSIGHTS.md`).

There is a proof (§2) that the height-bounded numbers game can be played to a stopping position in
`c(r)(X + 1)` steps with `c(r)` polynomial. It is being formalized in the Lean proof assistant with no
axioms beyond Lean's standard ones, and the counting core is already formalized. The proof also uses **two classification results**
that are long to formalize: the classification of connected positive semidefinite symmetric generalized
Cartan matrices (Dynkin and affine diagrams), and the classification of hyperbolic diagrams.

**The task.** Give a proof of the statement in §1, with `c(r)` polynomial in `r`, that **does not use the
classification of Dynkin, affine or hyperbolic diagrams** (nor any result whose proof needs them). You may
change the strategy (§2) in any way that keeps it polynomial-time and keeps the step rules of §1.
* Standard linear algebra is fine: Perron–Frobenius for nonnegative irreducible matrices, Sylvester's
  criterion, Cramer's rule, determinant bounds, LP duality / Farkas, the spectral theorem for symmetric
  matrices.
* Coxeter-group facts are fine if they have classification-free proofs (for example: in any Coxeter group
  the inversion set of `w` has `ℓ(w)` elements; a play firing positive positions is a reduced word).
* Any explicit polynomial `c(r)` is acceptable; the constant does not matter.
* If you cannot avoid a classification entirely, say exactly which minimal classification-type fact you
  use, and prove it in the most elementary way you can.

## 1. The statement

* `A = (a_ij)` is an `r × r` integer matrix with `a_ii = 2`, `a_ij = a_ji ≤ 0` for `i ≠ j`.
* The state is a position vector `p ∈ Zʳ` and a current height `h(y) > 0`. The node heights
  `h(α_1), …, h(α_r) > 0` are fixed real numbers.
* **Firing** `i` is allowed if `p_i > 0` and `h(y) − p_i h(α_i) > 0`. It maps `p_j ↦ p_j − a_ji p_i` (so
  `p_i ↦ −p_i`) and `h(y) ↦ h(y) − p_i h(α_i)`.
* **T-position:** all `p_i ≤ 0`, or some `i` has `p_i > 0` and `p_i h(α_i) ≥ h(y)`.
* `X = log₂(h(y) / min_i h(α_i))`, for the starting height `h(y)`. Each firing lowers the height by at least
  `p_i · min h`, so the sum of all fired values `p_i` over a whole play is less than `2^X`.
* **Steps** are single allowed firings, or **affine macros**: on a connected principal submatrix `A_J` that
  is positive semidefinite of corank 1, one step may replace the position by the endpoint of an allowed play
  firing only nodes of `J`, stopped when no node of `J` is positive or at the first T-position.
* **Statement:** from every start, some polynomial-time strategy reaches a T-position within
  `c(r)(1 + max(0, X))` steps.

## 2. The existing proof and where it uses classifications

**Strategy.** The play is cut into phases. A phase starts with `P = ∅` and repeats:
1. If the position is a T-position, stop the game.
2. Fire the least `i` with `p_i > 0` (allowed, since the position is not a T-position) and add `i` to `P`.
3. If `A_P` is not positive semidefinite, end the phase; the next phase starts with `P = ∅`.
4. Otherwise let `C` be the connected component of `i` in `A_P`; it is PSD and connected, hence either
   positive definite or of corank 1. Play only nodes of `C` until no node of `C` is positive (checking
   T-positions throughout): by single firings if `A_C` is positive definite, by one affine macro if not.

At every selection in step 2, every node of `P` has been fired in the current phase and has position
`≤ 0`. Firing `i` changes positions only at `i` and its neighbours, which all lie in the new component of
`i`, and step 4 makes all of that component nonpositive again. So the selected `i` is never already in `P`,
and a phase makes at most `r` selections.

**Counting** (already formalized). Call `K` a **witness** if `A_K` is not PSD but every proper principal
submatrix of `A_K` is PSD. A witness is connected.
* **Every reset phase contains a witness all of whose nodes fired in that phase.** The final `P` of the
  phase has `A_P` not PSD, so it contains a minimal non-PSD subset, and every node of `P` was fired in the
  phase.
* **Each witness carries an integral `v`** with `1 ≤ v_i ≤ M` on `K` and `Σ_{i∈K} v_i a_ij ≤ −1` for
  `j ∈ K`.
  * Existence: `N = 2I − A_K` is nonnegative and irreducible with largest eigenvalue `> 2`, so its Perron
    vector `u > 0` has `A_K u < 0`. Hence the polyhedron `{u ≥ 1, −A_K u ≥ 1}` is nonempty.
  * Size: a vertex of that polyhedron solves `|K|` tight equations, so by Cramer's rule, times the absolute
    determinant, there is an integral `v` with entries at most `|K|!·3^{|K|}`. Off-diagonal weights above 3
    can be truncated to 3 first: a pair with weight `≥ 3` is already non-PSD, so it occurs only when
    `|K| = 2`.
* **The charging scalar.** `L = Σ_{i∈K} v_i p_i`. Firing `j` with fired value `d = p_j > 0` changes `L` by
  `−d Σ_{i∈K} v_i a_ij`: this is `≥ 0` if `j ∉ K` and `≥ d` if `j ∈ K`. So `L` never decreases, and grows
  by at least the fired value at each firing in `K`.
* **Two-sided estimate.** Take a phase in which every node of `K` fires, and let `D` be the total fired
  value at nodes of `K` in it.
  * Until its first firing in the phase, a node's position can only increase, so its starting position is
    at most its first fired value. Hence `L_start ≤ M·D`.
  * After its last firing it is minus its last fired value and then only increases. Hence `L_end ≥ −M·D`.
  * Also `L_end − L_start ≥ D ≥ 1` and `D < 2^X`.
* **Count per witness.** Order the phases charged to one witness in time. While `L_start > 0`, each phase
  multiplies `L` by at least `1 + 1/M`, inside `[1, M·2^X]`. While `L_end < 0`, each phase divides `|L|` by
  at least `1 + 1/M`, inside the same range. At most two phases have `L_start ≤ 0 ≤ L_end`. So there are at
  most `2m + 2` phases per witness, for any `m` with `M^{m+1}·2^X < (M + 1)^m`, i.e. `m = O(M log(M·2^X))`.
* **Total.** Steps `≤ (number of witnesses · (2m + 2) + 1) · (max steps per phase)`.

**The two places that use classifications:**
1. **`|K| ≤ 10`.** A witness is a connected diagram all of whose proper connected subdiagrams are of
   finite or affine type: a *hyperbolic diagram*. These have rank at most 10, by their classification.
   That gives at most `(r + 1)^{10}` witnesses and a uniform `M = 10!·3^{10}`. Without it, the number of
   witnesses and the size of `M` could be exponential in `r`, and so could `c(r)`.
2. **Phase length.** A positive-firing play on a connected positive definite `A_C` has at most
   `|Φ⁺(A_C)|` firings. Here `Φ⁺` is the set of positive real roots: the orbit of the simple roots under
   the Weyl group generated by `s_i(x) = x − (x, α_i) α_i`, intersected with the nonnegative cone; it is finite
   because `A_C` is positive definite. Each firing at a positive position lowers the number of positive roots on which the
   position functional is positive by exactly one. And `|Φ⁺| ≤ max(r², 120)` by the ADE classification
   (`k(k+1)/2` for `A_k`, `k(k−1)` for `D_k`, and 36, 63, 120 for `E_6, E_7, E_8`).

## 3. What would help

* A direct proof that every non-PSD `A` has a non-PSD principal submatrix of size at most `k₀` for some
  explicit `k₀`, with an explicit integral `v` on it of polynomially bounded size. Or a different charging
  scheme that needs only polynomially many witnesses of bounded "weight".
* A direct polynomial bound on the length of positive-firing plays on positive definite components. Or a
  change of strategy that avoids long finite plays while keeping the step rules: for example, charging
  finite plays to the same scalar `L`, or bounding them by a potential.
* Please state clearly which parts are complete and which rely on unproved claims, and give exact
  statements of any cited theorems.
