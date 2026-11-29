# Prover prompt: a classification-free proof of uniform growth (Conjecture UG)

We have a proof (below) that the height-bounded numbers game can be played to a stopping position in
`c(r)(X + 1)` steps with `c(r)` polynomial. We are formalizing it in Lean with no axioms beyond Lean's
standard ones. The counting core is already formalized. The proof also uses **two classification results**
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
* Positions `p ∈ Zʳ`; heights `h(α_i) > 0`; a current height `h(y) > 0`.
* **Firing** `i` is allowed if `p_i > 0` and `h(y) − p_i h(α_i) > 0`. It maps `p_j ↦ p_j − a_ji p_i` (so
  `p_i ↦ −p_i`) and `h(y) ↦ h(y) − p_i h(α_i)`.
* **T-position:** all `p_i ≤ 0`, or some `i` has `p_i > 0` and `p_i h(α_i) ≥ h(y)`.
* `X = log₂(h(y) / min_i h(α_i))`. The sum of all fired values `p_i` over a whole play is less than `2^X`.
* **Steps** are single allowed firings, or **affine macros**: on a connected principal submatrix `A_J` that
  is positive semidefinite of corank 1, one step may replace the position by the endpoint of an allowed play
  firing only nodes of `J`, stopped when no node of `J` is positive or at the first T-position.
* **Statement:** from every start, some polynomial-time strategy reaches a T-position within
  `c(r)(1 + max(0, X))` steps.

## 2. The existing proof (round 9) and where it uses classifications

**Strategy.** In phases. Start with `P = ∅`. Fire the least positive node `i` (after a T-test) and add it to
`P`. If `A_P` is not PSD, end the phase. Otherwise, let `C` be the component of `i` in `P`, which is PSD and
connected. Play it until no node of `C` is positive: by single firings if `A_C` is positive definite, by one
affine macro if it is singular.

**Counting** (formalized). Call `K` a witness if `A_K` is not PSD but every proper principal submatrix is.
* Every reset phase contains a witness all of whose nodes fired in the phase.
* Each witness has an integral `v` with `1 ≤ v ≤ M` and `Σ_{i∈K} v_i a_ij ≤ −1` for `j ∈ K`.
* `L = Σ_{i∈K} v_i p_i` never decreases, and grows by at least the fired value at each firing in `K`.
* Over a phase in which all of `K` fires, with `D` the fired value on `K`: `L_start ≤ M·D` and
  `L_end ≥ −M·D`. So the phases charged to one witness number at most `2m + 2`, where
  `M^{m+1}·2^X < (M + 1)^m`, i.e. `m = O(M log(M·2^X))`.
* Total steps are at most `(#witnesses · (2m + 2) + 1) · (max steps per phase)`.

**The two places that use classifications:**
1. **`|K| ≤ 10`** (a hyperbolic diagram has rank at most 10). This gives polynomially many witnesses,
   `≤ (r + 1)^{10}`, and a uniform `M = 10!·3^{10}` (LP vertex plus Cramer, after truncating weights at 3).
   Without it, the witnesses could be exponentially many and `M` exponential, and `c(r)` would be
   exponential.
2. **Phase length.** A positive-firing play on a connected positive definite `A_C` has at most
   `|Φ⁺(A_C)| ≤ max(r², 120)` firings. The play is a reduced word, so its length is at most the number of
   positive roots; the bound on that number uses the ADE classification.

## 3. What would help

* A direct proof that every non-PSD `A` has a non-PSD principal submatrix of size at most `k₀` for some
  explicit `k₀`, with an explicit integral `v` on it of polynomially bounded size. Or a different charging
  scheme that needs only polynomially many witnesses of bounded "weight".
* A direct polynomial bound on the length of positive-firing plays on positive definite components. Or a
  change of strategy that avoids long finite plays while keeping the step rules: for example, charging
  finite plays to the same scalar `L`, or bounding them by a potential.
* Please state clearly which parts are complete and which rely on unproved claims, and give exact
  statements of any cited theorems.
