# Prover prompt: an all-integer version of a polynomial-time algorithm that uses irrational parameters

> **Status (2026-11-29): SOLVED** in round 13 (`prover-logs/prover-logs-12.txt`, R13.1 of `PROVER-INSIGHTS.md`). The endpoint-size hypothesis holds for `G(σ)` by `lem:gset`.


A decision procedure for mutation-acyclicity of quivers runs in polynomial time, but it compares real
algebraic numbers: it uses a real eigenvalue `ρ` of an integer matrix, eigenvectors over `Q(ρ)`, and
parameters `s = ρ^{j/(2n+1)}`. We want a version that uses **only integer and rational arithmetic with
numbers of polynomial bit size**, with a correctness proof simple enough to formalize in the Lean proof
assistant. In particular we want to avoid formally verified real-algebraic-number arithmetic and Sturm
sequences, unless no simpler route exists. This prompt is self-contained.

"Polynomial" means polynomial in `n` and `lg := ln(n(1 + β))`, where the input is an integer
skew-symmetric `n × n` matrix with entries at most `β` in absolute value.

## 1. The exact algorithm (what has to be reproduced)

**Data.** An integer upper unitriangular `n × n` matrix `U` with entries at most `β`. Put `A = U + Uᵀ`,
`⟨x, y⟩ = xᵀAy`, `c = −U⁻¹Uᵀ` (an integer matrix), and `Θ = n(1 + β)ⁿ`; then every eigenvalue `μ` of `c`
has `Θ⁻¹ ≤ |μ| ≤ Θ`.
* `ρ` is a simple real eigenvalue of `c` with `ρ > 1` and `|μ| < ρ` for every other eigenvalue `μ`. (The
  algorithm checks simplicity exactly with a polynomial gcd.)
* `λ₊`, `λ₋` are nonzero rows of `adj(c − ρI)` and `adj(c − ρ⁻¹I)`, so their entries lie in `Z[ρ]` and
  `Z[ρ⁻¹]`. A fixed sign rule chooses the sign of `λ₋`.
* For `j = 0, …, 2n` put `s_j = ρ^{j/(2n+1)}` and `ψ_j = s_j λ₊ + s_j⁻¹ λ₋`, a real covector.

**What the algorithm does with these numbers.**
* **Order selection.** It computes the signs of finitely many elements of `Q(ρ)`, each an integer
  polynomial in `ρ` of polynomial size (for example the entries of `X⁻ᵀλ±` for an integer matrix `X`).
* **Descents.** For each `j`, it runs an accelerated descent on integer bases of `Zⁿ`. Every decision is the
  sign of `ψ_j(z)` for an integer vector `z` it has computed, together with exact integer comparisons:
  * a move is allowed iff `|ψ_j(γ − αγ')| < ψ_j(γ)`;
  * a stopping test asks whether `p·ψ_j(σ) ≥ ψ_j(y)`;
  * a Euclidean division uses `⌊ψ_j(x)/ψ_j(δ)⌋`;
  * ties and "a height is zero" must also be detected.

  Each descent is cut off after `T_cap` macro-steps or when an entry exceeds `E_*`.
* **Certificate.** After a descent ends at an "obtuse" basis `Γ`, the algorithm needs an exponent `m ≥ 0`
  such that an integer check on `C = ±(c^m)ᵀ G⁻¹` passes (the check is exact). The algorithm takes the least
  `m` with `s_j² ρ^{2m} ∈ G(O)`, a finite union of at most `n` intervals whose endpoints are explicit ratios
  of elements of `Q(ρ)`. The check passes for all sufficiently large `m`, so any slightly larger `m` also
  works.

**The bounds available [proved].** For at least one `j` (one the algorithm cannot identify in advance), the
descent at `ψ_j`:
* finishes within the caps;
* only meets integer vectors with entries at most `E_*`, where `log E_* ≤ 6n⁵·lg`;
* has every height in `[h_*, H^*]`, with `log(H^*/h_*) ≤ 5n⁴·lg`.

This value of `j` is the only one the completeness proof uses. At every other `j`, aborting is harmless,
because YES answers carry exact certificates.
* **Liouville:** a nonzero algebraic integer of degree `d` whose conjugates all have modulus `≤ X` has
  modulus `≥ X^{1−d}`.
* `ρ − 1 ≥ (Θ + 1)^{1−n}`, and `ρ − |μ| ≥ sep := (2Θ²)^{−n³}` for every other eigenvalue `μ`.
* `ψ_j(z)·(denominator)` is an algebraic integer in `Q(ρ, s_j)`, of degree at most `n·2(2n+1)`, with
  conjugates bounded by `poly(Θ)·‖z‖`. So for integer `z` with `ψ_j(z) ≠ 0`, `|ψ_j(z)| ≥ 2^{−poly}·‖z‖^{−poly}`.

## 2. The task

Give a variant of this algorithm that uses only integer and rational arithmetic on numbers of polynomial bit
size, runs in polynomial time, and is correct. "Correct" means YES answers keep their exact certificates,
and the variant reproduces the exact algorithm's decisions at the value of `j` that the completeness proof
uses. The proof should be elementary.

Specifically:
1. **Approximating `ρ`.** A method to compute rationals `ρ⁻ < ρ < ρ⁺` with `ρ⁺ − ρ⁻ ≤ 2^{−P}`, for a given
   polynomial `P`, in polynomial time, with a short correctness proof. For example, bisection on the sign of
   the characteristic polynomial, using that `ρ` is the largest real root and is simple. You must explain
   how to get a certified starting bracket and how to keep the bracket around `ρ` and not another root, and
   whether Sturm sequences, Descartes' rule or a separation argument is the simplest proof.
2. **A rational stand-in for `ψ_j`.** A rational covector `g_j` (or a rational interval enclosure), computed
   from the approximations, such that `sign g_j(z) = sign ψ_j(z)` for every integer `z` with entries at most
   `E_*'` (a suitable polynomial-bit bound, covering the vectors the run queries, such as `γ − αγ'`). Also
   handle the Euclidean quotient `⌊ψ_j(x)/ψ_j(δ)⌋`. Give the required precision `P` explicitly.
3. **Zero and near-zero heights.** A rule for `|g_j(z)|` below the separation threshold (for example,
   "declare this `j` non-generic and skip it"), with a proof that it never fires at the `j` used by the
   completeness proof.
4. **Order selection and certificate exponent.** The same treatment for the sign tests in order selection
   and for choosing `m`. Show that the chosen `m` exceeds the least valid one by at most `O(1)`, so `c^m`
   (by repeated squaring) has polynomial bit size. Note that `m` itself may be exponentially large, since
   `log ρ` can be about `Θ^{−n}`.
5. **Bit sizes.** Show that every number computed has polynomially many bits.

You may replace `ψ_j` by any family of rational functionals, provided you prove that the completeness proof
still applies to it. The properties of `ψ_j = s_jλ₊ + s_j⁻¹λ₋` that the completeness proof uses are listed in
§3.

## 3. What the completeness proof uses about `ψ_j` (for reference)

* There is an integer isometry `L` from `(Zⁿ, χ_U)` to the root lattice of an acyclic quiver `Q₀`, with
  `L c L⁻¹ = Φ`. Under it, `ψ_j∘L⁻¹` is positive on one chamber `wΔ⁺` of the Weyl group, has a finite
  inversion set, and is nonzero on every real root ("generic").
* The simple roots of that chamber have heights at least `h_*` and the starting heights are at most `H^*`.
* At sufficiently large `m`, the vectors `c^m e_k`, written in that chamber's simple roots, have sign
  pattern `± sgn λ₊`, which makes the integer certificate check pass.

## 4. What to report

The variant, exactly; the precision and bit-size bounds; and complete, elementary proofs of all five items of
§2. State clearly which parts are complete and which rely on unproved claims.
