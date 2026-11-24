# The V = 0 conjecture: proof attempt (2026-11-24, afternoon)

**Conjectures.**
* **(C0)**, the user's program unpatched: at `s² = 2^{1/(n+1)}` with `V = 0`, the first-found run
  halts.
* **(C1)**, the patched program: at that `s` with `V = 0`, every infinite first-found run triggers
  Pair, TS or ICC.

(C0) implies (C1).

What was already known for `V = 0` at the algebraic `s`. The regime labels follow
TERMINATION-PROOF.md Thm 3.3 and COMPLETENESS.md.

| regime | status |
|---|---|
| `|Z| = 2` | impossible (Thm 2.1) |
| semidefinite `Z`-lattice | impossible (Cor. 3.2) |
| `|Z| = 3` with `A_M` of signature `(1,2)` | impossible (V0 Thm 1; and TS fires) |
| `p(M) ≤ 1`, any `|Z|` | TS fires (patched) |
| `Z = ∅` | Pair or ICC fires under (R1) (COMPLETENESS Thm 20.1) |
| `|Z| = 3`, `(2,1)` | open; this note |
| `|Z| ≥ 4`, `p ≥ 2` | open |

## Lemma A (`|Z| = 3`, bounded `Z`-Gram): impossible at the algebraic `s` when `V = 0`

**Lemma A.** Take an infinite run (any rule) at `s² = 2^{1/(n+1)}` with `V = 0`, `|Z| = 3`, and `A_M`
nondegenerate. Assume that `s² ∉ K·F`, where `K = Q(ρ)` and `F` is the quadratic field below. This
holds automatically unless `2[K:Q] = n + 1`. Then the `Z`-Gram is unbounded.

*Proof.*
1. **Recurrence.** Suppose the `Z`-Gram takes finitely many values, and let `G*` recur at times `t_k`.
   * As in COMPLETENESS Lemma 14.1, `z(t_k) = z(t₀)·X_k` with `X_k ∈ Aut(M, χ_M)`.
   * The `Z`-heights tend to 0, so `ψ∘X_k → 0` on `M`.
2. **Structure of `c_M`.**
   * `c_M` is the Coxeter transformation of `(M, χ_M)`. Its characteristic polynomial is a reciprocal
     cubic, `(x − ε)(x² − tx + 1)` with `ε = ±1` and `t ∈ Z`.
   * Every `X ∈ Aut(M,χ_M)` commutes with `c_M` (Serre duality).
   * **`|t| < 2`:** the eigenvalues lie on the unit circle, `Aut(M,χ_M)` acts on `M*_R` preserving a
     norm up to a bounded factor, and `ψ∘X_k → 0` is impossible.
   * **`|t| = 2`:** `c_M` is unipotent up to sign, so `X_k = ±(polynomial in c_M)` is unipotent up to
     sign. Unipotent maps do not contract covectors to 0, again impossible.
   * **`|t| > 2`:** the eigenvalues `ε, μ, 1/μ` are distinct and real, with `μ ∈ F := Q(√(t²−4))`, a
     real quadratic field. So `c_M` is regular semisimple, and
     `X_k = q_k(c_M)` with `q_k(μ)q_k(1/μ) = 1` and `q_k(ε) = ±1` (χ-invariance).
3. **Contraction.** Decompose `ψ|_M = αℓ_μ + βℓ_{1/μ} + γℓ_ε` into eigen-covectors, which are defined
   over `F`. Then `ψ∘X_k = αq_k(μ)ℓ_μ + βq_k(μ)^{−1}ℓ_{1/μ} ± γℓ_ε → 0`. This forces `γ = 0` and
   `αβ = 0`. So `ψ|_M` is a real multiple of `ℓ_μ` (or of `ℓ_{1/μ}`), whose coordinates in a `Z`-basis
   of `M` lie in `F`. Hence `ψ(x)/ψ(y) ∈ F` for all `x, y ∈ M` with `ψ(y) ≠ 0`.
4. **The field argument.** Write `a_x = λ₊(x)` and `b_x = λ₋(x)`, both in `K`.
   * `ψ_s(x) = (s²a_x + b_x)/s`, so `s²(a_x − f a_y) = f b_y − b_x`, where `f = ψ(x)/ψ(y) ∈ F`.
   * Since `s² ∉ KF`, this gives `a_x = f a_y` and `b_x = f b_y`.
   * If `a_y = 0`, then `λ₊|_M = 0`, so `M ⊂ V`, impossible. So `λ₊(M) ⊂ a_y·F`, whose `Q`-span has
     dimension `≤ 2 < 3 = rk M`.
   * Hence `λ₊` has a nonzero rational kernel vector in `M`, so `V ≠ 0`. Contradiction.
5. **When `s² ∉ KF` holds.** `[Q(s²):Q] = n + 1`. If `s² ∈ KF`, then `n + 1` divides `[KF:Q]`, which is
   `d` or `2d` with `d = [K:Q] ≤ n`. That forces `2d = n + 1`. ∎

**Remarks.**
* Lemma A uses no rule and no first-found specifics, and it needs no Schmidt.
* Together with V0's Theorem V: in signature `(2,1)` with `|Z| = 3`, an infinite run must have an
  **unbounded** `Z`-Gram whose heights decay **slower than every power** of `‖z‖`.
* The two explicit evaders of COMPLETENESS §22/§24 have a bounded `Z`-Gram, and they need `V ≠ 0`
  (a rational kernel vector). This is consistent with Lemma A.

## Theorem B (`|Z| = 3`, signature `(2,1)`, transversal): impossible at the algebraic `s` when `V = 0`

**Setting.** An infinite run (any rule), `s² = 2^{1/(n+1)}`, `V = 0`, `|Z| = 3`, `A_M` of signature
`(2,1)`. Write `ψ|_M = A(x',·)`. If `x'` is timelike, the window in `M` is finite; so `x'` is spacelike
or null. **Transversal case:** `x'` is spacelike, i.e. `Q*_M(ψ|_M) ≠ 0`. Then `ker ψ ∩ M_R` is a
`(1,1)` plane with isotropic lines `ξ, ξ'`, normalized by `A(ξ,ξ') = 1`. Put `x̂ = x'/|x'|`.

**Coordinates** (as in V0 Thm V): `z = aξ + bξ' + γx̂`, so `ψ(z) = Kγ` with `K = |x'|`.
* A root has `ab = r² := 1 − γ²/2`. For small `γ`, `a` and `b` share a sign `ε` (the branch), and
  `|a| = re^{τ}`, `|b| = re^{−τ}`. This defines the position `τ`, and `‖z‖ ≍ e^{|τ|}`.
* Two roots with small heights pair as `A(z_i,z_j) = 2ε_iε_j r_ir_j cosh(τ_i − τ_j) + γ_iγ_j`.
  Consequences for late `Z`-pairs:
  * (i) `|A| ≥ 2 − O(γ²)`, so integer pairings `0, ±1` do not occur.
  * (ii) `A = 2` forces `|Δτ| = |γ_i − γ_j|/√2 + O(γ²)`, and then `‖z_i‖ ≍ ‖z_j‖`.
  * (iii) `A ≥ 3` forces `|Δτ| ≥ arccosh(3/2) − o(1) = 0.9624 − o(1)`, and
    `A ≥ e^{|Δτ|}(1 − O(γ²))`.

**Extended Theorem V.** Fix `ε > 0`. Only finitely many nonzero `v ∈ M` with `A(v,v) ∈ {0, 2}` satisfy
`ψ(v) < ‖v‖^{−ε}`.
* *Proof.* V0's proof applies word for word. For isotropic `v` it even gives `|L₂L₃(v)| ≍ γ²`, so the
  product is smaller still.
* Schmidt's theorem then puts infinitely many violators in one rational plane `W`. A rational line
  holds only `kv₀`, whose `ψ` grows.
* In `W` the limit direction is isotropic with `ψ = 0`. That is impossible when `W` is definite;
  gives `V ≠ 0` when `W` is degenerate; and contradicts Lemma G when `W` is Lorentzian. ∎

**Theorem B.** In the transversal case, no such run exists.

*Proof.* Fix `0 < ε < c < c* = 1 − log 2/arccosh(3/2) ≈ 0.2798`, and put `f(z) = log γ(z) + c|τ(z)|`.
1. **Moves with `α ≥ 3`** (mover `m`, pivot `p`). Admissibility `αγ_p < 2γ_m` and (iii) give
   `log γ_p < log γ_m + log 2 − |Δτ| + o(1)`. With `|τ_p| ≤ |τ_m| + |Δτ|`:
   `f(p) ≤ f(m) − δ₀`, where `δ₀ = (1−c)·0.9624 − log 2 − o(1) > 0`.
2. **Moves with `α = 2`.** By (ii), `f(m) − f(p) ≥ (γ_m − γ_p)/γ_m − c|γ_m − γ_p|/√2 − O(γ²) > 0`.
   So in every move the mover is not the minimizer, and `F*(t) := min_{i∈Z} f(z_i(t))` is
   non-increasing.
3. **Late minimizers never make an `α = 2` move.**
   * Suppose particle `j` with `f(z_j) = F*(t)` later moves with `α = 2` and pivot `p`. Then
     `δ = z_j − z_p` is a rational isotropic vector with
     `0 < ψ(δ) = K(γ_j − γ_p) < Kγ_j = K e^{F*(t) − c|τ_j|}`, and `‖δ‖ ≤ C e^{|τ_j|}` by (ii).
   * Extended Theorem V gives `ψ(δ) ≥ ‖δ‖^{−ε} ≥ C^{−ε} e^{−ε|τ_j|}`, except for finitely many `δ`.
     Each exceptional `δ` has a fixed `ψ(δ) > 0`, which eventually exceeds `Kγ_j → 0`.
   * Since `F*(t) ≤ F*(T)`, this gives `e^{(c−ε)|τ_j|} < C^ε K e^{F*(T)}`. That is false once `|τ_j|`
     is large, and all `Z`-norms tend to `∞`.
4. **Conclusion.**
   * Every `Z`-particle moves infinitely often (T-Thm 5.1(a)). Take the minimizer `j` at time `t`. At
     its next move it still holds `z_j(t)`, the move has `α ≥ 3` by step 3, and its pivot has
     `f < F*(t) − δ₀`. So `F*` drops by `δ₀` infinitely often, and `F* → −∞`.
   * The minimizing vectors then satisfy `ψ(z) ≤ K e^{F*} e^{−c|τ|} < ‖z‖^{−c}` for all large `t`.
     These are infinitely many distinct vectors, contradicting (Extended) Theorem V with exponent `c`. ∎

**Remarks.**
* Theorem B contains Lemma A in the transversal case, and it needs neither a bound on the Gram nor
  the `s² ∉ KF` hypothesis.
* It holds for **any move rule**, so it is part of (C0) itself, the unpatched conjecture.
* **Tangent case** (`x'` null, `Q*_M(ψ|_M) = 0`). At the algebraic `s`, when `s² ∉ K`, this forces
  `λ₊|_M ∥ λ₋|_M` with `Q*_M`-isotropic restriction.
  * Then `ψ|_M ∝ A(ξ,·)`, where the isotropic line `ξ` is fixed by `ρ ↔ ρ^{−1}`. By Lemma G, `ξ` has
    degree `≥ 3` over `Q`.
  * With `V = 0`, the Galois argument forces `3 = rk M ≤ [K⁺:Q] = d/2`. So **the tangent case cannot
    occur when `d = [Q(ρ):Q] ≤ 5`.**
  * For `d ≥ 6` it is open. In this case heights near `ξ` scale like `1/‖z‖` (Dirichlet), so the
    Diophantine route does not apply, and a dynamical argument is needed.
