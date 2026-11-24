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
