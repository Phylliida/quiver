# Rank 4: the patched program halts without the cap (2026-11-28)

**Setting.**
* `n = 4`, at the user's parameter `s² = 2^{1/5}`.
* `χ_c` is irreducible (`V = 0`). For valid inputs (`ρ` real, simple, strictly dominant) this is
  exactly the `V = 0` case. The alternative `χ_c = f·f*` would give the eigenvalues `±ρ`, which the
  program rejects with "Eigen tie".
* The **patched program** is the user's first-found adjacent descent with the stopping rules Pair, TS
  and ICC (PATCH-PROPOSAL.md), but **without** the entry cap.

**Theorem R4.** In this setting, every run of the patched program halts.

**Theorem R4′** (unpatched, partial). In this setting, an infinite run of the unpatched program, with
any move rule, must have all four heights tending to 0 with signature `(2,2)` or `(1,3)`. In
signature `(2,2)`, the triple rule TS fires at every sufficiently late state of such a run.

The two new ingredients are Proposition 1 (all four heights vanish, signature `(2,2)`) and
Proposition 2 (`Z = ∅`).
* Both are due to the prover model (PROVER-INSIGHTS.md).
* I re-derived them below in full. The key identity was also checked numerically, to `10⁻⁴⁹` along
  runs for both signs of `ρ`.
* The other regimes use results from earlier notes, cited as they come.

## 0. Notation and standing facts

* `A = U + Uᵀ`, `χ(x,y) = xᵀUy`, and `c = −U⁻¹Uᵀ`.
* `W₁` and `W₂` are the `c`-invariant planes for `ρ^{±1}` and `μ^{±1}`. They are `A`-orthogonal and
  each is a hyperbolic plane. `P_j` is the projection onto `W_j`, and `t_j = r_j + r_j⁻¹` with
  `(r₁, r₂) = (ρ, μ)`.
* `ψ = sλ₊ + λ₋/s = A(x', ·)` with `x' ∈ W₁`. Inside `W₁` put `y' ⊥ x'`, so `W₁ ∩ ker ψ = Ry'`.
* `X₁(z) = A(P₁z, P₁z)/2` and `X₂(z) = A(P₂z, P₂z)/2`, so `X₁ + X₂ = 1` on roots.
* **Sign facts.** The sign rule gives `sign A(x',x') = −sign ρ`, hence `sign A(y',y') = sign ρ`.
  * In signature `(2,2)`, `det A = f(1) = (2 − t₁)(2 − t₂) > 0`, so `sign μ = sign ρ`.
  * In signature `(3,1)` or `(1,3)`, `f(1) < 0` forces `ρ > 1`.
* **Arithmetic coordinates.** `u(z) := λ₊(z) ∈ K = Q(ρ)` is injective on `Z⁴`, since `V = 0`.
  * `λ₋(z) = ε σ(u(z))` with `σ: ρ ↦ ρ⁻¹` and `ε = ±1`.
  * `c` acts by multiplication by `ρ`.
  * `A(z, z') = Tr_{K/Q}(β u σ(u'))` for some `β ∈ K⁺`, so `χ(z, z') = Tr(β u σ(u')/(1 − ρ⁻¹))`. This
    uses `χ(v,w) = A(v, Dw)` with `D = (1−c)⁻¹`, which acts as `(1−ρ)⁻¹` on `u`-coordinates.
  * The values `u σ(u')` lie in the finitely generated `Z`-module `I·σ(I)`, where `I = u(Z⁴)`. So
    nonzero elements built from them have norms bounded below.
* **Invariants along every run** (V0-PROOF / PROVER-PROMPT-P §9):
  * `h U_t⁻¹ hᵀ = χ(w*, w*) = (2 − t₁)A(x',x')/2 =: k > 0`, where `w* = (1 − c)x'`;
  * `h G_t⁻¹ hᵀ = A(x', x')`.
* **Lemma F(a).** In ambient signature `(2,2)`, the Gram matrix of three independent vectors has
  signature `(2,1)` or `(1,2)`. So TS fires on that triple iff its determinant is positive.

## 1. Four vanishing heights in signature `(2,2)`: TS fires (Proposition 1)

**Proposition 1.** Take any sequence of exceptional frames `(z₁, z₂, z₃, z₄)` (states) with all four
heights tending to 0. This holds at any `x` on the pencil and under any move rule. Then eventually
`det G(z₂,z₃,z₄) > 0` or `det G(z₁,z₂,z₃) > 0`, so TS fires.

### 1a. End-minor formula

Put `D = (1 − c)⁻¹`, so that `χ(v,w) = A(v, Dw)`.
* The `A`-adjoint of `c` is `c⁻¹`, so `D* = (1 − c⁻¹)⁻¹ = −c(1 − c)⁻¹`.
* Hence `D + D* = 1` and `D*D = (2 − c − c⁻¹)⁻¹`, which acts as `d_j := 1/(2 − t_j)` on `W_j`.

**The dual vectors at the ends.** Let `y_i` be the `A`-dual basis, defined by `A(y_i, z_k) = δ_ik`.
* The first column of the unitriangular `U_t` gives `χ(z_k, z₁) = δ_{k1}`, i.e. `A(z_k, Dz₁) = δ_{k1}`.
  So `y₁ = Dz₁`.
* The last row gives `χ(z₄, z_k) = δ_{4k}`, i.e. `A(D*z₄, z_k) = δ_{4k}`. So `y₄ = D*z₄`.
* `(G⁻¹)_{ee} = A(y_e, y_e) = det G_{ê} / det A`.

Therefore, for `e ∈ {1, 4}`:

`det G_{ê} / det A = A(z_e, D*D z_e) = 2[d₁X₁(z_e) + d₂X₂(z_e)] = 2[d₂ + (d₁ − d₂)X₁(z_e)]`.

**Numerical check.** `v0/` script in the 2026-11-28 session: error at most `9·10⁻⁴⁹` along runs, for
both signs of `ρ`.

### 1b. Signs

* `sign(d₁ − d₂) = sign ρ`.
  * For `ρ > 1`: `t₁ > t₂ > 2`, so `d₁, d₂ < 0` and `|d₁| < |d₂|`.
  * For `ρ < −1`: `t₁ < t₂ < −2`, so `0 < d₁ < d₂`.
* Write `P₁z = (ψ(z)/A(x',x'))x' + β(z)y'`. Then
  `X₁ = ψ²/(2A(x',x')) + β²A(y',y')/2`.
  * Also `λ₊(y') ≠ 0`, since `ker λ₊ ∩ ker λ₋ ∩ W₁ = 0`.
  * So for bounded `ψ`, `|λ₊(z)|` and `|β(z)|` are bounded together.

**`ρ < −1`.** Here `A(x',x') > 0`, `A(y',y') < 0`, `d₂ > 0` and `d₁ − d₂ < 0`. So
`X₁(z) ≤ ψ(z)²/(2A(x',x'))`, which gives
`d₂ + (d₁ − d₂)X₁(z₁) ≥ d₂ − |d₁ − d₂| ψ(z₁)²/(2A(x',x')) > 0` once `ψ(z₁)` is small.
* TS fires on `{z₂, z₃, z₄}` as soon as the first height is small. Proposition 1 holds.

**`ρ > 1`.** Here `d₂ < 0 < d₁ − d₂` and `A(y',y') > 0`.
* TS is silent on `{z₂, z₃, z₄}` iff `X₁(z₁) ≤ X* := |d₂|/(d₁ − d₂)`, which bounds `β(z₁)`, hence
  `|u(z₁)|`.
* Likewise TS silent on `{z₁, z₂, z₃}` bounds `|u(z₄)|`.
* So if both triples stayed TS-silent along a subsequence, the two end vectors would have bounded
  `u`. Lemma 1c excludes this.

### 1c. Lemma: two bounded `u`-coordinates are impossible

**Lemma 1c.** Along a sequence of frames with all heights tending to 0, no two positions `i < j` can
both keep `u_i = u(z_i)` and `u_j` bounded.

*Proof.*
1. **Bounded conjugates.**
   * `σu = ε(√x ψ − x u)` at the first place, so `σu_i` and `σu_j` are bounded.
   * At the other place (`ρ ↦ μ`, written with a prime), `β₂ u'_ℓ (σu_ℓ)' = X₂(z_ℓ) = 1 − X₁(z_ℓ)`
     is bounded.
   * So `PQ` is bounded, where `P = u'_j(σu_i)'` and `Q = u'_i(σu_j)'`.
2. **The triangular zero.**
   * Expand `0 = χ(z_j, z_i) = Tr(β u_j σu_i/(1 − ρ⁻¹))` over the four embeddings. The two
     first-place terms are bounded.
   * The other two terms are `aP + bQ`, with `a = β₂/(1 − μ⁻¹) ≠ 0` and `b = β₂/(1 − μ) ≠ 0`.
   * So `aP + bQ` is bounded. Together with step 1, this bounds `P` and `Q`.
3. **An element that must vanish.** Put `E = u_jσu_i − u_iσu_j`. Then:
   * `σE = −E`;
   * at the first place, `E = ε√x(u_jψ_i − u_iψ_j) → 0`;
   * at the other place, `E' = P − Q` is bounded.

   So `|N_{K/Q}(E)| = E²E'² → 0`. Since `E ∈ I·σ(I)` has bounded denominator, eventually `E = 0`,
   i.e. `u_j/u_i ∈ K⁺`.
4. **The two roots are orthogonal.** On the `K⁺`-line `S = u_iK⁺` the form `χ` is symmetric, because
   `vσw = wσv` for `v, w ∈ S`. Hence `χ(z_i,z_j) = χ(z_j,z_i) = 0` and `A(z_i,z_j) = 0`.
   * `S_R` is positive definite, and it is the sum of one positive line in each `W_k` (the two real
     places of `K⁺`).
5. **The other roots are bounded.** Put `J = 2D − 1 = (1+c)(1−c)⁻¹`. Then `J* = −J`, `J` preserves
   each `W_k`, and `J² = b_k²` on `W_k` with `b_k = (1 + r_k)/(1 − r_k)`. Since `J` is skew, it maps
   `S_R ∩ W_k` onto its orthogonal complement in `W_k`. So `J(S_R) = S_R^⊥` and `J(S_R^⊥) = S_R`.
   * Take another frame root `z = X + Y` with `X ∈ S_R` and `Y ∈ S_R^⊥`.
   * For `v ∈ {z_i, z_j}`, one of `χ(z,v)` and `χ(v,z)` vanishes. These equal
     `[A(z,v) ± A(z,Jv)]/2`, so `A(X,v) = ±A(JY, v)`.
   * Since `z_i/√2, z_j/√2` is an orthonormal basis of `S_R`, this gives `A(X,X) = A(JY,JY)`, which
     equals `−Σ_k b_k² A(Y_k,Y_k)`.
   * Hence `2 = A(z,z) = Σ_k (b_k² − 1)(−A(Y_k,Y_k))`, where `−A(Y_k,Y_k) ≥ 0` because `S_R^⊥ ∩ W_k`
     is a negative line, and `sign(b_k² − 1) = sign r_k`.
   * **`ρ < −1`** (so also `μ < 0`): the right side is `≤ 0`, which is impossible.
   * **`ρ > 1`:** `−A(Y_k,Y_k)` and `A(X,X)` are bounded by constants that do not depend on `S`.
     Cauchy–Schwarz in the two definite pieces then bounds every `A(z,w)` uniformly. So the Gram
     matrices are bounded.
6. **Contradiction.** A bounded `U_t` has bounded `U_t⁻¹`, so `hU_t⁻¹hᵀ → 0` along the sequence. This
   contradicts the invariant `= k > 0`. ∎

This finishes Proposition 1. Note that it uses no move rule, no algebraicity of `s`, and neither Pair
nor ICC.

## 2. `Z = ∅` is impossible at `s²` (Proposition 2)

**Proposition 2.** There is no infinite run (any move rule) at `s²` in which all four limit heights
are positive. This holds in signature `(2,2)` and `(1,3)`.

### 2a. Arithmetic facts at `s²`

* `ker ψ` contains **no rational line**: that would mean `V ≠ 0`.
* `ker ψ` contains **no `A`-null line defined over a field `E` with `[E:Q] ≤ 2`.**
  * Write it as `v ∈ E⁴`. Then `s²λ₊(v) = −λ₋(v)` with `λ±(v) ∈ KE`, a field of degree `≤ 8`. Since
    `5` does not divide that degree, `λ₊(v) = λ₋(v) = 0`.
  * So `v ∈ W₂ ⊗ C` is null, i.e. a `c`-eigenvector, and its eigenvalue `μ^{±1}` would lie in `E`.
    But `μ` has degree 4.

### 2b. Exact resonance

Let the limits be `L_i > 0`.
* The `α`'s on moves actually taken are bounded, since `αh_p < 2h_m ≤ 2H`.
* Discard the finitely many move types `(m, p, α)` that occur only finitely often. For every remaining
  type, passing to the limit in `h'_m = |h_m − αh_p|` gives `|L_m − αL_p| = L_m`, so `αL_p = 2L_m`.
* So every late move is the flip `γ'_m = αγ_p − γ_m`.
* **A frozen particle cannot be a recurring pivot.** The mover would land at `2L_m − h_m < L_m`, below
  its own limit (`h_m > L_m`, since heights strictly decrease on that particle's moves).
* Hence the particles that take part in recurring moves move infinitely often, and their norms tend
  to `∞`.

### 2c. Components

In a connected component `I` of the recurring-move graph, the limits satisfy `L_i = τk_i` with `k_i`
positive integers.
* With `y_i = γ_i/k_i`, every move is `y'_m = 2y_p − y_m`.
* So the rational span `M_I` is constant. There is a rational covector `ℓ` on `M_I` with `ℓ(y_i) = 1`,
  preserved because `2 − 1 = 1`.

**`|I| ≤ 3` is impossible.** Some `y_i` escapes inside the slice `{ℓ = 1} ∩ M_I`, of dimension
`≤ 2`. Its limit direction is null, lies in `ker ψ`, and lies in `D_I = M_I ∩ ker ℓ`.
* If `dim D_I = 1`, this is a rational line in `ker ψ`.
* If `dim D_I = 2` and `A|_{D_I} ≢ 0`, it is a null line over a quadratic field.
* If `D_I` is totally isotropic, then `D_I = D_I^⊥` and `A(y₀, δ_i)` is constant for
  `y_i = y₀ + δ_i`. This confines the escape to the rational line `D_I ∩ y₀^⊥`.

All three contradict 2a. So `I` is everything, and `ℓ` is a covector on all of `Q⁴`.

### 2d. No late wiggles

Every particle satisfies `‖P₁γ_i‖ → ∞`.
* Otherwise, along a subsequence `γ_i/‖γ_i‖` tends to a null line in `W₂`, i.e. a `c`-eigenline,
  killed by `ℓ` (`ℓ(γ_i) = k_i`).
* But the covectors `ℓ ∘ cᵏ` span `Q⁴*` (`χ_c` is irreducible), and they would all kill that
  eigenline.

**Positive-pair barrier.** If `|A(z,w)| < 2` and the heights are bounded, then `P₁z, P₁w` are
bounded.
* *Proof.* Take an orthonormal basis of the positive plane `E = span(z,w)`. The `W₁`-Gram `S` has
  eigenvalues `−u ≤ 0` and `1 + v ≥ 1`, because each `W_k` is `(1,1)`.
* The area identity `Ω_k(v,w)² = −b_k² det H_k`, for `Ω = χ − χᵀ = A(·, J·)`, gives
  `|b₁|√(u(1+v))` and `|b₂|√(v(1+u))` for the two pieces. Their difference is at most
  `|Ω(e₁,e₂)| = |α|/√(4 − α²) ≤ 1/√3`.
* For `ρ > 1`, `|b₁| < |b₂|`, which forces `v` to be bounded. For `ρ < −1`, `|b₁| > |b₂|`, which forces
  `u` to be bounded.
* The sign facts of §0 then bound the `y'`-component. ∎

So eventually every pair has `|A| ≥ 2`. All Gram entries are nonzero, wiggle-adjacent pairs are
consecutive, and every move is a plain adjacent swap.

### 2e. The alternating invariant

In position order put `D* = y_{(1)} − y_{(2)} + y_{(3)} − y_{(4)}`, where `y_{(k)}` is the rescaled
vector in position `k`.
* Both adjacent updates `(p, q) → (2p − q, p)` and `(p, q) → (q, 2q − p)` preserve the ordered
  difference `p − q`. So `D*` is constant.
* `D*` is rational and nonzero, because the `γ`'s form a basis.
* But `ψ(y_{(k)}) → τ` for every `k`, so `ψ(D*) = 0`. This contradicts 2a. ∎

## 3. Proof of Theorem R4 (all regimes)

Let `Z` be the set of particles whose height tends to 0, in an infinite run with the rules silent.

| regime | why it is impossible or caught |
|---|---|
| `|Z| = 1` | impossible (T-Thm 5.1(d)) |
| `|Z| = 2` | impossible at `s²`, `V = 0`. `ψ` would vanish on `γ_i − μγ_j`; the degree argument forces `μ ∈ K⁺`; then the trace identity gives `α² − 2 = 2`, i.e. `α = 2`, contradicting `α ≥ 3` (PROVER-PROMPT-P §3) |
| `|Z| = 3` | `Z`-lattice `M` of rank 3. If `p(M) ≤ 1`, TS fires. If `M` is definite, there are finitely many roots. If `M` is semidefinite, `ψ` kills `(1 − c_M)M` (TP Thm 3.1), giving `V ≠ 0`. In signature `(2,1)` with `x'_M` timelike, the window is finite. In the transversal case, Thm B (V0-PROOF). The tangent case needs `[Q(ρ):Q] ≥ 6` (V0-PROOF, Thm B remark) |
| `|Z| = 4`, signature `(3,1)` | `ρ > 1`, so the window is finite (TERMINATION Prop. 1.1) |
| `|Z| = 4`, `(1,3)` | every triple has `p ≤ 1`, so TS fires at step 0 |
| `|Z| = 4`, `(2,2)` | Proposition 1: TS fires |
| `Z = ∅` | Proposition 2 (or, for the patched program, Pair + ICC: V0-PROOF Cor. C′) |

Signature `(4,0)` would make `W_U` finite, and `det A = f(1) ≠ 0` rules out degenerate `A`. ∎

**Theorem R4′** follows from the same table without the rule columns:
* `|Z| = 1, 2, 3` and `Z = ∅` are impossible for any rule;
* in `(2,2)` with `|Z| = 4`, Proposition 1 says TS fires late, but this does not stop the unpatched
  run.

So the unpatched open case is exactly **`|Z| = 4` in `(2,2)` or `(1,3)`**.

## 4. Remarks

* The proofs of Propositions 1 and 2 above follow the prover's arguments, with every step re-derived
  here. The facts used from earlier notes are:
  * T-Thm 5.1;
  * TP Thm 3.1;
  * Theorem B and its tangent remark;
  * TERMINATION Prop. 1.1;
  * the invariant `hU⁻¹hᵀ = k`.
* Proposition 1 holds at **every** pencil parameter. So for `n = 4`, `V = 0`, TS alone already detects
  every four-vanishing run of the patched program, under any move rule.
* What remains for `n = 4` is only the unpatched question.
