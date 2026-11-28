# Insights from the prover model (2026-11-28)

**Source:** `prover-logs/prover logs.txt`. It contains five answers, at lines 868, 2135, 3211, 4441 and
5451; the rest is the model's thinking.

**Input:** the model was given `PROVER-PROMPT-P.md`.

**Verification status:**
* **[verified]** means checked numerically here.
* **[read]** means I followed the proof and found no gap, but did not check it line by line.
* **[sketch]** means the argument is only outlined.

## Headline results

| # | result | status | consequence |
|---|---|---|---|
| 1 | `n = 4`, signature `(2,2)` or `(1,3)`, at `s²`: **`Z = ∅` is impossible**, with no bounded-Gram assumption and any move rule | [read] (three independent proofs) | closes the last `Z = ∅` hole of (C0) for `n = 4` |
| 2 | On the beacon pencil (any `x`, either sign of `ρ`), any sequence of exceptional frames with all four heights `→ 0` **eventually has TS firing** on the triple 123 or 234 | key formula [verified]; rest [read] | **proves H4′. The patched program (Pair + TS + ICC) halts on every `n = 4`, `V = 0` input with no cap** |
| 3 | **Conjecture P is false** in general: a rank-6, `V = 0` example has an infinite `|Z| = 3` run at an algebraic `x* ∈ Q(ρ)` | [verified] | P must be restricted (see below). It does not affect (C0), and TS catches it |
| 4 | Necessary conditions on an unpatched `|Z| = 4` run in `(2,2)` | [read] | the open (C0) case is now heavily constrained |

## 1. `Z = ∅` excluded at `s²` (`n = 4`)

**Exact resonance.** Suppose all limits `L_i > 0`. The `α`'s on moves actually taken are bounded,
since `αh_p < 2h_m`. Discard the move types that occur only finitely often. For every remaining type,
`|L_m − αL_p| = L_m`, so **`αL_p = 2L_m` exactly**. Every late move is therefore the flip
`γ'_m = αγ_p − γ_m`.
* No frozen particle can be a recurring pivot: it would push the mover below its limit.

**Components.** In each connected component of the graph of recurring moves, the limits are rational
multiples of one value: `L_i = τk_i`. After rescaling, `y_i = γ_i / k_i` and `y'_m = 2y_p − y_m`, which
are **affine point reflections**.
* The component has a fixed rational affine span, and a fixed rational covector `ℓ` with `ℓ(y_i) = 1`.

**Arithmetic facts at `s²`.**
* `ker ψ` contains no rational line, and **no `A`-null line defined over a field of degree `≤ 2`**.
  * If `λ₊(v) ≠ 0`, the line would put `s² ∈ KE`, a field of degree 4 or 8.
  * Otherwise `v ∈ W₂`, and its null lines are `c`-eigenlines of degree 4.
* For every rational covector `ℓ ≠ 0`, the plane `ker ℓ ∩ ker ψ` is `A`-nondegenerate. Its dual-Gram
  determinant is a quadratic over `K`, so it cannot vanish at `s²`.

**Components of size `≤ 3` are impossible.** A particle that escapes would give a null line in
`ker ψ` lying in a rational direction space of dimension `≤ 2`. The totally isotropic case needs a
separate argument, which the answers supply.

**Size 4, proof A: alternating invariant** (answer 1).
* Normalize `p_i = γ_i / d_i`. Late moves are adjacent with no wiggle reordering; this uses the
  positive-pair barrier of §4.
* Then `D* = p₁ − p₂ + p₃ − p₄`, in position order, is **invariant**: both adjacent updates
  `(p,q) → (2p − q, p)` and `(p,q) → (q, 2q − p)` preserve `p − q`.
* But `ψ(D*) → L − L + L − L = 0`, and `ψ(D*)` is constant, so `ψ(D*) = 0` for a nonzero rational `D*`.
  That is impossible.

**Size 4, proofs B and C** (answers 2, 3). Apply Schmidt to the difference vectors
`d = y_m − y_p ∈ ker ℓ`, which live in a fixed rational rank-3 space.
* This gives `d|R| → ∞`.
* The skew form `Ω = χ − χᵀ` then turns norm growth into a summable function of the height decreases.
  So the frame stays bounded, which is a contradiction.

## 2. TS fires in every four-vanishing frame sequence on the pencil (answer 4)

**End-minor formula** [verified to 10⁻⁴⁹ along runs, both signs of `ρ`]. Put `D = (1 − c)⁻¹`, so that
`χ(v,w) = A(v, Dw)`. Then:
* `D + D* = 1`, and `D*D = d_j := 1/(2 − r_j − r_j⁻¹)` on `W_j`;
* `X₁(z) = A(P₁z, P₁z)/2`.

The first `A`-dual vector of a frame is `Dz₁` (from the first column of `U`), and the last is `D*z₄` (from
the last row). Hence, for the end positions `e = 1, 4`:

`det g_{ê} / det A = 2[d₂ + (d₁ − d₂) X₁(z_e)]`.

Here `sign(d₁ − d₂) = sign ρ`. On roots of small height, `(d₁ − d₂)X₁ → +∞` as `|λ₊(z_e)| → ∞`. So a
large end particle makes the **complementary triple** have positive determinant, and TS fires
(Lemma F(a)).

* **`ρ < −1`:** `X₁(z) ≤ ψ(z)²/(2A(x',x'))`, so the end minors are positive as soon as the end heights are
  small. TS fires at once.
* **`ρ > 1`:** use the lemma "two bounded `u`'s are impossible". Suppose `u_i = λ₊(z_i)` and `u_j` stay
  bounded while the heights tend to 0.
  1. The triangular zero `χ(z_j, z_i) = 0`, written as a trace, together with `X₂ = 1 − X₁`, bounds all
     four conjugates of `E = u_jσu_i − u_iσu_j`. At the first place `E → 0`, and `E` has bounded
     denominator.
  2. So `E = 0` eventually, i.e. **`u_j/u_i ∈ K⁺` exactly**.
  3. Then `χ` is symmetric on the `K⁺`-line they span, so the two roots are `A`-orthogonal.
  4. A frame containing such a pair is impossible (`ρ < −1`) or has uniformly bounded Gram (`ρ > 1`).
     The latter contradicts the invariant `hU⁻¹hᵀ = χ(w*, w*) > 0`.
  5. Hence the second-smallest `|λ₊|` tends to `∞`, so some end particle has `|λ₊| → ∞`.

**Consequence.** With the regime table in MOONSHOT.md §7, **the patched program halts on every `n = 4`
input with `V = 0`, with no cap**. Neither Pair nor ICC is needed for this case.

## 3. Conjecture P is false; how to amend it (answer 5)

**The example** [verified].
* `U = [[1,2,2,−7,3,5],[0,1,2,−9,3,5],[0,0,1,−1,1,5],[0,0,0,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]]`.
* `χ_c = x⁶ − 21x⁵ + 36x⁴ − 368x³ + 36x² − 21x + 1` is irreducible, so `V = 0`, and `ρ ≈ 20.12`.
* The parameter is `x* = (D₀ + Cw)/(Cw − D₀) ≈ 1.1408`, where:
  * `t ∈ (22,23)` is the root of `t³ − 27t² + 129t − 484`;
  * `w = √(t(t−4))`, `D₀ = t² − 25t + 80`, `C = 14 − 22/t`.

**Mechanism.**
* The first three particles have a **rank-one** symmetric Gram (all pairings 2).
* `ψ_{x*}` kills the rational vector `r = e₁ − e₂ + e₃`; checked to `10⁻¹¹⁸`. So `x*` is a threshold of a
  rational vector.
* The three heights then run **subtractive Euclid** (`{a, b, a+b}`), and tend to 0. The three exterior
  heights stay fixed.
* TS fires on the triple from step 0, because a rank-one triple has one positive eigenvalue.

**Amended P (P′).** Restrict to `x` that is **not a threshold of any rational vector**, for example
`[K(x):K] > 2`, which includes `s²`. P′ remains open, and it is equivalent to (C0) at `s²`.
* The pencil experiments (114 instances of `n = 4`) found only pair regimes.
* The example needs a rank-one triple, i.e. a radical of dimension 2. This cannot occur inside a
  nondegenerate rank-4 form.

## 4. Structure of a hypothetical unpatched `|Z| = 4` run in `(2,2)`

Results proved for either sign of `ρ` and any `x` unless noted.
* **Positive-pair barrier.** If `|A(z,w)| < 2` and the heights are bounded, then `P₁z, P₁w` are bounded.
  * The proof uses the skew form `Ω = χ − χᵀ = A(·, J·)` with `J = (I − c)⁻¹(I + c)`.
  * It also uses the area identity `Ω_j(v,w)² = −b_j² det H_j(v,w)` with `b_j = (1 + r_j)/(1 − r_j)`,
    and the fact that `Ω₁, Ω₂` are `K⁺`-conjugates with bounded denominators.
* **No late elliptic pairs.** Eventually every consecutive `|G_{a,a+1}| ≥ 2`, **even in de Sitter**. So
  precedence is total, and moves are plain adjacent swaps.
* **Parabolic drift.** At an `α = 2` move the isotropic difference `δ` has bounded `W₁`-projection, and
  `|λ₊(z)| ≍ 1/|ψ(δ)|`.
* **`max |λ₊| → ∞`**, without Baker. This strengthens Theorem E to both signs.
* **The second-smallest `|λ₊|` tends to `∞`** (§2).
* **Quadratic scale separation.** `limsup R_max / R_min² = ∞`, where `R = 1 + |λ₊|`.
* **The `α`'s on moves actually taken are unbounded.** The proof combines:
  * a triple obstruction: three heights cannot tend to 0 with a bounded internal Gram. This uses the
    Schur complement, fixed moments `bᵀCʲD⁻¹b`, and the companion matrix;
  * bounded-edge transitivity;
  * a fixed matching of pairs, of which first-found can move only one forever.
* **Two blocks and one jump.** The projective limits in state order are `l, …, l, Fl, …, Fl`, where `F`
  is the action of `c_W⁻¹` on the null conic of `W = ker ψ`.
  * The ratios of the `μ`-coordinates are near `1` (same block) or near `q = −μ⁻¹` (across blocks).
  * Cross-block pairings are `≍ |λ₊(z_i) λ₊(z_j)|`.
* **Moves between separated directions.** On a projectively separated move, `α ≍ R_mR_p` and
  `h_p ≪ h_m / (R_m R_p)`. If `R_m ≥ R_p^δ` infinitely often, this gives **beyond-Dirichlet**
  `h_p ≤ R_p^{−1−δ}`.
* **Pencil instability.** The four-vanishing path cannot persist on a nondegenerate parameter interval,
  for either sign. This extends Corollary E5.

## 5. Diophantine statements at `s²`

* **Directional (P2).** `|ψ(z)| ≥ ‖z‖^{−η}(1 + |λ₊(z)|)^{−3}` for all but finitely many roots. This
  comes from Schmidt applied to the four field embeddings, with the exceptional subspaces removed
  carefully.
  * This gives exponent `1 + o(1)` where `|λ₊(z)| ≤ ‖z‖^{1/3}`, but only `3 + η` where
    `|λ₊| ≍ ‖z‖`.
* **Window estimate.** For a fixed rational covector `ℓ`, if `|ℓ(z)| ≤ R^κ` with `κ < 1`, then
  `|ψ(z)| ≥ R^{−3κ−ε}` for all but finitely many roots.

## 6. Identities worth keeping

* `χ(v,w) = A(v, Dw)` with `D = (1 − c)⁻¹`, `D + D* = 1`, and `D*D|_{W_j} = 1/(2 − t_j)`.
* `Ω = χ − χᵀ = A(·, J·)` with `J = (I − c)⁻¹(I + c) = 2D − 1`, `J* = −J`, and
  `J²|_{W_j} = b_j²`.
* `k_ψ := ψU⁻¹ψᵀ = (2 − ρ − ρ⁻¹)A(x',x')/2 > 0` (the sign rule), and it is invariant along runs.
* In eigen-coordinates `(u, b, v, d)` = (`λ₊`, `λ₋`, `μ`, `μ⁻¹`):
  `χ(z', z) = a₁u'b + a₂b'u + a₃v'd + a₄d'v`, with `a₄/a₃ = −1/μ`.

## 7. Updated status (`n = 4`, `V = 0`, at `s²`)

* **(C1) patched program: closed.** Every regime is impossible or caught, by:
  * Thm 2.1, Theorem B, Lemma A and Theorem C;
  * `Z = ∅` (§1);
  * `(1,3)` by TS at step 0;
  * `(2,2)` with `|Z| = 4` by TS (§2).

  So the entry cap is **not needed** for `n = 4`. This still needs one careful line-by-line check of the
  §2 proof.
* **(C0) unpatched program.** Everything is closed except **`|Z| = 4` in `(2,2)` and `(1,3)`**, which is
  constrained by §4.
* **`n ≥ 6`:** largely open. The tangent `(2,1)` case and general `|Z| ≥ 4` remain, and P is false
  without the threshold restriction.
