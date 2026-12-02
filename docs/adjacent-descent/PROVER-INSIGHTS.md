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

---

# Round 2 (2026-11-28): `prover-logs/prover-logs-2.txt`

**Prompt:** `PROVER-PROMPT-LOOPING.md`. The file has two answers. **Neither reaches the goal** of a
complete rule set for every input. Both add real pieces.

## R2.1 A new sound rule: subsystem return [read; the soundness proof checks out]

**Rule.** Monitor sets `S` of particles: all pairs, all triples, and the full set.
* A **history** of `S` restarts whenever a particle of `S` is moved with a pivot outside `S`.
* Within one history, **fire** if an earlier tuple `B` and the current tuple `B'` (in a fixed label
  order) satisfy `H_{B'} = H_B` (labelled `A`-Grams) and `h_{B'} = q·h_B` with `0 < q < 1`.

**Soundness.**
* Within a history the lattice spanned by `S` is unchanged. The map `T: b_i ↦ b'_i` preserves `A`,
  maps the root subsystem `Φ_B = ±W_B·{b_i}` into itself, and satisfies `ψ∘T = qψ`.
* So `Tᵐ b₁` are infinitely many real roots with positive heights `≤ ψ(b₁)`.
* A run that ends obtuse has finite windows: positive-height roots are nonnegative combinations of
  the final simples, which have `ψ > 0`. So that run can never fire the rule.
* The proof works for `V ≠ 0`, and it does not need the segment between the two tuples to replay.

**Cost.** `O(n³)` keys per step, `O(log t)` comparisons each, exact arithmetic in `Q(ρ, s²)`. Memory
grows with the history.

**Coverage.** Every regime in which a monitored subsystem returns projectively, with the same Gram and
a strictly scaled height row. Expected to include:
* pair regimes;
* the periodic tangent evaders of COMPLETENESS §22/§24. Their Gram is periodic and the heights scale
  each period; **to be checked numerically**.

## R2.2 Tangency is impossible for `V = 0`, in any degree [verified by hand]

For any rational subspace `M` on which `A` is nondegenerate, `Q*_M(ψ|_M) ≠ 0` at `s²` when `V = 0`.

*Proof.*
1. `gcd(d, n+1) = 1`, so `[K(s²):K] = n + 1 ≥ 3`. Hence all three coefficients of the tangency
   quadratic vanish, in particular `l₊H⁻¹l₋ᵀ = 0`, where `l± = λ±B` and `H = BᵀAB`.
2. Galois conjugation gives `(λ_iB)H⁻¹(λ_{i*}B)ᵀ = 0` for every reciprocal pair `(r_i, r_i⁻¹)`.
3. `c`-invariance gives `A = Σ_i b_i λ_iᵀλ_{i*}`, so `H = Σ_i b_i (λ_iB)ᵀ(λ_{i*}B)`.
4. Then `tr(H⁻¹H) = 0` by step 2. But it equals `dim M > 0`. ∎

**Consequences.**
* This removes the "tangent `(2,1)` case needs `[Q(ρ):Q] ≥ 6`" gap. **For `V = 0`, `|Z| = 3` with a
  `(2,1)` lattice is now impossible in every rank** (transversal by Theorem B, tangent by this).
* It also kills the tangency coincidence of COMPLETENESS Lemma 14.1 (a bounded `Z`-Gram forces
  tangency) whenever `A|_M` is nondegenerate and `V = 0`.

## R2.3 A bounded full Gram is impossible on any infinite run, any `V` [read]

* At a repeated full Gram `G`, the state is `B_G P_t`, where `P_t` preserves `U` and commutes with `c`.
  So `λ₊P_t = a_tλ₊` and `λ₋P_t = a_t⁻¹λ₋`, using the pairing with matrix `U⁻¹`, which works even if
  `A` is degenerate.
* Bounded heights bound `a_t^{±1}`. Each transition translates `log|a_t|` by an element of a finite
  list.
* Convergence of the total height then forces finitely many height rows, contradicting strict
  descent.

## R2.4 A full-itinerary replay rule [sound, but not needed]

* At a full Gram repeat with positive scaling `a`, fire if every recorded linear guard keeps its sign
  under the replay scaling. This is an exact finite test.
* It is sound, but R2.3 shows a fixed full-Gram itinerary cannot repeat forever, so it is not a route
  to completeness.

## R2.5 Remaining obstructions, as the prover states them

* `V = 0`: an indefinite `Z`-lattice with `p ≥ 2` and an unbounded `Z`-Gram, with Pair, TS and ICC
  silent. There is no way yet to force a projective return or another finite witness.
* `V ≠ 0`:
  * tangency supported on the beacon-visible part of a blind block;
  * blocks with a bounded internal Gram but unbounded **external** pairings;
  * a rule-silent `Z = ∅` run.

---

# Round 3 (2026-11-28): Fable subagent, `fable/REPORT.md`

**Prompt:** `PROVER-PROMPT-LOOPING.md`. The goal is not reached. I checked the main proofs, as marked.

* **Lemma P + Theorem C⁺** [read; correct as far as I can see]. `Aut(Zⁿ,χ)` maps the beacon pencil to
  itself for **every** `V`, so `λ₊X = κλ₊` and `λ₋X = κ⁻¹λ₋`. Hence a first-found run whose χ-Gram
  takes finitely many values is finite, for every `n`, `V`, `Z` and pencil parameter.
  * The old Theorem C needed `V = 0` and `Z = ∅` only for convenience.
  * **Corollary:** `Z = ∅` is closed by Pair + ICC for every `n` and every `V`. COMPLETENESS
    Thm 20.1 steps 1–3, which bound the Gram, were re-checked and do not use `V`.
* **Rule EIG** [checked; sound]. Fire if, for a state subset `S`, the height row `ψ_S` is a left
  eigen-covector of `c_S = −U_S⁻¹U_Sᵀ` for a real eigenvalue `ν > 0`, `ν ≠ 1`.
  * *Soundness.* In a YES run, `c_S` is the Coxeter matrix `Φ` of an acyclic `Q_S`. Serre duality gives
    `A(y, P_i) = y_i(1 − ν⁻¹)` and `A(y, I_i) = y_i(1 − ν)`, which have opposite signs. But `P_i` and
    `I_i` are positive roots, with `ψ > 0` on both.
  * *Exact test, no eigen-solver needed:* `ψ_S·c_S = νψ_S` with `ν > 0`, `ν ≠ 1`.
  * *Cost:* `O(n³)` per step for triples.
  * It fires at **step 0 on both periodic evaders** of Pair + TS + ICC: their `ψ` is exactly an
    eigen-covector of the block.
* **Rule COX3** (a triple with `A_S` indefinite and nondegenerate and `tr c_S + 1 ≤ −2`) is sound, but
  **it is subsumed by TS**. `det A_S = χ_{c_S}(1) = 2(2 − t)`, so `t ≤ −2` gives `det A_S > 0`. An
  indefinite `3×3` matrix with positive determinant has signature `(1,2)`, so TS fires.
* **TS for larger subsets** (any `k ≥ 3`, at most one positive eigenvalue) is sound by the same
  Perron–Frobenius argument.
* **Theorem E3** [read]. If `|Z| = 3` and the `Z`-Gram is bounded, one of R3, TS or EIG fires, for every
  `V` and every `ψ`. This is Lemma A with its field step replaced by EIG.
* **`|Z| = 2`:** Pair fires with `D = 0` exactly, for every `V`.

**Combined regime table** (rounds 1–3) for the patched rules Pair + TS + ICC + EIG + R3:

| regime | status |
|---|---|
| `Z = ∅` | closed, any `n`, any `V` (C⁺ + Thm 20.1) |
| `|Z| = 2` | closed, any `V` (Pair) |
| `|Z| ≥ 3`, semidefinite | R3 (any `V`). Impossible for `V = 0` |
| `|Z| ≥ 3`, `p ≤ 1` | TS |
| `|Z| = 3`, `(2,1)`, bounded `Z`-Gram | closed, any `V` (TS / EIG) |
| `|Z| = 3`, `(2,1)`, unbounded, `V = 0` | closed: transversal by Thm B, tangent by the round-2 trace identity, which Fable did not know about |
| `|Z| = 3`, `(2,1)`, unbounded, `V ≠ 0` | **open** |
| `n = 4`, `V = 0`, `|Z| = 4` | closed (TS, RANK4.md) |
| `|Z| ≥ 4`, `p ≥ 2`, unbounded | **open** for `n ≥ 5`, and for `n = 4` with `V ≠ 0` |
| `|Z| ≥ 4`, `p ≥ 2`, bounded | EIG when `ψ_M` is a single eigen-covector with `ν > 0`. **Open:** mixtures of several real eigenvalues, a negative `ν`, or a non-semisimple `−1`-eigenspace |

**Note on the applied patch.** The patch in `adj.sage` has Pair + TS + ICC + cap. EIG and R3 are not in
it.
* EIG matters only when `V ≠ 0`. For `V = 0` at `s²`, the eigen coincidence cannot occur on a block.
* R3 matters for semidefinite blind blocks. In practice TS or ICC already catch these, as for U8.

---

# Round 4 (2026-11-28): `prover-logs/prover-logs-3.txt`

There are three answers; the second appears twice, as raw HTML and as plain text. The goal is still not
reached, but the open region shrank again.

## R4.1 Euler-inverse rule `J` [checked; sound]. **The key new tool.**

For a subset `S` of the state, in state order, let `E_S` be its (upper unitriangular) χ-Gram and `h_S` its
height row. **Fire if `J(S) := h_S E_S⁻¹ h_Sᵀ ≤ 0`.**
* **What it extends.** For a pair, `J` is exactly the Pair expression `D`. For the full state,
  `J = hU⁻¹hᵀ = χ(w*, w*) > 0`, our invariant, so it never fires there.
* **Soundness.** `J` depends only on the span `M`, the restricted Euler form and `ψ|_M`, since
  `(PEPᵀ, hPᵀ)` gives the same value.
  * In a YES run, use the simples of the wide subcategory, in topological order. There
    `E = I − N` with `N ≥ 0` strictly upper triangular, and the heights `d` are positive.
  * So `J = d(I + N + N² + ⋯)dᵀ ≥ Σ d_i² > 0`.
* **Coverage.** If `Z ≠ ∅` and the internal `Z`-Gram is bounded **along some subsequence**, the rule
  fires, for any `V` and regardless of the external pairings.
  * `J(Z)` is a constant once the span is fixed. Along the subsequence `E_Z⁻¹` is bounded and
    `h_Z → 0`, so the constant is exactly 0.
  * It suffices to test prefixes of the particles sorted by height: `Z` is eventually such a prefix.
* **Cost.** `O(n³)` per step, with no history to store.
* **Evaders.** It fires on the second evader of §8.5: `J = 5(a² − 4a + 1) = 0` with `a = 2 − √3`.

**Consequence.** A run on which every rule stays silent must have `Z = ∅`, or have **internal
`Z`-Gram entries tending to `∞`**.
* `Z = ∅` is closed for every `V` by Pair + ICC (round 3, Theorem C⁺).
* This subsumes O3 of round 3 (bounded mixtures) and the EIG regime.

## R4.2 Contracting-return rule [read; sound]

* **Rule.** Monitor sets `S` with histories, keyed by their Euler Gram. At a return, `T: b_i ↦ b'_i`.
  Fire if `ℓ = ψ|_M` satisfies `ℓTᵏ → 0`, i.e. the minimal polynomial of `T` on `ℓ` has all its roots
  inside the unit disk.
* **Soundness.** `Tᵏb₁` are roots with heights tending to 0. In a YES run, root heights are bounded
  below by the smallest simple height.
* **Coverage.** It fires on any shrinking block with bounded internal Gram whose Coxeter operator is
  cyclic. That includes every `(2,1)` triple.
* It is weaker than `J`, which needs no history and no cyclicity.

## R4.3 Phase rule for a recurring full Gram [read]

* **Rule.** Store `b = max|λ₊(γ_i)|` at each occurrence of a full ordered Gram. Fire if
  `u = b/b' ∈ (1, ρ]` and `uⁿ ∉ {1, ρ, …, ρⁿ}`.
* **Soundness.** `c` inverts exactly `n` positive roots in a YES run. The threshold multiset modulo `ρ²`
  then forces `|k|ⁿ ∈ ρ^Z`.
* It is sound, but redundant: round 3 shows a bounded full Gram never occurs on an infinite run.

## R4.4 `ρ < −1` means NO [checked; this was already known]

On a YES run, `c` changes the sign of exactly `n` roots. If `ρ < −1`, the signs of `ψ(cʲr)` alternate
forever, which gives infinitely many such roots.
* This also follows from TERMINATION Prop. 1.2: Case A forces `ρ > 1`.
* So **every input with `ρ < 0` can be answered NO immediately.** That covers about 35% of the `(2,2)`
  inputs. Our earlier `(2,2)⁻` analysis (Theorem E, the `H²` picture) concerned inputs that are NO
  outright.
* The program does not use this yet. It asserts only that the eigenvalue is real and dominant.

## R4.5 The tangent case for `V = 0`, a second proof [read]

* Expand `Ω = U − Uᵀ` in wedges of eigen-covectors. Only reciprocal pairs occur.
* Galois conjugation of `λ₊|_M ∧ λ₋|_M = 0` then gives `Ω|_M = 0`, so the subset's Euler Gram would be
  the identity. That contradicts the signature `(2,1)`.
* This is an independent proof of round 2's result.

## Status after round 4

Rules: Pair, TS, ICC, `J` (with EIG, R3 and the contracting return subsumed or optional), plus "`ρ < 0` ⇒ NO".

| regime | status |
|---|---|
| `Z = ∅` | closed, any `V` (Pair + ICC, Theorem C⁺) |
| `Z ≠ ∅` with internal `Z`-Gram bounded along a subsequence | closed, any `V` (`J`) |
| `Z ≠ ∅` with internal `Z`-Gram `→ ∞`, `p(M) ≤ 1` | TS |
| `|Z| = 3`, `(2,1)`, escaping Gram, `V = 0` | closed: transversal by Thm B; tangent impossible by the trace / wedge identity |
| `n = 4`, `V = 0` | closed (RANK4.md) |
| **`Z ≠ ∅` with internal `Z`-Gram `→ ∞`, `p ≥ 2`, and either `V ≠ 0` (`|Z| ≥ 3`) or `|Z| ≥ 4` (`n ≥ 5`, or `n = 4` with `V ≠ 0`)** | **the only open case** |

---

# Round 5 (2026-11-28): `prover-logs/prover-logs-4.txt`

Input: `PROVER-PROMPT-LOOPING.md` (single goal: complete structural rules for every input). **Goal
reached**: together with round 6, the open regime (★) is closed and every infinite run is caught by cheap
structural rules, for every `n`, `U` and `V`, with no cap.

## R5.1 Path-shadow rule [checked by hand line by line; numerically sound]. **Closes (★).**

For a height-sorted prefix `S` of size `k ≥ 2`, in state order, put `E = E_S`, `P = E⁻¹`, `h = h_S` and
`b = k − tr(PEᵀ) = k + tr(c_S)`, an integer.
* **Rule.** Fire if `b < 0`. Otherwise put `m = ⌊√b⌋`, `w = m(1 + m)^{k−2}` and fire if
  `Σ_{i<j}(w − P_ij)h_i h_j < 0`.
* **Soundness.** In the obtuse shadow `E = C(I − N)Cᵀ` with `C` nonnegative integral invertible (rows are
  dimension vectors in the wide simples, positive because of positive height) and `h = Cd`, `d > 0`.
  * `E⁻¹Eᵀ` is similar to `P₀(I − N)ᵀ` with `P₀ = (I − N)⁻¹`, so `b = tr(P₀Nᵀ) ≥ Σ N_ij²` and each
    `N_ij ≤ m`.
  * Path count: `(P₀)_ij ≤ Σ_ℓ C(k−2, ℓ−1) m^ℓ = w`.
  * A nonzero monomial of `det C` gives a permutation `π` with `d_{π(i)} ≤ h_i`.
  * So `J = dᵀP₀d ≤ Σd² + wΣd_id_j ≤ Σh² + wΣh_ih_j`, while `J = Σh² + Σ P_ij h_i h_j` in state order.
* **Coverage.** Eventually `Z` is a height-sorted prefix with a fixed lattice, so `J(Z)` and `b(Z)` are
  constant. If `J(Z) ≤ 0`, rule J fires; if `b(Z) < 0`, this rule fires; otherwise the right side
  `Σh² + wΣhh → 0` while `J(Z) > 0` is fixed, so the rule fires. **No bound on any growing pairing is
  needed**, so escaping and bounded `Z`-Grams are handled alike, for any `V`. The `Z`-part of the proof
  never uses the beacon.
* **Cost.** `O(n⁴)` per step, no history.
* The answer also re-derives `Z = ∅` (Pair + ICC ⇒ bounded full Gram ⇒ contradiction by reciprocal
  scaling) in detail; it agrees with round 3.
* **Data** (`v0/pathshadow_check.py`): silent on all 317 YES runs; fires on U8 at step 61 (`k = 7`,
  `b = 4`, `w = 486`). On D and E it stays silent (there `J(Z) = 0`, and J fires at step 0).

---

# Round 6 (2026-11-28): `prover-logs/prover-logs-5.txt`

Input: the old `PROVER-PROMPT-LOOPING.md`. An **independent rediscovery** of the round-5 idea (invariant
`J(Z)` against vanishing heights, controlled by the Coxeter trace), with a different bound, plus a cheaper
replacement for ICC.

## R6.1 Inverse-Euler quotient rule [checked by hand; numerically sound]

For a height-sorted prefix `S` of size `r`, in state order: `F = 2r + tr c_E` (so `F = r + b`), `J` as
before, `H = Σ h_i²`.
* **Rule.** Fire if `J ≤ 0` or `F < r`; for `r ≥ 2` also if `(r − 1)^{r−1} J² > F^{r−1} H²`.
* **Soundness.** In the shadow simple basis `‖I − N‖_F² = r + Σ N_ij² ≤ F`. Since `det(I − N) = 1`, the
  largest singular value of `P₀` is the product of the `r − 1` largest singular values of `I − N`, so by
  AM–GM `‖P₀‖₂² ≤ (F/(r − 1))^{r−1}`. With the same matching, `Σd² ≤ H`, so
  `J = dᵀP₀d ≤ ‖P₀‖₂ H`.
* **Coverage.** As for R5.1: `J(Z)`, `F(Z)` constant, `H → 0`.
* **Compared with R5.1.** Neither dominates. The quotient bound `≤ e^{(b+1)/2}·H` stays bounded in `r` for
  fixed `b`, so it is much tighter when heights are comparable; R5.1 is tighter when heights are spread
  over many scales, as Pair silence tends to force. Both are in the patch.

## R6.2 Flip rule, replacing ICC [checked by hand; numerically sound]

* **Rule.** At the selected move, if it is a flip `m' = αp − m` with `α ≥ 2`, put `u = 2m − αp`. Fire if
  some other state vector `k` has `A(p,k) ≤ −2` and `A(u, p + k) > 0`. Cost `O(n)` per step (ICC is
  `O(n⁵)`).
* **Soundness, self-contained.** `u` and `p + k` have nonpositive square and positive height, and each
  lies in the span of a state pair whose shadow simple Gram is `[[2, −b], [−b, 2]]`, `b ≥ 2`; there they
  lie in the positive cone between the null rays. The null rays are limits of positive real roots of that
  rank-two system, and every Weyl word negates only finitely many positive roots, so every Weyl translate
  of `u` and of `p + k` has nonnegative simple coordinates. For two integral vectors with this property,
  reflecting one at simples with positive pairing lowers its coordinate sum until all its simple
  pairings are `≤ 0`, which gives `A ≤ 0`. **No appeal to Dyer's imaginary-cone theorem**: only Kac
  sign-coherence and finiteness of inversion sets, both already in Lean.
* **`Z = ∅` with Pair + flip only.** At a flip with `α ≥ 2`, either `A(p,k) ≥ −1` and
  `A(m',k) ≥ −2C`, or silence gives `A(u,k) ≤ 0` (as `A(u,p) = 0`), so `A(m',k) ≥ A(m,k)`. For `α = 1`,
  `A(m',k) ≥ A(p,k) − C` with `L_p = 2L_m`, a strictly higher limit sum. Descending induction bounds the
  full Gram, and reciprocal scaling gives the contradiction. The answer gives a cleaner ending: `log|a|`
  approaches a finite set with increments in a finite set, so it is eventually finite-valued.
* **Data** (`v0/quotient_check.py`): all rules silent on 317 YES runs. D: J-clause step 0, flip step 4.
  E: J-clause step 4, flip step 6. U8: flip step 8, J-clause step 14, path shadow step 61. The main
  quotient clause never fires on known loops, as expected (`J(Z) = 0` there).

## Status after round 6

**Every infinite run is caught.** A minimal complete rule set is Pair + the quotient rule (with its
`J ≤ 0` and `F < r` clauses) on prefixes + the flip rule; equally Pair + ICC + J + path shadow.

| regime | closed by |
|---|---|
| `Z = ∅` | Pair + ICC (round 3), or Pair + flip (R6.2) |
| `Z ≠ ∅`, any Gram behaviour, any `V` | J, path shadow (R5.1), quotient (R6.1) |

The patched `adj.sage` (2026-11-28) has Pair, TS, ICC, J, path shadow and quotient on prefixes and triples,
the flip rule at each move, and "`ρ < 0` ⇒ NO". The entry cap stays as a sound backstop; halting no
longer depends on it. **Open:** a worst-case step bound (`PROVER-PROMPT-STEPBOUND.md`), a Lean
formalization, and a Sage run of the patched file (Sage is not installed here).

---

# Round 7 (2026-11-28): `prover-logs/prover-logs-6.txt`

Input: `PROVER-PROMPT-STEPBOUND.md`. Two answers with the same scheme. **An explicit worst-case bound
`T(n, M)` for the cap-free program, YES and NO runs alike, but of tower type**: the target
`f(n)·M^{g(n)}` is not reached. [read: I followed both proofs and found no gap.]

## R7.1 Effective compact case
* With all heights `≥ l`: Pair bounds positive pairings by `⌈2H/l⌉`; additive bins of width `l/4` make
  every move inside a constant-bin stretch a flip; Pair + Flip bound the Gram by induction on bin sums.
* **Block estimate** (the effective form of "a bounded full Gram is impossible"): pigeonhole on (ordered
  Euler Gram, particle order) gives a return `P` with `PEPᵀ = E`. It acts on the beacon plane by `a`,
  `a⁻¹`, `a ≠ 1`, so the block loses at least `ηl` of total height. `η` comes from a finite enumeration,
  or, integrally, from `q̃(P)h = 0` with `|q̃(1)| ≥ 1` (factors `X − 1` removed from the characteristic
  polynomial). No Baker-type bound is needed.

## R7.2 Recursion on order statistics
* Split at the first time `h_[j+1] < l/3`. After it, the bottom `n − j` particles have a fixed lattice
  (no large pivots), so their `J`, `b` are frozen, and Quotient silence gives a floor for their largest
  height, made explicit by enumerating all entry bases in the box `[−Y, Y]`, `Y = F^a(X)`.
* This replaces "how fast do the vanishing heights decay": one only needs the floor at the first
  crossing, not a decay rate.

## R7.3 Where it blows up
Coordinate propagation through the cubic `F`, pigeonhole over Gram matrices (block length
`n!(2D + 1)^{n(n−1)/2}`), and floors from box enumeration (Liouville-small in `Y`). The prompt now lists
these as the targets (§4b) and states the domain (inputs with a defined beacon).

---

# Round 8 (2026-11-28): `prover-logs/prover-logs-7.txt` (two answers)

Input: `PROVER-PROMPT-STEPBOUND.md` after round 7. Both answers add **one size-calibrated orientation rule**
and prove `T(n, M) = (nM)^{O(n⁸)}` for all runs of the augmented program. [read: correct.] **But the rule is
the entry cap in disguise**, and the capped program already has a bound of the same class
(`(2E + 1)^{n²}`, since states never repeat), so this says nothing about the structural rules. The prompt now
excludes such rules (§4c and the task statement).

## R8.1 The rule and the integer potential
* `θ` = `ψ` rescaled to algebraic-integer entries in `Q(ρ, s²)`; `r = round(Qθ)` with `Q ≈ E·(nEW)^D`,
  `E` the YES entry bound, `D = n(n+1)`.
* Answer 1 fires if `r(p)·r(2m − αp) ≤ 0`; answer 2 fires unless `r > 0` on all particles, on the signed
  replacement `v` and on `m − v`.
* Soundness: in a YES run all these vectors have entries `≤ 2E` and positive `θ`, and the Liouville norm
  bound makes `r` agree in sign.
* Rate: `r(m)² − r(m − αp)² = α r(p) r(2m − αp)`, or directly `Σ r(γ_i)` drops by `r(m − v) ≥ 1`. So at most
  `Σ|r(e_i)| ≈ nQW` moves.

## R8.2 Lemma: one group of small simple heights (answer 2)
In the terminal simple basis of a YES run, `d_j = t₁v_{1j} + t₂v_{2j}` with eigenrows `v₁, v₂` of bounded
algebraic complexity. Two independent small columns would force every height to be small, contradicting
the floor from `J` of the full set. So small simple heights form one group with ratios `≥ W^{−n}`, and `J`
of that group's span floors it. This gives a YES entry bound with exponents polynomial in `n`
independently of CAP.md, though with a worse exponent (roughly `M^{O(n¹⁰)}` by my count).

## Takeaway
All-runs bounds via a calibrated rule are governed by the YES-side margin (how small `ψ` is on YES-run
vectors relative to their size), and the Liouville margin gives `(nM)^{O(n⁸)}` at best. The open question
remains a rate for the structural rules themselves (§4b's three blow-ups).

---

# Round 9 (2026-11-28): `prover-logs/prover-logs-8.txt`

Input: `PROVER-PROMPT-UG.md`. **Conjecture UG proved with a polynomial `c(r)`**, for every rank and signature
[checked by hand: the strategy, the witness bound, the charging scalar and the count; the closed-form
affine macro is specified but not implemented or audited].

* **Bound.** `U_r(X) ≤ c(r)(1 + max(0, X))`, `c(r) = (r+1)(r² + 122)[1 + 10M(1 + ln M)(r+1)^{10}]`,
  `M = 10!·3^{10}`. (For `X < 0` the start is already a T-position.)
* **Strategy (phases).** Start with `P = ∅`. Fire the least positive node `i` and add it to `P`. If `A_P` is
  not PSD, end the phase. Otherwise play the component of `i` in `P` until it has no positive position:
  single firings on a finite component (reduced word, at most `|Φ⁺|`), one closed-form macro on an affine
  component. T-positions take precedence.
* **Charging.** A reset phase contains a minimal non-PSD subset `K`. It is connected and hyperbolic, so
  `|K| ≤ 10` (classification of hyperbolic diagrams), and every node of `K` fired in the phase. `K` has an
  integral `v`, `1 ≤ v ≤ M`, `−A_K v ≥ 1` (LP vertex + Cramer, after truncating weights at 3).
  `L = Σ_K v_i p_i` never decreases, and grows by at least the fired value on `K`.
* **Count.** Over a phase with all of `K` firing: `L_start ≤ M·D`, `L_end ≥ −M·D` (first and last firings),
  `D < 2^X`. So `|L|` moves geometrically, by `1 + 1/M`, inside `[1, M·2^X]`, giving at most
  `10M(1 + ln M)(X + 1)` phases per `K`. Multiply by `(r+1)^{10}` witnesses and the phase cost.
* **No geometry is used.** No signature restriction and no phase theorem for the straight line are needed.
  The two-sided estimate is what handles the cases that were open.

**Consequence.** With Theorem `accelr` (Lean), the writeup's SELECT and Lemmas `heights`/`caps`, the decision
procedure is polynomial in `n` and `log β` on the wild branch. The finite-type branch (`FiniteSearch`) is
still exponential in `n`. Precise pseudocode with the caps: `docs/STOPPING-CONDITION.md`.

---

# Round 10 (2026-11-28): `prover-logs/prover-logs-9.txt` (two answers)

Input: `PROVER-PROMPT-UG-ELEMENTARY.md`. **Both classification inputs of round 9 removed** [checked by hand,
every step]. Answer 2 is the cleaner one; answer 1 has the same ideas with a cruder size bound (6144).

## R10.1 Every minimal non-PSD set has at most 16 nodes (no diagram classification)
Tools: (1) a nonnegative test vector with negative form certifies non-PSD even with edges missing;
(2) a subgraph with a strictly positive null vector plus one adjacent vertex is non-PSD (`2ε² − 2bε < 0`);
(3) a connected graph with `u > 0`, `Au ≥ 0` is PSD. The one negative test tree is the tripod with arms
`1, 2, 6` (linear values to 0 past the tips; centre value `−1 + 1/2 + 1/3 + 1/7 < 0`), on 10 vertices.
* Weight `≥ 3`: a pair. Weight 2: the pair `(1,1)` is null, so a third vertex finishes.
* Shortest cycle (induced, all-ones null): length `≤ 8` plus one vertex (`≤ 9`), else the tripod.
* Trees: degree `≥ 4` gives the null star `(2;1,1,1,1)` plus one vertex (`≤ 6`). One degree-3 vertex: arms
  `≤ 5` (`≤ 16` vertices), or the tripod, or arms `(1,1,c)` which are PSD. Two degree-3 vertices at distance
  `d`: the null `D̃` tree on `d + 5` vertices plus one vertex (`d ≤ 9`), else the tripod.
* Integral charging vectors: `M = 16!·3^16` (LP vertex + Cramer after truncation at weight 3).

## R10.2 Positive definite plays have at most `C(s+3, 3)` firings (no root systems)
`S = {v ∈ Z^s_{≥0} : ⟨v,v⟩ = 2}`. Every integral norm-2 vector is in `S` or `−S` (positive and negative parts
would each have norm `≥ 2` and pair `≤ 0`). Distinct `v, w ∈ S` have `⟨v,w⟩ ∈ {−1, 0, 1}`. The cubics
`F_v(x) = ⟨v,x⟩(⟨v,x⟩−1)(⟨v,x⟩+1)` satisfy `F_v(w) = 6δ_vw` on `S`, so `|S| ≤ C(s+3,3)`. Firing `i` maps
`p ↦ p∘s_i`; `s_i` permutes `S \ {e_i}` and sends `e_i ↦ −e_i`, so `#{v ∈ S : p(v) > 0}` drops by exactly 1.

## R10.3 Result
`c(r) = (C(r+1)^{16} + 1)·r(1 + C(r+3,3))`, `C = 6 + 2(M+1)(ln M + 1)`, `M = 16!·3^16`, i.e. `O(r^20)`, with
no classification of finite, affine or hyperbolic diagrams. This is the version to formalize in Lean.

---

# Round 11 (2026-11-28): `prover-logs/prover-logs-10.txt` (two answers, partial)

Input: `PROVER-PROMPT-FINITE-AFFINE.md` (v1). [checked the counterexamples by hand]

## R11.1 Positive results
* **Sound rejections:** NO if `A = U + Uᵀ` is not PSD or has corank `> 1` (a YES input in this branch has a
  connected Dynkin/affine acyclic representative; corank `≤ 1` by Perron–Frobenius).
* **The good-order transfer works in every type:** a rotation replaces the basis by
  `s_{v_1}v_2, …, s_{v_1}v_n, v_1` (`s_{v_1}v_i = v_i − U_{1i}v_1`), which preserves roots, generation and the
  Euler form in the new order. No wildness is needed.
* **Polynomial descent, no acceleration, no classification.** Definite case: `ψ(x) = Σ N^{i−1}x_i` with `N`
  above twice a coordinate bound of norm-2 vectors; at most `2n·C(n+3,3)` moves. Corank 1: with radical `d`
  and a coordinate `j` (`d_j ≠ 0`), a height that is essentially `M·x_j` plus a lexicographic correction; at most
  `O(n⁴)` moves (the slab contains at most `6·C(n+2,3)` norm-2 vectors). Never stuck; on a YES input, with the
  right sign, the terminal basis is a simple system.

## R11.2 Two certificate obstructions (rank 3)
1. **(C1) can fail for the chamber reached.** Path `1→2→3`, topological order, simple system
   `s_{e_2}(e_1, e_2, e_3) = (e_1+e_2, −e_2, e_2+e_3)`: `χ(x,z) = −1`, `χ(z,x) = 1`, so no order makes the Euler
   Gram triangular. No `m, g` rescue it, so "try more Coxeter powers" fails.
2. **(C3) can be impossible at the order.** Same path, reverse order `(3,2,1)`: `U_12 = U_23 = +1`, so StOk would
   need `ε_2 = −` and `ε_2 = +`. This order satisfies all the stated guarantees of the good-order procedure.

**Diagnosis:** in the wild branch, the order is fixed by Select's `λ₊` sign test (StOk-compatible), and the
chamber by the axis functionals `sλ₊ + s⁻¹λ₋`, whose chambers are slice chambers and hence Euler-adapted
(Theorem M). The finite/affine branch needs analogues of both. Fallback in both answers: an exponential BFS
over quivers with `|b_ij| ≤ 2`. Prompt v2 states both barriers.

---

# Round 12 (2026-11-28): `prover-logs/prover-logs-11.txt` (two answers)

Input: `PROVER-PROMPT-FINITE-AFFINE.md` v2. **Both give polynomial-time algorithms for the finite/affine branch with
explicit mutation sequences as certificates.** Answer 1 is classification-free and Lean-friendly [main argument
checked by hand]; answer 2 uses cluster categories and Caldero–Keller connectivity (heavier).

## R12.1 Answer 1: the one-vertex extension algorithm
* **Companion facts** (Seven, *Cluster algebras and symmetric matrices*, Thms 1.3–1.4): along the mutation class
  of an acyclic quiver, the Gram matrix of the `c`-vectors in the initial symmetric form is a companion
  (`|S_ij| = |b_ij|`) and is **admissible** (on every chordless cycle, an odd number of positive `S`-entries iff
  the cycle is oriented). Admissible companions are unique up to simultaneous sign changes (the edge ratio is a
  coboundary). Mutation acts by partial reflections. Restricted to a vertex set `I`, mutations inside `I` change
  the companion on `I` by unimodular congruence. In our setting the first fact is close to Theorem P plus the
  seed-order Gram identity (`Prop seedorder`), both in Lean.
* **Source game.** `H` acyclic with positive definite Cartan matrix (so a forest), a distinguished vertex `v`
  with row `z_i = b_vi`. Repeatedly pick a positive `i` whose strict ancestors all have `z = 0`; mutate those
  ancestors (sources, no change to `z`), then `i`. This is exactly the numbers game on the Cartan matrix of `H`
  (`z'_k = −z_k`, `z'_j = z_j + |b_kj| z_k`), so it has at most `2·C(n+3,3)` positive firings (Fact 5). It finishes
  when `v` is a sink.
* **Blocking analysis.** If blocked, each positive `p` gives a chordless **non-oriented** cycle (`v`, a path in
  `H` from the last nonzero ancestor to `p`). In a PSD admissible companion such a cycle supports a radical
  vector (sign the vertices so the cycle pairings are negative; the form is `2ℓ − 2Σ|b| ≤ 0`). So blocking is
  impossible in definite type, and in corank 1 there is exactly one positive `p`.
* **Pivot.** Distinguish `p` instead (`J` = the rest is a forest, `v` is a sink in it, and the companion on `J`
  is positive definite). The explicit companion `D` (Cartan on `J`, `D_pi = b_pi`) is admissible, hence true by
  uniqueness, and keeps this exact form during the game. A block would give a non-oriented chordless cycle with
  a negative sign product, contradicting admissibility. So the second game finishes.
* **Algorithm.** For each `v`: make the deletion acyclic by inserting vertices one at a time (each insertion a
  source game, which never blocks since the restricted companion is positive definite); then insert `v`, with at
  most one pivot. Guard: abandon on multiplicity `> 2` (on YES inputs every companion is PSD, so `|b| ≤ 2`).
  Completeness: in definite type any `v` works, and in corank 1 any `v` in the radical support. Time: `O(n⁶)`
  mutations. YES certificate: the mutation sequence (soundness needs no theorem).
* Optional: replaying the sequence on `c`-vectors gives a seed order and chamber with (C1)–(C4) at `m = 0`.

## R12.2 Answer 2 (alternative)
Deletion recursion plus a quotient breadth-first search over source/sink flips with at most 8 marked vertices
(`O(n^16)` keys). It is proved with the cluster category (BMRRT), an anchor argument and Caldero–Keller acyclic-seed
connectivity. It is correct in outline, but much heavier to formalize.

**Status:** the finite/affine branch now has a polynomial, classification-free algorithm (R12.1), modulo
checking Seven's statements against our c-vector setting.

---

# Round 13 (2026-11-29): `prover-logs/prover-logs-12.txt` (two RATIONAL answers, one AFFINE-MACRO answer, pasted twice)

## R13.1 Exact integer arithmetic (input `PROVER-PROMPT-RATIONAL.md`) [checked by hand]
* **Root isolation without Sturm.** `D(a)`: every coefficient of `f(a+X)` is strictly positive (`f = det(XI−c)`).
  Then `D(a) ⟺ a > ρ`. The forward direction uses dominance over real parts (a translated real or conjugate-pair
  factor has positive coefficients); the converse holds because `ρ − a ≥ 0` would be a root. Bisect on `[1, Θ+1]`.
  For `t = ρ^{1/q}` (`q = 2n+1`), test `D(a^q)`. There is no rational tie, since rational roots of `f` are `±1`.
* **Exact sign oracle.** A query is an integer Laurent polynomial `F(t)` with exponents in `[−k, k]` and `‖F‖₁ ≤ B`.
  `t^{±1}` are algebraic integers of degree `≤ d = nq` with conjugates `≤ S = Θ+2`. So a nonzero `F(t)` has
  `|F(t)| ≥ X^{1−d}`, with `X = B·S^k` (Liouville). Evaluate at a dyadic `a` with `|a − t| ≤ 2^{−P}`, where
  `P = 3 + d⌈log₂X⌉ + ⌈log₂(k+1)⌉`. **Return 0 if `|F(a)| < X^{1−d}/2`**, else the sign of `F(a)`. The oracle
  **certifies zero**; a run is never skipped on detecting a zero. The threshold applies to the query itself, not
  entrywise to a rounded covector.
* **Descent decisions** are sign tests on integer combinations (`|u| < v` as `v−u > 0` and `v+u > 0`; stopping by
  subtraction). Precision is set per query from its actual entry bound.
* **Euclidean floor** by binary search for the largest `b` with `ψ(x − bδ) ≥ 0`, on `[−M, M]` with
  `M = X₀^d + 2`, after a zero test on the denominator. An integral quotient comes out exactly. Genericity of
  `x − bδ` is not needed.
* **Certificate stage: the least `m`, exactly.** It needs the endpoint-size hypothesis: endpoints `N(ρ)/D(ρ)` with
  polynomial-size integer `N, D`. **This holds for the actual `G(σ)`.** By `lem:gset` the endpoints are
  `−λ₋(e_k)/λ₊(e_k)` with `λ±` adjugate rows, polynomials of degree `< n` in `ρ^{±1}` with coefficients
  `≤ (n−1)!(1+max|c|)^{n−1}`.
  * Doubling search for the cutoff `H`, with `H·log ρ ≤ log R`.
  * A binary search per interval, by monotonicity of `v(m) = t^{2j}ρ^{2m}`.
  * Powers reduced modulo `f` before testing: `T^{2j} r_u(T^q)² D(T^q) − N(T^q)` with `r_u = Y^u mod f`.
  * Bit sizes of `c^u` and `r_u` are `poly + O(u log ρ)`, via `Σ K^u Z^u = adj(I−ZK)/det(I−ZK)`.
* The prover's caveat (abstract endpoint data such as `(2^{2^n}, ∞)` would break the bit bound) does not apply,
  since our endpoints have the formula above.

**Status:** the all-integer polynomial-time procedure is complete mathematically (item 3 of the road to P).

## R13.2 Elementary affine macro (input `PROVER-PROMPT-AFFINE-MACRO.md`) [main steps checked by hand; empirical
audit pending]
* **Finite root list modulo `δ`.** There are `M = O((n+1)³)` root images in the Euclidean quotient (cubic
  interpolation, as in the PD bound). BFS gives lifts with coordinates `≤ 1 + 2M`; other lifts differ by integer
  multiples of `δ`.
* **Shears without affine Weyl theory.** A discrepancy `u, u + kδ` among lifts must exist (otherwise a finite group
  would leave invariant a functional with value 1 on `δ`, contradicting `s_i`-invariance). Then
  `s_u s_{u+kδ} : x ↦ x − k(u,x)δ` (direct check, using `Aδ = 0`). Conjugates give `n−1` independent shear
  functionals `d_j`.
* **Random access to negative-level sorting.**
  * At level `q(δ) = −1`, a play is finite, and the sorting action (fire positives to exhaustion, ties broken by
    `q − εb`) is unique, including the per-node fired totals (registers).
  * The proof: commuting / braid exchange, and `−2` couplings cannot both be positive at negative level.
  * A signed preliminary word followed by sorting gives the same action.
  * Rounding the coefficients of `q + b/b(δ)` in the `d_j`, and applying shear powers by matrix powering, leaves a
    polynomial sorting tail.
* **Prefix family.** `q(t) = −b/b(δ) + t·v`, `v = p − ℓb/b(δ)`. The sorting plays for increasing `t` are nested
  prefixes. Each appended letter fires a root `z` with `v(z) > 0`, hence `p(z) > 0` for the actual `p`, so the
  prefixes are allowed plays of the actual game. Blocks at an event use a proper subset, so they have length
  `≤ C(n+3,3)` by the PD bound.
* **First stop.** T-position flags are monotone along the play, so bisect on `t`. Event times are
  `(b(z₀) + l·b(δ))/(b(δ)v(z₀))`, with separation `≥ 1/H²`. The last step sorts the right auxiliary input from
  the left prefix, testing after every move.
* Everything is integer/rational matrix arithmetic with polynomial bit size. Heights must be given as rationals
  (or one counts operations on abstract reals).

**Status:** the affine macro has an elementary polynomial algorithm (item 2 of the road to P).

**Empirical audit (2026-11-29, `docs/moonshots/polytime/affine-elem/`): no bug, no gap.**
* Implemented literally with exact arithmetic and tested on 49,763 instances (Ã1–Ã8, D̃4–D̃8, Ẽ6–Ẽ8, all level
  signs, outside nodes, ties, exact equality T-positions) with 0 failures.
* Endpoints at exhaustion equal the naive macro. Endpoints at a T-position were confirmed by letter-by-letter
  replay (up to 851k letters).
* Random access equals direct sorting (523k comparisons). The macro agrees with the round-9 closed macro on all
  5,271 checks where the latter does not raise a packet.
* Cost is `~X` to `~X²`, maximal bit size `≤ 3.1·X`, while play lengths are `2^{~X}`.
* The prefix family is the round-9 straight-line-play ray with base point `g = b/b(δ)`; the final block handles
  simultaneous crossings.

## R14. Polynomial-time real-root test (prover-logs-13, two runs; checked by hand 2026-11-29)
Input: a symmetric GCM `A` (`B = 2I − A ≥ 0`) and `v ∈ ℤⁿ` with entries of bit size `s`.
* **Algorithm.**
  * Reject zero or mixed-sign `v`; negate a nonpositive `v`; reject unless `(v,v) = 2`.
  * Each phase, with `x ≥ 0` and support `D`:
    1. Reject if `D` is disconnected.
    2. Let `T = {i ∈ D : (Bx)_i ≤ (2+ε)x_i}`. If `T = D`, accept: the support is PSD and connected.
    3. Otherwise **fold** each component `C` of `T`: fire `i ∈ C` while `(x,e_i) > 0`.
       * Positive definite `C`: execute the firings, at most `(|C|+1)³` of them (`pd_play_length`).
       * Affine `C`: `L = −(x,δ) > 0` is invariant; round the finite-root coefficients mod `L`, fold into the
         alcove in `O(n³)` steps, and lift via the norm.
    4. Reject if the result has a negative coordinate.
* **Progress.** If no coordinate drops below `x_i/(1+ε)`, then every excluded pairing stays negative, every folded
  pairing is `≤ 0`, so `(y,y) ≤ 0`, a contradiction. So `Σ log(1+x_i)` drops by `≥ ε/4` per phase, giving
  `O(n(s+1)/ε)` phases.
* **Terminal acceptance (classification-free).** On a connected PSD support, a nonnegative integral norm-2 vector
  is a real root: mixed-sign vectors have norm `≥ 4`, so positive-pairing descent stays nonnegative and reaches a
  simple root.
* **Gap (our classification-free version).** `UGPattern.pattern_lemma` gives, for non-PSD `T`, a witness
  `K ⊆ T`, `|K| ≤ 10`, `1 ≤ w ≤ 231`, with `(Aw)_j ≤ −1` on `K`, i.e. `(Bw)_j ≥ (2 + 1/231) w_j`.
  * With `x > 0` on `T` and `(Bx)_i ≤ (2+ε)x_i` (`ε < 1/231`), take `t = min_K x_j/w_j`, attained at `j₀`.
  * Then `0 ≤ (B(x − tw))_{j₀} ≤ (ε − 1/231) t w_{j₀} < 0`, a contradiction. So every component of `T` is PSD,
    i.e. finite or affine.
  * The constant `ε` makes the phase count `O(n(s+1))`.
* **Status:** correct as checked. This removes the only exponential term in `decidePW`'s cost. The prover's own gap
  proofs use the ADE classification; ours does not.

---

# Round 15 (2026-11-29): `prover-logs/prover-logs-14.txt` (two partial answers to `PROVER-PROMPT-PRACTICAL.md`)

Neither reaches `Õ(n⁸L²)`. Both remove barrier 5, the possibly exponential certificate exponent `m`.
[checked by hand]

## R15.1 A uniform spectral gap for wild quivers (answer 2)
* **Claim.** For a connected acyclic wild `Q₀`, the Coxeter spectral radius satisfies `ρ ≥ 1 + 1/1000`.
* **Step 1: adjacency gap.** The adjacency spectral radius `ν` of `D = N + Nᵀ` (companion `I − N`) is
  `≥ 2 + 1/1000`.
  * Otherwise, round the Perron vector to a positive integer `x` with `(Dx)_i < (2 + 1/1000)x_i` for every `i`.
  * Then the PSD-component gap lemma makes the Cartan form PSD, contradicting wildness. Our version of the
    gap, `UGPattern.pattern_lemma`, gives `ν ≥ 2 + 1/231`.
* **Step 2: deformation.** Let `p(r) = spr((rN + Nᵀ)/(r+1))`.
  * `p(1.001) ≥ ν/2.001 ≥ 1`, and `p(r) → spr(N) = 0` as `r → ∞`.
  * At the crossing `r*`, Perron–Frobenius gives `det(r*U + Uᵀ) = 0`, so `r* ≥ 1.001` is a Coxeter eigenvalue.
* Classification-free. It is the quantitative form of `WildPSD.isWild_of_bil_neg`; the true minimum is
  Lehmer's number, about 1.176.

## R15.2 A general Perron gap (answer 1)
* **Claim.** `log₂ρ ≥ 1/(18n²)` for any simple, strictly dominant real root `ρ > 1` of a monic integer
  polynomial of degree `n`.
* **Vandermonde.** Use the roots `α_i` and `α_i^p`, for a prime `p ∈ [4d, 8d]`.
  * Dominance gives `Q(ρ^p) = Q(ρ)`, and the two blocks are disjoint.
  * The within-block discriminants are `≥ 1`.
  * The cross-block product is `|N(F(ρ^p))| ≥ p^d`, since `F(ρ^p) ≡ F(ρ)^p ≡ 0 (mod p)`.
* **Hadamard.** The Vandermonde determinant is `≤ (2d)^d ρ^{d(p+1)(2d−1)}`, which gives the claim.

## R15.3 Endpoint, exponent and power bounds (both answers)
* **Adjugate identity.** `adj(c − xI) = (−1)^{n−1} adj(Uᵀ + xU) U` (uses `det U = 1`). Entry coefficients and
  `f = det(xU + Uᵀ)` have `ℓ₁`-norm `≤ H = n!(2(M+1))^n`.
* **Value bounds (Mahler measure ≤ `‖f‖₁`).** A nonzero entry value at `ρ^{±1}` lies in
  `[H^{−2(n−1)}, H^n]`, so the endpoints `−λ₋(e_k)/λ₊(e_k)` are `≤ H^{3n}`.
* **Exponent.** The previous sample lies below a finite endpoint, so `(m−1)log₂ρ ≤ (3/2)n⌈log₂H⌉`. With R15.1:
  `m ≤ 1 + 1502n⌈log₂H⌉ = O(n²(L + log n))`.
* **Powers.** `Σ Z^k c^k = adj(U + ZUᵀ)U / det(I − Zc)` gives `|(c^k)_{ij}| ≤ H(K+n)^n ρ^m`, i.e.
  `O(n²(L + log n))` bits. Computing `c^m` costs `Õ(n⁵L)` bit operations.

**Still open** (both answers say so): the macro-step count, entry sizes in the changing basis, the cost of
order selection, and the field degree of the grid.

# Round 16 (2026-11-29): `prover-logs/prover-logs-15.txt` (two partial answers to PRACTICAL v2)

## R16.1 Sign tests in the base field [checked by hand]
* **The reduction.** Multiply `ψ_j(z) = s_jλ₊(z) + εs_j⁻¹λ₋(z)`, where `s_j = ρ^{j/q}` and `q = 2n+1`, by
  `s_jρ^{n−1} > 0`. This gives `u + v` with `u = ρ^{2j/q}A(ρ)` and `v = D(ρ)`, where `A`, `D` are integer
  polynomials of degree `≤ 2n−2` built from the adjugate rows.
* **Why it is exact.** For odd `q`, `sgn(u+v) = sgn(u^q + v^q)`, ties included, because `x ↦ x^q` is strictly
  increasing. So the query is `sgn F(ρ)` with `F = X^{2j}A(X)^q + D(X)^q ∈ ℤ[X]`. The field degree is `≤ n`,
  and no bracket for `ρ^{1/q}` is needed.
* **Zero threshold.** `|F(ρ)| ≥ ‖F‖₁^{−(n−1)}H^{−deg F}` when `F(ρ) ≠ 0`. This uses the Mahler bound
  `Π max(1,|α|) ≤ H` and the norm `≥ 1`.
* **No asymptotic gain.** `log‖F‖₁ ≈ q·log C`, so the precision is still about `n²·s`; the field degree has
  moved into the coefficients. It simplifies implementation and formalization (no `t`-bracketing), not
  complexity.

## R16.2 Error in the PRACTICAL prompt (caught by answer 1)
* The prompt's summary of the real-root test left out the precheck "reject unless `x` is nonzero,
  sign-coherent and `(x,x) = 2`" (R14 has it).
* Counterexample: the quiver `1 ⇉ 2 → 3` with `x = (1,1,0)`. The test accepts, since `B_D x = 2x` on the
  Kronecker pair, but `(x,x) = 0`.
* The Lean `rootTestC` includes the check, so `rootTestC_iff` is unaffected. The prompt is fixed in v3.

**Still open** (both answers): descent progress and sizes in the obtuse basis, and the cost of order selection.
The provers keep stopping there. A narrower prompt on the descent stage alone may work better.

## R15 addendum (2026-11-29): McMullen's bicolored bound sharpens the spectral gap [read; one step to verify]
* **Source.** C. McMullen, *Coxeter groups, Salem numbers and the Hilbert metric*, Publ. IHÉS 95 (2002), §5,
  Thm 5.1.
* **Statement.** Every Coxeter element `w` (any order of the simple reflections) has `λ(w) ≥ β`, where
  `β + β⁻¹ + 2 = α²` and `α` is the Perron eigenvalue of `A`, for `B = 2I − A`, `A ≥ 0` symmetric.
* **Proof.** Elementary and classification-free.
  * With the Perron vector `v` and `s_k` changing only coordinate `k` (`v_k ↦ (Av)_k − v_k`), coordinate-wise
    induction gives `(w + w⁻¹)v ≥ (α² − 2)v`.
  * It uses only `A ≥ 0`, so it covers weighted quivers (`A_ij = |b_ij|`).
  * The step from that inequality to `λ(w) + λ(w)⁻¹ ≥ α² − 2` needs checking, because `w + w⁻¹` is not
    nonnegative; `B`-self-adjointness should give it.
* **For us.** With `ν ≥ 2 + 1/231` (pattern lemma): `β + β⁻¹ ≥ (2 + 1/231)² − 2 ≈ 2.01733`, so
  `ρ ≥ 1.1406` and `log₂ρ ≥ 0.19`.
  * This replaces R15.1's `1.001`.
  * The certificate exponent cap becomes about `1 + 8n⌈log₂H⌉`.
* **Classification.** The paper's only classification step is Thm 1.5 (38 minimal hyperbolic diagrams), which
  reaches Lehmer's number via `Y_{2,3,7} = E₁₀`.
  * `ν(E₁₀) ≈ 2.00659`, just above our proved `2.00433`.
  * A classification-free `ν ≥ ν(E₁₀)` would give Lehmer exactly.

---

# Round 17 (2026-11-29): `prover-logs/prover-logs-16.txt` (three partial answers to `PROVER-PROMPT-DESCENT.md`)

## R17.1 Charging a reduction to its own drop in `Ψ` is impossible (answers 1 and 3) [checked by hand]
* **Example.** `A = [[2,−3,−1],[−3,2,−1],[−1,−1,2]]`. Let `w⁻¹` be an alternating word of length `L` in
  `s₁, s₂`, let `λ = (1, 1, M)` on the simple roots, and put `φ = λ∘w⁻¹`.
* **Reachability.** Normalizing the first two positions (rank-2 descent) gives `S = {we₁, we₂}`, while `y = e₃`
  is untouched.
* **Forced reduction.** In `w⁻¹`-coordinates the reduction runs `v_L → v₀`. At each step the only positive
  pairing undoes the last reflection: the pairings are `a₁ = 1`, `a₂ = 4`, `a_{k+1} = 3a_k − a_{k−1}`, with the
  other node at `−a_{k+1}`. No T-position is reached early, since `p·h(σ) ≤ 4^L ≪ M`. There is no affine jump
  (the two-node determinant is `−5`). So the reduction is exactly `L` firings.
* **Tiny drop.** `ΔΨ = log₂(1 + (c₁+c₂)/M)`. With `M = 16^L` this is `< 4^{−L}`, and `X ≈ 4L`.
* **Variant (answer 3).** This can be the first episode of ACCEL-R itself: the rank-2 normalization happens
  through thick steps, and `M` large keeps the pairs involving `e₃` thin.
* **Consequence.** Any linear bound must carry credit from earlier work. Here the earlier rank-2 thick steps
  "already did" the dihedral word that the reduction undoes on `y`. It is not a counterexample to
  `c·n³(X+1)`.

## R17.2 A weighted potential bounds most firings globally (answer 2) [checked by hand]
* **Potential.** Weights `b_i ∈ ℤ_{≥1}` (initially 1), `F = Σ b_i h_i`, and
  `𝓛 = n·log₂(F/(n h_min)) + nΨ − Σ log₂ b_i`. AM–GM gives `𝓛 ≥ (n+1)Ψ ≥ 0`, and initially `𝓛 ≤ n(n+1)X`.
* **Firing** of `i` at `j` with pairing `p`: update `b_j += p·b_i`. Then `F` is exactly unchanged, and `𝓛` drops
  by `n·log₂(h_i/(h_i − p h_j)) + log₂(1 + p·b_i/b_j)`.
* **The other steps never raise `𝓛`.**
  * Euclidean step without sign flip: the same update as a firing.
  * With a sign flip (`t = h_i′/h_i ≤ 1/2`): `F′ = F + 2b_i h_i′ ≤ F(1+2t) ≤ F/t`, which is paid for by the
    drop `n·log₂(1/t)` in `nΨ`.
  * Affine macro-firing: the aggregated update, read off the endpoint.
  * Dihedral compression: weights unchanged; both new heights are below both old heights.
* **Global bound.** At most `n²(n+1)X` firings, across the whole descent, satisfy `p·b_i/b_j ≥ 1/n` or
  `p·h_j/h_i ≥ 1/n²`.
* **Open.** Firings with `b_j > n·p·b_i` and `h_i > n²·p·h_j`. Inherited large `b_j/b_i` can make even
  exponential growth of the fired values earn little, which is the R17.1 phenomenon.

---

# Round 18 (2026-11-29): `prover-logs/prover-logs-17.txt` (two partial answers to DESCENT v2.1)

## R18.1 Multiplicities in `{0} ∪ ℤ_{≥3}`: plain descent is linear [checked by hand]
* **Depth certificate.** Use coordinates `c` in `Π_φ`. Every positive real root is reached from a simple root
  by increasing simple reflections, i.e. the reversed coordinate descent.
  * **Invariant:** every increasable index has a neighbour with coordinate `≥` its own.
  * With all multiplicities `≥ 3`, an increase gives `c_i′ ≥ 3M − c_i ≥ 2M ≥ 2c_i`, and the invariant
    persists.
  * So `Q(c) = Σ_{c_i>0}(1 + log₂c_i)` rises by `≥ 1` per step, and
    `dp(β) ≤ Q(c) ≤ n(1 + log₂(h(β)/h_min))`.
* **Count.** The largest-decrease rule, with lexicographic ties, drops total depth by `≥ 1` per move (proved
  depth theorem). So the number of moves is `≤ n²(X+1)`.

## R18.2 No affine principal submatrix: first-positive-pair descent is linear [main steps checked]
* **General block bound (any `A`).**
  * Put `q = 513/512` and run the auxiliary simple-root descent of a root `β` (reflect at a positive
    pairing).
  * Bin the coordinates by `⌊log_q c_i⌋`. There are at most `B = n(1 + ⌊X/log₂q⌋)` bin changes.
  * A stretch without a bin change fires a PSD set `D`: there `c_i + c_i′ < 2q·u_i` gives
    `(A_D u)_i > −2(q−1)u_i`, while a pattern witness (`|K| ≤ 10`, `v ≤ 231`) gives
    `vᵀA_K u_K ≤ −Σu`. Since `2(q−1)·231 = 462/512 < 1`, this is a contradiction.
  * So there are at most `B + 1` PSD blocks, with **no factor for the number of witnesses**.
* **Without affine pieces**, each PSD block is positive definite of length `≤ 2n²`. The answer used finite
  positive-root counts, which rest on the classification; the classification-free `(|C|+1)³` works instead.
* **Gallery distance.** `d(z)` is the shortest gallery from the `Π_φ` chamber to one where `z` is negative.
  The auxiliary descent gives `d(z) ≤ B + 2n²(B+1) + 1`.
* **Strategy:** take the lexicographically first positive pair, and reflect the taller vector in the shorter.
  * Without a sign flip, a gallery-reflection argument gives `d(z) < d(y)`.
  * With a sign flip, the dihedral roots `t_{k+1}y − t_kz` show that the wall of `z` is crossed earlier.
  * So `Σd` drops at every move, and the number of moves is `≤ n(B + 2n²(B+1) + 1) ≈ 355 n⁴ X`.
* **For the user's program.** This strategy is essentially first-found with single moves. So on quivers with no
  affine sub-diagram, plain first-found-style descent is provably linear in `X`. The Kronecker lower bound
  (`U_k`) comes from an affine `Ã₁` piece.

**Open:** affine blocks. Their auxiliary-gallery length can be exponential, and the target simple roots of an
affine block are not state vectors, so a state macro-step cannot compress them directly. A quantity is needed
that discounts affine blocks and decreases under the macro-steps available in the state.

## R15 addendum 2: a simpler gap proof, `ρ ≥ 1 + 1/231` [checked by hand]
* **No Perron vector or deformation is needed.** Take the pattern-lemma witness `v` on `K`
  (`1 ≤ v ≤ 231`, `Σ_{i∈K} v_i a_ij ≤ −1`). It gives `(Dv)_j ≥ 2v_j + 1 ≥ (2 + 1/231)v_j` on `K`, where
  `D = N + Nᵀ` and `U = I − N`.
* **Certificate at `t₀ = 1 + 1/231`.** `A(t₀) = t₀U + Uᵀ` satisfies `A(t₀)ᵀv ≤ 0` everywhere: on `K` because
  `(t₀+1)v_j − (Dv)_j ≤ 0`, and off `K` because `N ≥ 0`.
* **Conclusion.** This is the "not positive" certificate of `WildPSD`, so the sup/singularity argument gives a
  Coxeter root `≥ 1 + 1/231`. Then `log₂ρ > 1/161`, and the exponent cap becomes
  `m_max = 1 + 241n⌈log₂H⌉`.
* **Lean.** Helper task `WildGap.lean` (Phase A: the gap; Phase B: exponent cap feasibility).

---

# Round 19 (2026-11-29): `prover-logs/prover-logs-18.txt` (two answers to DESCENT v3, same idea) [checked by hand]

## R19.1 The coordinate potential
* **Definition.** `c_ik` is the coefficient of `π_k ∈ Π_φ` in the state vector `γ_i`, and
  `Q = Σ_{i,k} log₂(1 + c_ik)`. Since `c_ik·h_min ≤ h(γ_i) ≤ H₀`, initially `Q ≤ n²(X+1)`.
* **Coordinate monotonicity: no ACCEL-R macro-step increases any `c_ik`** (the two outputs of a dihedral
  compression may be matched to the inputs in either order).
  * Let `𝓒` be the open cone of functionals positive on `Π_φ`. Every `λ ∈ 𝓒` has the same positive roots,
    so it is generic with the same finite inversion set.
  * The ordering in each positive pair is constant on `𝓒`, by connectedness and the positive-pairs lemma.
    So is the branch of each macro-step, since `y − αx` is a real root.
  * Firings, plain Euclidean steps and affine macro-firings subtract nonnegative vectors.
  * A sign-flipped step gives `λ(αx − y) ≤ λ(y)/2` for all `λ ∈ 𝓒`, by (F2).
  * A compression has `λ`-independent outputs, each `≤` both inputs for all `λ ∈ 𝓒`.
  * Taking `λ` to the boundary, `λ → π_k^*`, gives the inequalities coordinatewise.
* **Count.** A step taking some `c ≥ 1` to `c′ ≤ (1 − 1/n)c` lowers `Q` by `≥ 1/(2n·ln 2)`. So over the whole
  run at most `2ln2·n³(X+1)` such steps occur. In particular a firing of `i` at `j` with value `p` is covered
  when `p·c_jk ≥ c_ik/n` for some `k` with `c_ik > 0`.
* **The forced example (R17.1).** Every firing removes `a_k` from a coordinate `d + a_k` with `d < a_k`, so it
  lowers `Q` by `≥ 1`.

**Remaining** (with `𝓛` from R17.2): firings with `p·b_i < b_j/n`, `p·h_j < h_i/n²`, and `p·c_jk < c_ik/n` for
every `k` in the support. The block bound does not apply directly: firing at a nonsimple state vector
subtracts a whole coordinate row, not a single-coordinate simple-reflection update.

---

# Round 20 (2026-11-29): `prover-logs/prover-logs-19.txt` (two partial answers to DESCENT v4) [key steps checked]

## R20.1 Rank 3, including affine pieces: at most `62X + 11` macro-steps (answer 1)
* **Repair after a blocked reduction.** A reduction at `i` blocked at `j` adds `a_j b_i` to `b_j`. Then at most
  two Euclidean macro-moves on the pair `(i,j)` lower `𝓛` by `≥ log₂(1 + b_j/b_i) ≥ log₂(1 + a_j)`. The
  update adds `b_j` to `b_i`; for a compression the bookkeeping is modified, which stays sound by (F2).
* **Rank-2 reductions.** An alternating play `u_{t+1} = ku_t − u_{t−1}` (`k ≥ 3`) of length `L` has
  `L ≤ 8 + 2log₂(1 + a_j)` for either node. So a blocked rank-2 reduction costs at most `8 + 2δ`, where `δ` is
  the drop of its subsequent repair.
* **Rank-3 strategy:** set aside a tallest vector, normalize the other pair, reduce, then repair. Failed
  episodes drop `Ψ` by `≥ 1`, using (F3). Total `≤ 11E + 29X ≤ 62X + 11`.
* **Gap in rank `≥ 4`.** A long subplay can omit the eventual blocker, so its `a_j` gets no estimate.

## R20.2 Positive semidefinite `A`: at most `6n³(X+1)` macro-steps (answer 2)
* **Finite-component lemma (any ambient form).** Let `C` be a positive definite connected component of rank
  `d` of an obtuse `S`, and `u_C` the projection of `y` onto `span C`. Then a reduction makes at most
  `4d⟨u_C,u_C⟩` firings at `C`.
  * The count `#{β ∈ R_C^+ : ⟨y,β⟩ > 0}` drops by exactly one per firing.
  * Its initial value is `≤ Σ⟨u_C,β⟩² = (2|R_C^+|/d)⟨u_C,u_C⟩`. The operator `Σ ββᵀ` is scalar on `span C`.
* **PSD ambient.** `Σ_C⟨u_C,u_C⟩ ≤ ⟨y,y⟩ = 2`, so `U_r ≤ 9r`, and ACCEL-R takes `≤ 6n³(X+1)`.
* **Wild ambient.** The remainder `y − Σu_C` can have negative square, so there is no budget; and indefinite
  components admit neither count.

---

# Round 21 (2026-11-29): `prover-logs/prover-logs-20.txt` (seven answers to DESCENT v5.x)
Two answers caught prompt errors: the depth length was ambiguous (fixed in v5.1), and the depth certificate
needs multiplicities `≥ 3` (fixed in v5.2). The five new results below were checked by hand.

## R21.1 Common-gallery theorem
* **Statement.** For connected indefinite `A` and `P = wΔ⁺`, `w` has a **reduced** factorization `g_1⋯g_t`,
  each `g_a` in a standard parabolic with PSD Gram matrix, with
  `t ≤ 2n(1 + ((n−1)X + log₂(231n3^n(n−1)!))/log₂(513/512)) + 1`.
* **Antidominant vector.** `b_j = 3^n v_j` on the witness `K`, and `b_j = 3^{n−d(j,K)}` off it. Then `⟨b,e_j⟩ < 0`
  for all `j` (`≤ −3^n` on `K`, `≤ −3^{n−d}` off `K`).
* **Descents.** `⟨gb, e_i⟩ > 0` iff `ℓ(s_i g) < ℓ(g)`.
* **Path.** Walking `wb → b` along a reduced word lowers one coordinate per step. Coordinates are
  `≤ 231n3^n(n−1)!·2^{(n−1)X}` (cofactor bound on `w`).
* **Blocks.** The block-bound bin argument gives PSD stretches.

## R21.2 Word-transfer lemma
* **Statement.** Let `y = wz` with `z` antidominant on an obtuse `S`, and `w = u_1⋯u_m`, `u_t ∈ W_{J_t}`, each
  `J_t ⊆ S` PSD. Folding `y` successively on `J_1, J_2, …` reaches a T-position or `z` in `≤ m(|S|+1)³`
  macro-steps.
* **Why the rest survives.** Folding on `J` gives `v_*z` with `v_*` the minimal coset representative of
  `W_J v`. By deletion and exchange, `v_*` still factors over `J_2, …, J_m`, so overshoot is allowed.
* **Corollary.** A single unblocked reduction yields a reusable block certificate with
  `≤ 1 + 2Σ_i(1 + log_q a_i)` blocks (from its firing totals).

## R21.3 Parabolic lifting
* **Statement.** If `Π_φ = w{e_i}` with `w ∈ W_I`, then the cost is `M + (n−r)U_r(X)`. Each outside `e_j` needs one
  reduction modulo `S = w{e_i : i ∈ I}`.
* **Never blocked.** Its `j`-coordinate stays 1, so heights stay positive.
* **Endpoint is `we_j`.** The norm argument: `⟨z,d⟩ + ⟨e_j,d⟩ = 0`, both terms are `≤ 0`, and a real root has
  connected support.

## R21.4 Additive parabolic lifting
* **Statement.** With reference chamber `uC₀` (the restricted target on `I`) and `d = ℓ(u⁻¹w)`, the cost is
  `M + (n−r)U_r(X) + 2nd`.
* **Blocked.** A blocked reduction ends at depth `≤ 2d+1`, since `ℓ_Π(s_σ) ≤ 2d+1` for `σ = ue_i`.
* **Unblocked.** An unblocked reduction ends at `ue_j`.

## R21.5 Signed witness potential
* **Statement.** `g = Σ_{j∈K} v_j⟨γ_i,γ_j⟩`. Every complete sweep raises `L(g) = sgn(g)·log₂(1 + min(|g|, M))` by
  `≥ log₂(233/232)`, whose range width is `< 2(X+9)`.
* **Count.** `N_sweeps·log₂(233/232) ≤ 2(X+9) + V⁻`, where `V⁻` is the total downward drift in the gaps.
* **Gap:** `V⁻` is unbounded.

**Open:** a state-level transfer from these geometric certificates to admissible moves. Literally following the
common gallery would require height increases.

---

# Round 22 (2026-11-29): `prover-logs/prover-logs-21.txt` (two answers to DESCENT v6)

## R22.1 Two-sided sweep lemma (checked)
* **Statement.** Take weighted sides `I, J` and `G = ⟨Σu_iγ_i, Σv_jγ_j⟩`, under these conditions:
  * the stretch has only cross firings, in either direction;
  * both sides stay obtuse;
  * at each firing, the reducing node satisfies the witness inequality on its own side.

  Then `#sweeps ≤ 2log₂(1 + 2V²n2^X)/log₂(1 + 1/(V+1))`.
* **Key facts.** `p_ij` is negated only by its own edge and raised otherwise. `A_* ≤ V·D` (not `V²D`).
* **Relation to R21.5.** It generalizes R21.5 (`I = {i}`).
* **Limitation.** It does not cover arbitrary repairs. Added to DESCENT v7 as (C8).

## R22.2 No proof
* **What it notes.** A gallery block on `J` after the prefix `g` lives on `{ge_j}`, which are not state vectors.
  Iterating additive lifting pays ordinary distance for the suffix.
* **Action.** Added to barrier 2 of v7.

## R22.3 Disjoint-factor transfer (checked; answer to v7)
* **Statement.** Suppose `w = uv` with `u ∈ W_I`, `v ∈ W_J`, `I ∩ J = ∅` (edges between `I` and `J` allowed), and the
  restricted problems take `M_I` and `M_J` macro-steps. Then the cost is
  `≤ M_I + M_J + (n−r)U_r(X) + (n−s)U_s(X) + n((n+1)³+2)`. When `A_I` and `A_J` are PSD this is `≤ 40n⁴(X+1)`.
  The strategy must be given `I` and `J`.
* **Key fact.** In `u`-coordinates, a target-negative root in `W_Ie_j` is exactly `e_j`. Its coefficients outside
  `J` are unchanged by `v`, and `β − e_j` is supported on `I`, which is disjoint from `J`.
  * So every blocked outside position is the one-reflection defect `s_ie_j`.
  * Every negative position is `−e_j`.
  * The set `N` of such `j` is detected by the algorithm.
* **Repair.** `W_N` is finite, since `Δ_N^+ ⊆ N(v⁻¹)`. On `K = J^c ∪ N` the target signs equal the chamber `t` (the
  longest element of `W_N`). Single moves on `K` reach `t{e_k}` in `≤ |K|(ℓ(t)+2)` moves.
  * Each move lowers depth.
  * The endpoint is identified because the start generates `Δ_K` by reflections, and an obtuse basis spans the
    same cone.
* **Then.** The state on `J` is exactly the signed simple start of the `J`-problem. Normalize it. Then each
  `te_i` (`i ∉ J`) needs one unblocked reduction, since its `i`-coefficient stays 1.
* **Caveats.**
  * Knowing `I, J` is needed (not an oblivious strategy).
  * The depth decrease is stated in the prompt for the largest-decrease rule; use that rule.

## R22.4 Trimming lemma (checked; answer to v7)
* **Statement.** Let `S` be connected obtuse with `|S| = r ≥ 2`. Take any legal firing word on `S` and any `j`
  with total `a_j`. The word splits into:
  * `≤ 2r` intervals, each omitting some node;
  * `≤ 2r` single firings;
  * a central interval with total traffic `≤ r2^{r−1}a_j`.
* **Proof.**
  * Between consecutive firings of `k` with values `u, v`, `Σ_ℓ m_kℓ·(traffic at ℓ) = u + v` exactly. So each
    neighbour has `≤ 2b` traffic strictly between the first and last of `k`'s firings (total `b`).
  * Trim along a spanning tree rooted at `j`.
* **Localized uniform growth.** In any interval of total traffic `M`, each witness is charged at most
  `1 + 2log_{232/231}(1 + 231M)` times, and each PSD-support phase costs `≤ 2(r+1)⁴` macro-steps. So the central
  interval costs `O((r+1)^{14}·log(1 + r2^{r−1}a_j))`. For a blocked reduction this is paid by the repair credit
  `log(1 + a_j)`.
* **Unpaid:** the omitted-node intervals (plays on proper subsets, with no blocking node of their own).

---

# Round 23 (2026-11-29): `prover-logs/prover-logs-22.txt` (Fable 5.2 on DESCENT v7.1; four answers, all checked)

## R23.1 Spherical descent sets and longest-element advances
* **Spherical descent sets.** At a chamber `g`, `D(g) = {i : φ(ge_i) < 0}` is spherical. Every positive root of
  `Δ_{D(g)}` maps to a target-negative root, and there are only finitely many of those (`ℓ(g⁻¹w)` of them).
* **Advance.** Advance by the longest element `w_D`. On the positions in `D`, the new walls `gw_De_i = −ge_{i*}` are
  already present.
* **Outside positions.** For `j ∉ D`, `gw_De_j` is the antidominant point of the orbit of `ge_j` on
  `S = {−ge_i : i ∈ D}`. So folding gives the exact new wall unless the fold is blocked.

## R23.2 Negative outside wall lemma
* **Statement.** At a virtual chamber `g`, let a reduced gallery toward the target next take `L` steps inside a
  connected affine `I` of rank `r`. Let `j ∉ I` be adjacent to `I` with `φ(ge_j) < 0`. Then `L ≤ 8(r−1)²`.
* **Proof.**
  * Two standard-positive, target-negative roots have pairing `≥ −1`; otherwise their dihedral subsystem would
    give infinitely many inversions.
  * So every crossed root has `c_a ∈ {0, 1}` at a neighbour `a` of `j`.
  * Modulo `ℤδ` there are `≤ 4(r−1)²` norm-two classes (ADE count), with `≤ 2` lifts each.
* **Blocked folds.** A blocked outside fold on `D` makes the new wall `gw_De_j` target-negative: continue the fold
  virtually, and heights keep falling. So discrepancies arise only in the last `8(r−1)²` crossings of an
  interacting affine block (a boundary layer).

## R23.3 Delayed-return lemma
* **Transfers.** A transfer `k → l` is a weight update `b_l += ≥ b_k`.
* **Statement.** For each selected reduction `E` of `i`, take a node `j` and a time-ordered transfer path from `j`
  back to `i`. If, for each `i`, these intervals overlap at most `d` times, then
  `Σ log₂(1 + a_j(E)) ≤ nd(log₂n + (n+1)X)`.
* **Proof.** `b_i` gains `≥ a_j(E)·b_i^{start}`. And `F2^Ψ` is nonincreasing, so `b_i ≤ n2^{(n+1)X}`.
* **Corollary.** Use the busiest node `j(E)` and (C10)'s localized count. Reductions whose busiest nodes return
  with polynomial overlap cost `poly(n)(X+1)` in total, node-omitting intervals included.
* **Reduction of the problem.** Failure of a return gives at most `n−1` stretches with a fixed one-way cut. The
  `X²` is reduced to expensive traffic without timely causal feedback across one-way cuts.

## R23.4 One-move repair before a long affine block
* **Setting.** After a longest-element advance on `D`, a single discrepancy sits at `j ∉ D`. The next
  `L > 16n²+2` crossings use a connected affine `J ∋ j`.
* **Statement.** At most one admissible move yields `|J|` state vectors in `gΦ_J` generating `gW_Jg⁻¹`. These are
  the exact walls if `D ∩ J = ∅`.
* **Key bound (1).** If a standard-positive, `λ`-negative root `ξ ∉ Φ_J` has an outside node adjacent to `J` in its
  support, then `L ≤ dp(ξ) + 8(|J|−1)²`. Fold `ξ` on `J`; `⟨ζ, δ_J⟩ < 0`; there are at most `ℓ(v)` exceptional
  crossed roots, and the rest have `α′_a ≤ 1`.
* **Consequence.** The first forbidden image `η = s_dβ` lies in `Φ_J`.
* **Repair.**
  * If `p = 1`, reflect `ge_d` at `gβ`, which gives `−gη`.
  * If `p ≥ 2`, reflect `gβ` at `ge_d` with the sign flip. This is admissible because `ξ = e_d + pη` is
    target-positive by (1), and `β + η = (p − 2/p)e_d + (2/p)ξ`.
* **Generation.** `θ ∈ W_{D∩J}e_j`, because a virtual fold cannot leave `J`.
* **Open.** A generating set that is not obtuse (one wall replaced by `±ue_j`, with `u ∈ W_{D∩J}` and
  `ℓ(u) ≤ 4n²`) must be processed at additive polynomial cost over an affine block. Global assembly is also open.
  The strategy must not use `g`. Note that in a synchronized state, the pairing signs determine `D(g)` up to
  complement on each component.

## R23.5 Affine normalization lemma (checked; fifth answer in logs-22)
* **Statement.** Let `J` be connected affine of rank `r`. Suppose `r` target-positive state vectors form a lattice
  basis of `ℤ^J` and generate `W_J` by reflections. Then they normalize to the target simple system of `Φ_J` in
  `≤ 10⁶(r+1)^{12}` macro-steps, using only these positions. The count does not depend on translation length or
  height.
* **Balanced height.** `h` is `1/D` on the target affine simple roots, with `D = Σ` marks `≤ 6r`. It has the same
  signs as `φ` on `Φ_J`, so pair orderings, compression tests and legality agree.
* **Grading.**
  * Choose `h₀` with `h₀(δ) = 1` and `|h₀(γ_i)| ≤ 1` on the start (via `δ = Σ b_iγ_i`).
  * `f = h − h₀` descends to the finite quotient.
  * Grade 1 means the finite simple roots with `f > T = 3^{K+2}`, where `K = 100(r+1)⁶`.
  * While `|h₀| < T`: positive roots have grade `≥ 0`, and zero-grade roots have `h ≤ (C+1)T`, where `C = 4r²`.
* **Finding an affine subset.** Let `Z` be the set of zero-grade positions.
  * **Independent projections.** Run rounds: make `Z` obtuse, fold the positive-grade vectors on `Z` (no blocking,
    since grade is preserved), then take a positive pair.
    * At pairing 1, the grade sum drops.
    * At pairing 2, `y − x = δ` (lattice basis), and compression gives an affine pair.
    * The step count is `< K`, so `|h₀|` stays `< T`.
  * **Dependent projections.** Run ACCEL-R on `Z`, with log height ratio `< 3K`. The reductions are PSD, with cost
    `≤ C + r`. The final Gram matrix is singular, so it contains an affine component.
* **Enlarging.**
  * For an affine `S`, the null root is exactly `δ`, so `h(σ) ≤ 1`.
  * A nonorthogonal outside `y` exists.
  * One affine macro-firing ends blocked, because the pairings with `S` are not all zero and their weighted sum
    `⟨y,δ⟩` is 0. So `h(y) ≤ ⟨y,σ⟩h(σ) ≤ 2`.
  * Then `≤ D(r+2)` moves make `S ∪ {y}` obtuse. Repeat.
* **Consequence (with R23.4).** After a single discrepancy, the next affine block's target simple system is
  recovered at polynomial cost.
* **Still open.**
  * the accumulation of outside discrepancies;
  * a strategy that does not use the virtual chamber `g`;
  * the stretches without causal feedback in R23.3.

---

# Round 24 (2026-11-29): `prover-logs/prover-logs-23.txt` (Fable 5.2, three answers, all checked)

## R24.1 Simultaneous transfer theorem
* **Setting.** Virtual chamber coordinates after normalizing `I`. Each outside position is either synchronized or
  holds a blocked `β_l ∈ W_Ie_l`, with `η_l = β_l − p_le_{d_l}` target-negative. There is no bound on the number of
  blocked positions or on their depths. The next `L > 32n²+4` crossings use a connected affine `J` with
  `J ⊄ I`.
* **Conclusion 1.** In `≤ |J∖I|` admissible moves, install a lattice basis of the `J`-subsystem generating `W_J`,
  without spending any position of `I ∩ J`.
* **Conclusion 2.** For each blocked `l ∉ J`, `supp(η_l)` is disjoint from `J` and nonadjacent to it.
* **Key steps.**
  * **Small-coordinate test.** If `ξ_b ≤ 1` for some `b ∈ J`, the fold of `ξ` on `J` fires `b` at most once, so
    `ℓ(v) ≤ 8n²+1`. With (C12)(1), a standard-positive target-negative root with one `J`-coordinate `≤ 1` lies
    in `Φ_J` or has support in `J^⊥`.
  * **Generators.** `W_Ie_j ∩ Φ_J ⊆ W_{I∩J}e_j`.
  * **Moves.** For `p ≥ 2` use the preferred move: install `−η` at `j`. For `p = 1` it works if
    `λ(e_d) + 2λ(η) > 0`; otherwise spend `d`.
  * **No collision.** Two spend-repairs at one `d` give `ξ = s_{η_k}s_{η_j}e_d = e_d + η_j + (1−a)η_k`, where
    `a = ⟨η_j,η_k⟩ ≤ 0` by mixed signs. Then `λ(ξ) ≤ 0`, contradicting (7) since `ℓ ≤ 16n²+2`.

## R24.2 Exact transport criterion
* **Setting.** An inherited `β = η + pe_d` with `η ⊥ J`, `d ∉ J`, and `S = u{e_i : i ∈ J}` normalized.
* **Statement.** The fold on `S` is unblocked iff `pλ(ue_d) > −λ(η)`. It then ends at `η + pue_d`: the same image,
  coefficient and node in the new coordinates.
* **Simultaneous version.** It holds for all images at one `d` when `λ(ue_d)` exceeds every threshold.

## R24.3 Reblocking invariant: fewer than `n` outside reblocks
* **Invariant.** `(*)`: `η_i ≥ 2 ⇒ λ(e_i) > 0`. Fresh discrepancies satisfy it.
* **Dichotomy.** For a long affine block (`L > 16n²+1`), the first crossing `b` has `λ(e_b) < 0`, so `η_b ≤ 1`, so
  `η ∈ Φ_J` or `supp(η) ⊆ J^⊥`.
* **Outside case.** An unblocked fold keeps `η + pe_d`. A blocked one forces:
  * `p = 1`: the pairing `⟨η, η+pe_d⟩ = 2 − p²` would otherwise give infinitely many inversions;
  * `d` adjacent to `J`;
  * a new image `η′ = η + ve_d` with `v ∈ W_J`, whose support is strictly larger, and `(*)` is preserved.
* **Consequence.** Fewer than `n` reblocks per discrepancy, and one affine fold per disjoint block.
* **Open (the inside case).** An inherited `η ∈ Φ_J` is shallow there, but its reflection need not be among the
  actual generators. The anchor `e_d` may be absent, and distinct unit coordinates are not guaranteed. Installation
  for inherited inside images is the remaining step of this route. A strategy that does not use `g` is also open.

---

# Round 25 (2026-11-29): `prover-logs/prover-logs-25 adjacent salem.txt`

**Input:** `PROVER-PROMPT-TIMEBOUND.md` (non-Salem time bound).

**Answer:** a bound `f(n)·M^{g(n)}` for **all** inputs, with `g(n) = p^{20p}` and `p = (10(n+1))^{10(n+1)}`.
It is obtained by adding a new **search rule**, not by bounding the existing rules.
[checked by me: the necessity of every pruning test, the recovery of `d` from one row, the holding bound and the
finiteness of the search. The budget constants were not recounted.]

## R25.1 The search rule
* **What is searched for.** The common simple basis of a run that ends obtuse:
  * a connected nonnegative strictly upper `N`, with `B = I − N`;
  * a unimodular `T ≥ 0` (reference coordinates to simple coordinates);
  * a row `d > 0`;
  * with `E = TᵀBT` and `h = dT`.

  If the run ends obtuse, the final simples give one candidate with `TV ≥ 0` at every visited state `V`.
* **The search.** It is a depth-first search advanced by one action per iteration, a pausable iterator rather
  than a counter. The rule fires when the search is exhausted.
  * **`N` entries:** the trace identity `b(E) = Σ_{i<j} N_ij((I − N)⁻¹)_ij`, with a monotone residual; each
    entry is `≤ √b`.
  * **One row `q` of `T`,** at an index `j` of largest simple height. The residual test asks for a real `d*`
    in the pencil with `d* > 0`, maximum at `j`, `d*B⁻¹d*ᵀ = J` and `h − d*_j q ≥ 0`. It is monotone, and
    `J ≤ n²P*d_j²` makes it finite.
  * **Key trick: `d` is recovered from `q`.** `Tc_E = c_BT` gives `Tv_{E,±} = a_±v_{B,±}`, and
    `a_± = qv_{E,±}/(v_{B,±})_j`. Then `dv_{B,±} = (hv_{E,±})(v_{B,±})_j/(qv_{E,±})` fixes both pencil
    coefficients. This needs right eigenvectors of `c_B` with full support (next bullet).
  * **Full support** (checked): put `L(t) = (tN + Nᵀ)/(1+t)`. Then `L(ρ)v = v`; the spectral radius of `L(ρ)`
    is `≤ 1` by continuity to `L(∞) = N` (nilpotent) and dominance of `ρ`; Perron–Frobenius then gives
    `v > 0`. Also `L(1/ρ) = L(ρ)ᵀ`.
  * **The other rows of `T`:** decompose `h − d_jq` with weights `d_i`, using a monotone residual.
* **Holding.** A candidate passing every static test is held while `TV ≥ 0`. Its entries satisfy
  `(TV)_ik ≤ H/d_i`, and visited states are distinct, so it is held for at most `(1 + H/min d)^{n²}` iterations.
* **Size.** Budget arithmetic (denominator and house, with inversion through the norm) bounds every multiplicity
  and every `1/d_i` by `R = X^{p^{10p}}`. No unit or log-form theorem is used, and the run's coordinates play
  no role.

## Assessment
* **Letter vs. spirit.** It satisfies the letter of the prompt's structural-rule clause (current state, run so
  far, `U`, `ψ`; exact tests; no size constant). But it is a dovetailed exhaustive search for a NO
  certificate, so the bound comes from the search, not from how fast the existing rules fire. The prompt's
  allowance of "the run so far" admitted it.
* **Open question unchanged.** The question for the program as given, in the non-Salem case, is still open.
* **Worth keeping:**
  * the one-row recovery of the simple height row;
  * the full-support lemma;
  * size-free monotone residual pruning.

  As a size-free replacement for the entry cap, it may be useful elsewhere.

---

# Round 26 (2026-11-29): `prover-logs/prover-logs-26.txt`

The prover read the draft of the readable decidability paper and proposes a restructuring
(**"frames modulo Coxeter shift"**). [checked by me; see the assessment below]

## R26.1 Finitely many root frames modulo Coxeter shift
* **Statement.** Fix `U` and a connected wild acyclic `V`. The integral `L` with `LᵀVL = U` and real-root columns
  form finitely many orbits under `L ↦ ΦL`.
* **Ingredients:**
  * a covector `d ∈ span(ℓ₊, ℓ₋)` positive on a simple system, so only finitely many real roots have `|d| ≤ H`.
    The prover cites Krammer, Thm 6.5.14: the eigenplane of an essential element meets the interior of the Tits
    cone. Our slice-chamber theorem gives this too, for any generic `u`, and in our realization;
  * normalization: `ℓ₊L = aλ₊` and `ℓ₋L = bλ₋`, with `ab` fixed by pairing invariance and `Φ`-shifts
    multiplying `a` by `ρ`. Take `1 ≤ |a| < ρ`.
* **What it removes:** the beacon, `s`, the start signs, positivity (M3)/(M4) and the one-row recovery.

## R26.2 Testing a whole Φ-orbit
* **Only signs change with `m`.** Pairings, the exchange matrix and the reflection product (up to conjugation) are
  constant, so test every positive-first order.
* **Sign changes are rare.** The sign of `Φ^m x` changes only when `Φ^m x ∈ ±F`, where
  `F = {β > 0 : Φβ < 0} = {P_1, …, P_n}` (the projective classes).
* **Locating the changes.** The prover uses Kannan–Lipton's orbit algorithm. A simpler route: `d` positive on a
  simple system forces `ℓ±(x) ≠ 0` for every real root, so `|d(Φ^m x)|` grows exponentially in `|m|` and the sign
  changes lie in a computable window. In fact there is at most one change per column.
* **Completeness becomes trivial.** The actual seed's frame is enumerated up to shift and passes at its own `m`.
  **No τ-shift and no sign test are needed.**

## R26.3 Corrections (both valid)
* `det(tU + Uᵀ)` has constant term 1.
* The root test must reject when an iterate leaves the nonnegative cone, so that it terminates on non-roots.

## Assessment
* **A major simplification.** The paper becomes: trace bound to finitely many targets; finite frames modulo shift;
  orbit test; box search.
* **Dependencies:** Speyer–Thomas + Nakanishi–Zelevinsky, Kac, Ringel, and the slice theorem (or Krammer).
* **The one risk:** Krammer's theorem is stated for the standard geometric realization. Using our own slice theorem
  for a single `u` avoids that risk.

## R33 Theorem S needs the normalization in the bound (prover-logs/logs-33.txt, 2026-11-30)

**Claim (VERIFIED).** Theorem S v1 (macro-steps ≤ p(n, log β) for *any* nonzero λ±) is false.
* **Example:** n = 4, β = 3, U = [[1,−1,−3,2],[0,1,0,−1],[0,0,1,−1],[0,0,0,1]], identity order in O⁺.
  * λ₊ = L(ρ) and λ₋ = −εL(ρ⁻¹), with L(t) = (t³+t²+t+1, t²−2t−1, −t²−2t−3, 2−2t²).
  * J = ε(144(ρ+ρ⁻¹)+192).
* **At ε = 0** first-found descent is periodic: 9 moves per period, 6 of them with g ≠ 2, heights scaled by θ per
  period.
* **ε = 2^{−30M−30}** gives at least 6M macro-steps.
* **Our check** (`docs/adjacent-descent/simple-poly`, ExactOrder at the identity order):
  * the eigenvector identity, J₀ ≈ 978.83, Λ-membership and the sign test all confirmed;
  * macro-steps ≈ 1.25·log₂(normalization ratio): 4 with the adjugate rows, 300 at ratio 2^240.
* **Consequence.**
  * The step count scales with the distance along the Coxeter axis between the start frame and the slice selected
    by u. That distance is |log u| / log ρ² periods, which is natural.
  * The prompt is now v2 (v1 is in `old/`): the bound is p(n, log β, h), where h is the coefficient bit height of
    λ± ∈ ℤ[ρ]ⁿ. The adjugate rows have polynomial h.
  * J/‖ψ‖² is not the controlling parameter: a deep instance had 10^{−90} and took 15 macro-steps.

## R28 Linear accelerated descent, 10¹³n¹⁷(X+1) macro-steps (prover-logs-28.txt; checked by hand 2026-11-30)

**The strategy.** Height bins, processed from low to high. Each root is folded over the lower bins by witnessed
folding (UG phases); Euclid moves handle blocked pairs. Within-bin pairs are resolved only after the bin has been
folded over everything below it. The epoch restarts whenever a bin drops, so there are at most nX+1 epochs.

**New tools.**
* **Amplitude propagation:** within a pure-firing stretch with 2r−1 resets, the pattern deficit is controlled by the
  tallest pattern member: F_K ≤ 21 + log₂(h(y)/max_K h). The local inequality is a ≤ b₋ + b₊.
* **Causal-chain charging:** a change inside an obtuse set must originate outside it, and is paid for by log-height
  losses: log₂(H/h_i(t₁)) ≤ n + 1 + L(t₀) − L(t₁).

**Status.**
* I checked §1, §3, §4, §5.3 and §6–§8 by hand and found no gap.
* It depends on (P) `pattern_lemma` (in Lean), (F) fold costs, Lemma PE and the dominance lemma (V12 §6.10, §6.18).
* Lean formalization started 2026-11-30, in `lean/QuiverMutation/Lin28/`.
* It improves ACCEL-R's n¹³X² (Lean) to linear in X.
* X = log₂(H₀/h_min) includes the normalization, consistent with R33.

## RN Theorem N: descent in 3·10⁷·n⁶·(X+1) macro-steps (prover-logs/reduce-n-power.txt; checked by hand 2026-11-30)

**Answers PROVER-PROMPT-NEXPONENT.md completely.** The exponent of n drops from 17 to 6, and the bound stays linear
in X.

**Changes to the R28 strategy.**
* *Batched witnessed folding.* Each round fires every currently positive pivot J. If I ∪ J is PSD, set I ← I ∪ J and
  fold over I; otherwise reset with a pattern K ⊆ I ∪ J. This gives *fairness*: every node positive at the start of a
  completed phase fires during it.
* *Phase cost 6n²:* the PSD sets of a phase are nested, and |Φ⁺| ≤ 4r² in finite type. That count uses the ADE
  classification (A: r(r+1)/2, D: r(r−1), E: ≤ 120). An affine component can never gain a neighbour in a PSD
  enlargement, so it is never reactivated.

**Changes to the proof.**
* *Strengthened causal chain:* log₂(H/h_i(t₀)) ≤ 1 + 2ΔL, with no +n. Links with a taller partner are distinct
  compressions, and each lowers L by more than 2.
* *Groups* are indexed by (ℓ, anchor, failure event) instead of (ℓ, K) episodes. There are at most 2 failure events
  per epoch per (ℓ, anchor), so g ≤ 3n³(X+1).
* *Discounted position-wise budget:* U_K/Q_ℓ is nonincreasing, Q doubles at a sign reversal and is multiplied by the
  height ratio at a compression, and U ≤ 9240·T_j with j the charge position of largest amplitude.
* *Fairness-based certificate propagation (key):* depth-d certificates C_d = 4^d·M_G, propagated along pattern
  edges, with at most 9 improvements per position. Hence at most 20n bad resets per segment. The patterns need not
  repeat.
* *Count:* ≤ 9241·(32 + log M_G + q_G) + 1 good resets per (group, charge position); 4·10⁶·n⁴·(X+1) resets in all;
  times 6n² per phase.

**Status.**
* Every lemma was checked by hand, with no gap found.
* Dependencies: (P), (F) (replaced by Lemma 2.2), PE(ii) (Lean `pe_bound`), (D) (`dominance_height`), §2.4
  (`imaginary_direction`).
* **Lean note:** Lemma 2.1 needs the ADE classification and root counts (E₈: 240 roots). The current library is
  classification-free here. Without Lemma 2.1, the (F) bound gives n⁷.

## RN5 Theorem N improved to 3·10⁷·n⁵·(X+1) (appended to prover-logs/reduce-n-power.txt; checked by hand 2026-11-30)

**Same algorithm as RN.** Only the analysis is new.
* **Grouping by reference time.** For each tracked position ℓ, group the resets by the end of the last completed
  reset of ℓ before the witness fails.
  * That time is always the last completed reset of some fold call: lower bins are frozen within a fold, a bin drop
    ends the fold, and failure cannot happen inside a completed phase.
  * Hence each position has ≤ E + 1 groups, and g ≤ 2n²(X+1). Groups no longer share an anchor.
* **Overlap ≤ n.** Overlapping groups have distinct first-reset anchors. If two shared an anchor, the earlier group's
  failure (strictly before t₂, since failures avoid completed phases) would invalidate the later group's witness.
* **Common height bound.** Apply the causal chain from the common reference time t_G: log M_G = 1 + d_G + 2λ_G, where
  d_G is the tracked root's own loss over [s_G, t_G] (counted ≤ n times by overlap) and λ_G is L's loss up to the
  next completed reset (disjoint intervals). So Σ log M_G ≤ 6n²(X+1).
* **Multi-anchor certificates.** Each reset's anchor gets a depth-0 certificate through M_G, and certificates persist
  across anchor changes. At most 20n bad resets per segment, with s ≤ 4n²(X+1) segments.
* **Totals.** N_reset ≤ 4·10⁶·n³(X+1), times 6n² per phase, gives n⁵.

**Lead toward n⁴ (correct, not yet used).** The maximum-witness lemma: the entrywise max b of nonnegative witnesses
with Gv ≤ 0 satisfies Gb ≤ 0 (and ≤ −1 on the union of supports), with b ≤ 231.

**Remaining factors.** epochs n × positions n × charge positions n × phase n².

## RN4-partial Toward n⁴: persistent folding (reduce-n-power.txt, third part; partial, 2026-11-30)

**Not a proof of n⁴.** It reduces n⁴ to a bound on the total core work: C_tot = O(n³(X+1)) would give
N_macro ≤ 21n⁴(X+1) + (16n+1)·C_tot.

**Lemmas spot-checked as correct.**
* *Safe absorption.* With core C(F) the union of all non-PSD pattern supports inside the fired set F, and T(F) the
  rest: if J ⊆ F is PSD, so is J ∪ T(F). This needs C(F) to contain *every* pattern in F.
* *Historical PSD.* The union of all sets that were ever safe during a fold is PSD.
* *Linear reactivation.* For a connected finite Q and an external pivot u with Q ∪ {u} PSD:
  Σ_{β∈Φ_Q⁺} |⟨u,β⟩| ≤ 16r. The proof: Σβ⊗β = (2|Φ⁺|/r)·I by Schur (the scalar is the Coxeter number), and the
  projection of u has norm ≤ 2.
* *Historical root budget* (plausible): ≤ 16n² root insertions into the persistent inversion potential per fold.
* *Persistent folding theorem:* N_fold ≤ 20n² + (16n+1)·(core work).

**Further results.**
* *Bounded-amplitude core budget:* with an amplitude ceiling A, the core firing amplitude totals ≤ 4621nA per fold.
* *Clipped potential:* at most 160,000n² firings of amplitude ≥ A/2.

**Open.** A multiscale core-work bound with logarithmic dependence on amplitude. The difficulty is that large
firings can reactivate small ones.

### RN4-partial, update (reduce-n-power.txt, fourth part; spot-checked 2026-11-30)
* **Persistent witness budgets (correct).** The budget is B_i = min over valid patterns K ∋ i, inside the certified
  set, of D_K = (6930 − P_K)/Q.
  * It is nonincreasing, and a firing at i lowers it by ≥ a/Q.
  * It is ≥ 4621/Q(t_G), and ≤ 9240·4⁹M_G/Q(s_G) at certification.
  * So its log-variation is ≤ 19 + log M_G + q_G, whatever the history of the minimizing witness.
* **Significant firings (correct):** firings with a/Q ≥ ε·B_i, where ε = 1/50000. There are at most
  2.3·10⁶·n³(X+1) of them.
* **Weak-set PSD (correct, key).** Within a segment Q is constant, and a weak firing that stays in the same dyadic
  level has a_i/Q ≤ 2ε·B_i ≤ 2ε·D_K. So a non-PSD pattern of weak vertices would give D_K ≤ 18480ε·D_K, which is
  impossible.
* **Forced significant neighbours; pruned weak set; PSD restoration.** External certified firings reactivate
  ≤ 16n roots each, and there are O(n³X) of them, so O(n⁴X) in total.
* **Open:**
  * finite-root insertions when weak components merge (quadratic per merge);
  * uncertified and affine weak work.
  * Idea (mine): a historical-PSD analogue for a *monotone* variant of the weak set would bound insertions by
    8n² per segment, i.e. O(n⁴X) in total.

### RN4-partial, update 2 (reduce-n-power.txt lines 2444–9387; read 2026-12-01)

**Still not a proof of n⁴.** The final reduction is N_macro ≤ 140001·n⁴(X+1) + 16n·E_tot, so n⁴ ⟸
E_tot = O(n³(X+1)), where E_tot counts the firings at newly admitted (entrance) vertices.

**Standalone lemmas, checked correct.**
* *Polynomial global witness:* every connected non-PSD symmetric GCM of rank r has b with 1 ≤ b_i ≤ 231r² and
  (Gb)_i ≤ −1 everywhere.
  * Construction: the pattern witness scaled by (d+1)², extended along shortest paths with convex weights
    (d−j+1)²; then take the entrywise maximum (the max-witness lemma).
  * It removes the 3ⁿ antidominant-weight barrier, and gives a single global deficit D(y) = 231r³ − ⟨y,z⟩.
* *Entrance-work inequality:* in a finite subsystem of rank r with initial positive pairings inside B, any positive
  firing sequence has N ≤ 16r·N_B.
  * Proof: the word is reduced; N ≤ ⟨λ_B, ρ−gρ⟩ = ⟨ρ, λ_B − g⁻¹λ_B⟩ = Σ over B-letters of coefficient sums ≤ 16r.

**Also proved, for the n⁴ program:** a subword coordinate bound for completed folds (‖vσ_i‖₁ ≤ 1 + 2𝒜³), weighted
determinant contraction, the hysteretic historical PSD lemma, persistent reservoirs, and scale-transfer budgets.

**Relevance to the cost exponent (Z⁵⁷): small.** n⁴ saves one power, in the step count. Theorem X and caching the
root approximation dominate.

**Hint for Theorem X (mine).** X is governed by the imbalance of the Perron eigenvectors. The classical bound for
irreducible nonnegative matrices, y_max/y_min ≤ (ρ/m)^{n−1}, gives log ratio O(n·log(nβ)) = O(n·s). That matches
the target, and explains the mild n-growth on path families. It is a better handle than Liouville.

## RX Theorem X (v3) refuted for the unbalanced grid (prover-response-xbound.md; verified 2026-12-01)

**The counterexample.** The complete acyclic quiver with all multiplicities 2, n ≥ 8, at the identity order (in O⁺).
* ρ > 2ⁿ, and adj(ρ⁻¹I − c) = −ρ^{2−n}·F·adj(ρI − c)·F.
* So the unbalanced λ₋ rows are ρ^{3−n} times smaller than λ₊. This was verified numerically: 2.8·10⁻²⁰ at n = 8 and
  1.3·10⁻³⁴ at n = 10.
* Hence X ≥ ⌊(n−3)/2⌋·log₂ρ − 2 ≈ n²/2 with s = 2.

**Diagnosis.** The prompt's grid, which matches the Lean decidePoly/E2E grid, used the unbalanced rows
adj(ρ⁻¹I − c). All the data came from the Python ExactOrder normalization λ₋ = ρ^{n−1}·adj(ρ⁻¹I − c) (balanced: the
same integer coefficients, reversed). On the prover's quiver that normalization gives ‖λ₋‖/‖λ₊‖ ≈ 3 and X ≈ 5.6
(n = 8) or 6.0 (n = 10).

**Fix.** XBOUND v4 states Theorem X for the balanced grid, with this counterexample as a barrier.

**Consequence for the Lean E2E.** The current grid (unbalanced) is still correct, and its caps (X ≤ log₂(n·BnC)) cover
X ≈ n²·s. But switching the grid to the balanced normalization would lower the actual X, and it is required in order
to exploit Theorem X.

## RX2 Theorem X v4 (balanced, C·n·(s+1)) refuted (prover-prompt-xbound-response-2.txt; verified 2026-12-01)

**Prover's family.** A star with m leaves plus a path of length 2m at its center, bipartite orientation, β = 1.
* Every grid ψ restricts on the even vertices to a multiple of z_E. Verified: the spread of λ₊/λ₋ on E is 1.0.
* So X ≥ log₂(z_{v₀}/z_{v_{2m}}) ≈ m·log₂ρ = Ω(n log n) at s = 1. Verified: 27.2, 41.7, 62.6 for m = 9, 12, 16.

**My follow-up families.**
* Complete core (size k, multiplicity β) plus an alternating tail of length L: X ≈ ½·L·log₂ρ with log₂ρ ≈ k·log₂β,
  so X ≈ n²s/8.
* U_k: ρ constant, X ≈ s + 2.
* X = X_start (start-vector ratio) up to 4 in every run.
* 327 random heavy quivers: X/(n·log₂(1+ρ)) ≤ 0.90.

**Lesson.** The random families never contain a long tail hanging off a heavy core, which is why they suggested X ≈ s.

**XBOUND v5.** Target X ≤ C·n·(log₂(1+ρ) + s). With log₂(1+ρ) ≤ n(½log₂n + s) (Mahler/Hadamard), steps go from
O(n¹⁰s) to O(n⁷(s + log n)), so the total cost goes from Z⁵⁷ to about Z⁵⁴.

## RX3 Theorem X proved, with one repaired input (prover-prompt-xbound-response-3.txt; checked 2026-12-02)

**Claimed result:** X ≤ 16n(log₂(1+ρ) + s) at a δ-good grid point. The rows r₊, r₋ are chosen to maximize |x_r| and
|w_r|, where x = L⁻¹y⁺ and w = L⁻¹y⁻ (normalized so that ‖y^±‖∞ = 1).

**Steps, all checked:**
1. Write adj(ρ⁻¹U₀ + U₀ᵀ) = D·y⁻(y⁺)ᵀ. The directed matrix-tree theorem, applied to diag(y⁻)⁻¹M₀diag(y⁻) (row sums zero,
   edge weights ≥ ρ⁻¹/R by the per-arrow ratios), gives D ≥ R^{−2(n−1)}.
2. With M = ρ⁻¹U + Uᵀ = LᵀM₀L, we get adj(M) = D·w·xᵀ. Then adj(ρI−c) = ρ^{n−1}D·x·(wᵀU) and ρ^{n−1}adj(ρ⁻¹I−c) =
   ρ^{n−1}D·w·(xᵀU). So the **balanced normalization carries the same scalar**, and u = b/(a·s_j²).
3. The start heights satisfy |φ_u(Le_i)|/√u ≤ n(1+β)·R·√(ab).
4. **One δ-comparison** gives max hᵢ ≤ 2J_δ ρ^{n−1} min hᵢ. The iterates Φ^kγ_i (k < n) span a space that contains y⁺
   (Cayley–Hamilton and the Perron limit), and y⁺ has full support in Γ, so some iterate meets the coordinate of max h.
5. The projective πᵢ gives φ_u(πᵢ) ≥ J_δ⁻¹√u·R^{−(n−1)}, with coefficient sum ≤ (1+R)^{n−1}, so
   min h/√u ≥ 1/(2J_δ²ρ^{n−1}[R(1+R)]^{n−1}).
6. J_δ ≤ (4n+3)Rⁿ, using (ρ−1)R^{n−1} ≥ 1.

**The broken input, which was my prompt's error.** Step 3 used |adj(ρ⁻¹I − c)ᵢⱼ| ≤ n(1+β)ⁿ, attributed to §3.9.
* Lean does not prove this. `rows_facts` bounds these entries only by cC n β, and CAP.md's X₁ is (n−1)!(2Θ)^{n−1} with
  Θ = n(1+β)ⁿ.
* Numerically the bound held in every case tested (max ratio 0.21 over 69 quivers), but it is unproved.
* **Repair:** D·a·b = max|adj(M)ᵢⱼ| ≤ (n(1+β)²)^{(n−1)/2} by Hadamard on M, whose rows have ℓ₂-norm ≤ √(4+(n−1)β²).
  This gives 2^X ≤ 2(4n+3)²·n^{(n+3)/4}·(1+β)^{(n+1)/2}·R^{7n−4}.

**Corrected theorem (X′):** X ≤ 16n·(log₂(1+ρ) + s + log₂n). With log₂(1+ρ) ≤ n(½log₂n + s), this gives
X̂ = O(n²(s + log n)).

**Consequences for the decider:**
* It must use the balanced grid and the maximizing rows, which are found by n comparisons of adjugate entries with
  exact sign queries.
* Expected machine-checked cost: about Z²⁸, down from Z⁴⁰. The entry cap size goes from Z⁷ to about Z⁴, NN from Z¹¹
  to Z⁸, queries per macro-step from Z⁹ to Z⁶, and query cost from Z¹⁹ to Z¹³.

### RN4-partial, update 3 (reduce-n-power.txt lines 9388–16628; read 2026-12-02)

**Still no proof of n⁴.** Several rounds. The last one reduces everything to one structural statement.

**Proved or claimed along the way:**
* N_macro ≤ 5300n⁴(X+1) + (16n+1)F_touch + F_far.
  * So n⁴ follows from F_touch = O(n³(X+1)) and F_far = O(n⁴(X+1)).
  * F_touch counts ordinary core firings adjacent to the reservoir; F_far counts those orthogonal to it.
* Long-affine pivot incidences sum to ≤ 300n³(X+1).
* Incompatible reactivations number ≤ 3.5·10⁷n⁴(X+1), via a "reusable witness": discard 20 events per root label.
  * This assumes **persistent PSD-hull coverage**.
* Structure:
  * the first and second boundary layers of the reservoir are forests of A₁/A₂/A₃ components;
  * R ∪ V is PSD.
* Spot-checked: the triangle witness (8,7,7; 4; 1) and the double-edge witness 9x+8z+5u+2v pair strictly
  negatively at every vertex.

**The remaining gap, in the prover's words:**

> There exists a deterministic folding order under which all expensive finite normalizations either share persistent
> PSD histories with quadratic total root-token capacity, or can be charged at linear amortized cost to globally
> counted reset events.

The witness and amplitude capacities are no longer the bottleneck.

**Value for the machine-checked cost:** one power (Z²⁸ → Z²⁷), and it would mean formalizing a new scheduling strategy.
By comparison, a polynomial entry cap (size EW from Z⁴ to Z³) is worth about three powers (Z²⁸ → about Z²⁵).
