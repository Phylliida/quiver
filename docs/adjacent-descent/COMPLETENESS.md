# Are the obtuse-shadow rules complete? A proof attempt

**Target (C).** Add stopping rules to the first-found program that return NO. On every input with a
generic beacon, the augmented run halts. Equivalently, every infinite first-found run eventually
triggers a rule.

**Verdict: not proved.** Here is what is proved, what is reduced, a reason the naive route cannot work,
and exactly what is open. The only stopping condition proved complete is still the entry cap
(CAP.md).

Notation: `h = ψ` is height; a move has mover `m`, pivot `p`, `α = A(γ_m,γ_p) ≥ 1` and new height
`|h_m − αh_p| < h_m`. `Z`, `M` and `T` are as in TERMINATION.md Theorem 5.1. "Shadow rules" are the
consequences of Lemma 6.1 (TERMINATION-PROOF.md): if some run at this order ends obtuse at `Γ`, then
`(W_U, Γ)` is a based root system and `P = {ψ > 0} = Δ_U ∩ NΓ`.

## 1. The rules, all sound (they never fire if some run at this order ends obtuse)

* **Pair.** `D(x,y) = ψ(x)² + ψ(y)² − A(x,y)ψ(x)ψ(y) ≤ 0` for two real roots, in particular two state
  vectors. Proved in PAIR-RULE.md, via Dyer's canonical simple system of `⟨s_x,s_y⟩`.
* **Null pair (new).** For state vectors with `A(x,y) = 2`, let `δ = ±(x − y)`, with the sign chosen so
  that `ψ(δ) > 0`. Fire if two such vectors, collected over the whole run, have `A(δ,δ') > 0`.
  *Proof.*
  1. In the obtuse case, `δ` is a positive multiple of the null root `ξ₁ + ξ₂` of the affine dihedral
     subgroup `⟨s_x,s_y⟩` (Dyer).
  2. It is the limit of the positive roots `(ξ₁ + kδ)/k`, so `δ` lies in the closed imaginary cone `Z̄`
     (Dyer–Hohlweg–Ripoll, arXiv:1303.6710: `Z̄` is the cone over the limit roots; Dyer, arXiv:1210.5206, Thm 6.3: `Z(W') ⊆ Z(W)`).
  3. `A ≤ 0` on `Z̄ × Z̄`. For `z ∈ K` (the fundamental set) and `z' ≥ 0` we have
     `A(z,z') = Σ z'_i A(z,α_i) ≤ 0`. Then use `W`-invariance and `Z = W·K` (Kac, Ch. 5). ∎

  Data (`nullpair_rule.py`): fires on D (step 2), D″ (1), E (3) and U10 (155); not on D′ or U8 in
  300 steps; never on the 200 YES runs.
* **Tri** (no rank-1 triple) and **R3** (semidefinite null subset): TERMINATION-PROOF.md §6.

The general principle behind the last two rules: vectors certified to lie in `Z̄`, namely the
isotropic rays of pairs with `|A| ≥ 2` oriented by `ψ`, must have `ψ > 0` and pairwise `A ≤ 0`. Pair is
the first condition on a single pair; Null pair is the second across pairs.

## 2. Per-move lemma and the `Z = ∅` reduction (proved)

**Lemma 2.1.** Suppose Pair does not fire on the pair `(m,p)` of the current state. Then the move has
`α ∈ {1,2}`, or it has `α ≥ 3`, `h_m > μ₊(α)·h_p` and a decrease `≥ √5·h_p`. Here
`μ₊ = (α + √(α²−4))/2`.

*Proof.*
1. Admissibility gives `t = h_m/h_p > α/2 > 1 > μ₋`.
2. `D > 0` means `t² − αt + 1 > 0`, so `t > μ₊`.
3. If `t ≥ α`, the decrease is `αh_p`.
4. If `μ₊ < t < α`, the decrease is `(2t − α)h_p > (2μ₊ − α)h_p = √(α²−4)·h_p ≥ √5·h_p`. ∎

**Theorem 2.2.** In an infinite run with `Z = ∅` in which Pair never fires, there is a time after which
every move is one of:
* `α = 1` with `h_m < h_p < 2h_m`;
* `α = 2` with `h_p < h_m < 2h_p`.

In both cases the decrease tends to 0.

*Proof.*
1. Heights decrease monotonically to `L_i ≥ L_min > 0`, and the total decrease is finite.
2. The moves with `α ≥ 3` decrease the total by `≥ √5·L_min` each (Lemma 2.1), so there are finitely
   many.
3. The moves with `α = 1, h_m ≥ h_p` and with `α = 2, h_m ≥ 2h_p` decrease it by `≥ L_min` each, so
   there are finitely many of these too. ∎

## 3. The regimes

| regime (T-Thm 5.1 / Thm 3.3) | status |
|---|---|
| `|Z| = 2` | **complete**: `D = 0` on the `Z`-pair (R1) |
| `|Z| ≥ 3`, semidefinite | **complete**: R3 (Thm 3.1). Also exact ties `ψ(x) = ψ(x + Nδ)` give `D = 0` |
| `Z = ∅`, infinitely many `α ≥ 3` moves | **complete** (Theorem 2.2) |
| `Z = ∅`, eventually only `α = 2` | partial (§3.1) |
| `Z = ∅`, `α = 1` moves involved | **open** |
| `|Z| ≥ 3`, indefinite | partial (§3.2) |

### 3.1 `Z = ∅`, `α = 2` overshoots

* Each late move has null vector `δ_t = ±(γ_m − γ_p)` with `ψ(δ_t) = h_m − h_p → 0⁺`.
* Only finitely many distinct `δ_t` could repeat infinitely often, since a fixed `δ` would force
  `ψ(δ) = 0` and the move would not be a strict decrease. So `|δ_t| → ∞`.
* If two of them have `A(δ_s, δ_t) > 0`, the Null-pair rule fires.
* So the open case is: all late `δ`'s are pairwise `A ≤ 0`, i.e. they are "consistently imaginary".
  * The explicit witness `D(x + kδ_s, x' + k'δ_t) < 0` exists when `ψ(δ_s)ψ(δ_t)` is small compared
    with the heights. Note that `x + kδ` is a real root for every `k`.
  * Controlling the cross terms `A(x,δ_t)` and `A(δ_s, x'_t)` as `x'_t → ∞` is not done.
* If the `δ_t` span a totally isotropic sublattice, its rank is at least 2. That needs Witt index ≥ 2,
  so it is impossible for Lorentzian `A`.

### 3.2 `|Z| ≥ 3`, indefinite: a witness exists in rank 3

Let `M` be Lorentzian of rank 3, carry a based root system, and let `Λ` be its limit set, which is a
subset of the light-cone circle. `ψ|_M` vanishes at some `v ∈ Λ` (T-Thm 5.1(c)).
* **`ψ` takes both signs on `Λ`.** Dihedral limit roots are dense in `Λ` (DHR; *to be checked*). So
  some dihedral pair has its two isotropic rays on opposite sides of `ker ψ`, and `D < 0`.
* **`ψ ≥ 0` on `Λ`.**
  * If `v` is a gap endpoint: for a rank-3 reflection group, gap endpoints are the endpoints of axes of
    `s_xs_y`, that is, dihedral limit roots. Then `D = 0` for that pair.
  * Otherwise `v` is approached from both sides. The only supporting line at `v` is then the tangent,
    so `ψ_M adj(A_M) ψ_Mᵀ = 0`.
  * That is a quadratic equation in `s²` over `Q(ρ)`. At `s² = 2^{1/(n+1)}` it fails unless
    `[Q(ρ,s²):Q(ρ)] ≤ 2` or the degenerate case `λ₊|_M ∥ λ₋|_M` holds.

**Gaps.**
* This is existence only: the witness is some root pair of `M`, which need not be a state pair. The
  rule as programmed checks state pairs. In the data the firing pairs are a block vector against an
  outside vector, which this argument does not explain.
* Higher rank or higher signature `M`, and `M` without a based root system (possible for NO inputs),
  are not covered.

## 4. Why `(U, ψ)` alone cannot give completeness

Take a rank-one (Markov) block with `K = ψ(W) ≠ 0` and `ψ` injective on the radical.
* The vectors `g + r`, for `r` in the radical, give infinitely many real roots of bounded height, so
  `R_H = ∞`.
* Every root pair in the block has `A = ±2` and `D = (h ∓ h')² > 0`. So no pair or null-pair witness
  exists in the block.
* The first-found run still halts there (Thm 4.2).

So "`R_H` infinite ⇒ some witness" is false. A completeness proof must combine witnesses with the
first-found dynamics, in line with TERMINATION-PROOF.md §7.

## 6. Progress, round 2

### 6.1 `Z = ∅` must be driven by `L ≠ ∅` moves at the front (proved)

**Lemma 6.1 (loaded pairs).** Take an infinite first-found run with `Z = ∅` in which Pair is silent.
After the time of Theorem 2.2, every move lands its pair at positions `(q,q+1)`, with `q = a + |L|`.
Right after the move, that pair is **loaded**: it is admissible, and any uninterrupted continuation of
first-found at that pair lowers the total height by `≥ L_min − o(1)`.

*Proof.* Overshoot plus sign normalization makes the new Gram entry `+α`, and the two vectors are
consecutive, so they are wiggle-adjacent.
* **`α = 1`.** The heights are `(h_p − h_m, h_p)`, with `h_p ≈ 2h_m`. The only admissible move is "`p`
  through `v`", with decrease `h_p − h_m ≈ L_m`.
* **`α = 2`.** The heights are `(h_p − g, h_p)`. The admissible move continues the translation by `δ`,
  each step lowering the total by `2g`. Run to its end, the translation lowers it by about
  `2(h_p − g) ≥ L_min`. ∎

**Corollary 6.2.** In that regime:
* every move happens at a pair `(a',b')` with `a'` at most the first loaded position, and strictly
  smaller when that pair came from an `α = 1` move;
* with Lemma 4.1 (positions `< a*` frozen, pairs `(a',·)` with `a' < a*` never admissible), every late
  move at `(a*, b)` has `L ≠ ∅`.

For the second point: with `L = ∅` the move would load `(a*, a*+1)`. An `α = 1` move would then
force a move at `a' < a*`, and an `α = 2` move would run its translation uninterrupted. Both are
contradictions.

This sharpens Lemma 4.4. Before, a `Z = ∅` regime needed "`α ≥ 3` at the front, or `L ≠ ∅`". With
Pair silent it needs **infinitely many `L ≠ ∅` moves at `(a*, ·)` with `α ∈ {1,2}`, each sliding a new
vector `ℓ₀` into position `a*`.** What remains is the combinatorics of these moves.

### 6.2 The growth mechanism: why the data fire on "block vector × outside vector"

**Lemma 6.3.**
* Let `γ_t` be the vectors of one particle, with `|γ_t| → ∞` along a subsequence, `γ_t/|γ_t| → v`
  (isotropic, `ψ(v) = 0`), and `ψ(γ_t) ≥ c > 0`.
* Let `w` be any real root with `A(w,v)·ψ(w) > 0`.

Then `D(w, γ_t) → −∞`. So Pair, applied to the root pair `(w, γ_t)`, eventually fires.

*Proof.* `A(w,γ_t) = |γ_t|(A(w,v) + o(1))` and `ψ(γ_t) ∈ [c, H]`, so
`D = ψ(w)² + ψ(γ_t)² − A(w,γ_t)ψ(w)ψ(γ_t) ≤ O(1) − c|γ_t|(A(w,v)ψ(w) + o(1))`. ∎

**Corollary 6.4 (`Z = ∅`, conditional).** Every `Z = ∅` run has such a `γ_t`, with `c = L_min`. So
Pair, run against a fixed finite test set of real roots (for example `±e_i` together with the vectors
seen so far), is complete on `Z = ∅` whenever
* (Z1) `Av ≠ 0`, and
* (Z2) some test root `w` has `A(w,v)ψ(w) > 0`.

(Z2) fails only if `ψ(w)` and `A(w,v)` have opposite signs, or one vanishes, on every test root. That
is a "two functionals in opposite quadrants on all roots" condition. It is not excluded yet.

In regime (d) the same computation gives `D(w,γ_t) ≈ ψ(w)² − |γ_t|ψ(γ_t)·A(w,v)ψ(w)`. So Pair fires
when `|γ_t|ψ(γ_t)` grows, and may not when it stays bounded. The size of `|γ|·ψ(γ)` for roots
approaching `v` depends on how they approach it:
* `~ 1/|γ|` for dihedral or hyperbolic limit roots;
* `O(1)` for conical limit points;
* `~ |γ|` for parabolic points.

### 6.3 Where this leaves the proof

* **`Z = ∅`.** Two independent ways to finish:
  * (i) the combinatorics of `L ≠ ∅` front moves (Cor. 6.2);
  * (ii) the sign conditions (Z1)/(Z2) (Cor. 6.4).

  Either one would close the regime.
* **(d).** Lemma 6.3 plus §3.2 suggest the true dividing line is the approach type at `v`. Closing
  this needs limit-set geometry of the reflection group of `M`, which may not be a Coxeter group for NO
  inputs.

## 7. Round 3: impossibility attempt for `Z = ∅` with only `α ≤ 2` (not closed)

Facts established along the way:
* **`α = 2` moves fix the null vector.** An overshoot `(x,y) → (2y − x, y)` sends `δ = x − y` to `−δ`.
  Every further step at that loaded pair costs exactly `2ψ(δ)`. Run to its end, the translation costs
  `≈ 2h ≥ 2L_min`.
* **Structure of front moves.** Take a front move at `(a*, b)` with `L ≠ ∅` and front vector `x`.
  * Every `ℓ ∈ L` has `χ(x,ℓ) = χ(ℓ,x) = 0`.
  * The new front vector `ℓ₀` is therefore χ-orthogonal to the old one in both directions.
  * The front triple `(x, ℓ, y)`, with `G_{ℓy} = β ≠ 0` and `α ∈ {1,2}`, is Lorentzian unless
    `α = |β| = 1`. Its determinant is `−2` or `−8`.
* **Active suffix of length 3.** Here the regime is impossible.
  * After the front move the order is `(ℓ, v, x)` with `G_{ℓx} = 0`.
  * A front move at `(ℓ, v)` has `L = ∅`, which is excluded.
  * `(ℓ, x)` is not wiggle-adjacent, since `ℓ ≺ v ≺ x`.
  * So only the loaded pair is left, a contradiction (Cor. 6.2 and the fact above about `α = 2`).
  * A general proof needs the `R` block to sustain the front.

**Why the sign route (Z2) is subtle.** Write `γ = |γ|(v + ε)`, so that `A(γ,v) = 1/|γ| − |γ|·A(ε,ε)/2`.
* A transverse approach to `v` (`ε` spacelike) makes `A(γ,v) < 0`. So the particle's own vectors,
  and reflections `s_γ(e_k)`, satisfy `A(w,v)ψ(w) ≤ 0`, consistent with (Z2) failing.
* (Z2) needs roots that approach `v` from the timelike side. Whether they exist is a second-order
  property of the approach.
* If the approach directions span the tangent space at `v`, failure of (Z2) forces
  `ψ ∝ −A(·,v)`. That is tangency, an algebraic coincidence excluded at the algebraic `s`.

Both routes reduce to the same unknown: **how the vectors approach the limit direction `v`.** This
is the point where numerics should guide the next step.

## 8. Round 4: targeted numerics, then a step toward impossibility

### 8.1 Targeted search (`front_pattern.py 1 100000 3000 150`, 71 s)

Setup: 100 000 random `U` (n = 4–6) seeded with the front pattern (`G₀₁ = 0`, `G₀₂ ∈ {1,2}`,
`G₁₂ ≠ 0`), random generic `ψ`, first-found, cap 3000 steps.

Results:
* 99 975 runs halted.
* Only 29 had three or more `L ≠ ∅` front moves, and the pattern never sustained itself.
* All 25 runs that hit the cap are **single pure `α = 2` translations**:
  * a constant decrease `2ψ(δ)` per step, with `ψ(δ) ~ 10⁻⁴` caused by near-ties in the random `ψ`;
  * `L = ∅` throughout;
  * at most `H/(2ψ(δ)) ≤ 10⁵` steps left, so finite.
* No `Z = ∅` run (infinitely many moves with decreases tending to 0) appeared.

### 8.2 Bounded positive pairings (proved)

**Lemma 8.1.** Late in a `Z = ∅` run in which Pair is silent, every positive pairing between state
vectors satisfies `A(γ_i,γ_j) < K := H/L + L/H`. Here `H` is the initial maximum height and
`L = L_min/2`.

*Proof.* Heights lie in `[L, H]`, so `ψ_i/ψ_j + ψ_j/ψ_i ≤ K`. Then `A_ij ≥ K` gives
`D_ij ≤ ψ_iψ_j(K − A_ij) ≤ 0`, which is a firing. ∎

**Corollary 8.2 (translations are directed).** Consider a translation in that regime, with direction
`δ` and pair vectors `a + kδ`. Every state vector `r` with `A(r,δ) > 0` makes `A(r, a+kδ)` exceed `K`
within `K/A(r,δ)` steps. So such a translation is cut off after boundedly many steps. A long
translation needs `A(r,δ) ≤ 0` for every state vector `r`.

**Invariant.** If `A₀ = U + Uᵀ` is invertible, then `h(t)ᵀ A(t)⁻¹ h(t) = ψᵀ A₀⁻¹ ψ` is constant along
the run, where `h(t) = C(t)ψ` and `A(t) = C(t)A₀C(t)ᵀ`. Lemma 8.1 bounds the positive entries of
`A(t)`, while the vectors are unbounded. So the growth has to happen in the negative entries.

## 9. Round 5: the triple signature rule (TS), proved sound, catches every known loop

**Theorem 9.1 (TS).** Let `x, y, z` be linearly independent real roots, for example three state
vectors, such that `A` restricted to `span(x,y,z)` has **exactly one positive eigenvalue**. Then no
run at this order ends obtuse. So TS is a sound NO rule.

*Proof.*
1. Suppose some run ends obtuse. By Lemma 6.1(a), `(W_U, Γ)` is a based root system and
   `P = {ψ > 0}` is a positive system.
2. Dyer: the reflection subgroup `W' = ⟨s_x,s_y,s_z⟩` has a canonical simple system `Ξ ⊂ P` with
   `A(ξ,ξ') ≤ 0` for distinct `ξ, ξ'`, and `Δ(W') ⊂ cone(Ξ)`.
3. Since `x, y, z ∈ ±cone(Ξ)` and every root of `W'` lies in `span(x,y,z)`, the set `Ξ` spans that
   3-dimensional space. So `Ξ` contains three linearly independent roots.
4. If the form has one positive eigenvalue, write `A(u,u) = a·u₁² − Σ_{j≥2} b_j u_j²` with `b_j ≥ 0`.
   The vectors with `A(u,u) > 0` form two components, according to the sign of `u₁`.
5. Within one component, `A(u,u') ≥ a·u₁u'₁ − (Σb_ju_j²)^{1/2}(Σb_ju'_j²)^{1/2} > 0` (reverse
   Cauchy–Schwarz).
6. Every `ξ ∈ Ξ` has `A(ξ,ξ) = 2 > 0`, and elements of `Ξ` pair `≤ 0`. So each component contains at
   most one element of `Ξ`, giving `|Ξ| ≤ 2`. This contradicts step 3. ∎

**Remarks.**
* For three state vectors, Lemma 6.1(c) gives the same conclusion directly. An acyclic Tits form
  `2I − N` of rank 3 has `ν₂(N) ≤ 0`, because `tr N = 0` and Perron–Frobenius gives `ν₁ ≥ |ν₃|`.
  So it has two eigenvalues `≥ 2`.
* TS contains Tri as the rank-one case `(1,0,2)`. It also covers the signatures `(1,2)` and `(1,1,1)`.
* Signature (1,2) is exactly the regime of V0's Theorem 1 and of its Vieta cascades. TS stops those
  instantly, **at any `s`**, without Schmidt's theorem.
* The test costs `O(n³)` exact integer checks per step: count the sign changes of the characteristic
  polynomial of each 3×3 Gram.

**Data** (`triple_signature_rule.py`, default `s`, 120 digits):

| loop | D | D′ | D″ | E | U8 | U10 |
|---|---|---|---|---|---|---|
| TS fires at step | 0 | 0 | 0 | 0 | 9 | 15 |

It fires on all six known loops, including D′, which Pair misses, and U8, which Tri misses. It never
fires on the 200 YES runs, all of which end obtuse.

**What TS removes from the open list.** In regime (d), every `Z`-lattice with `p ≤ 1` now triggers
TS on a `Z`-triple. The remaining cases are:
* `|Z| = 3` with `M` of signature `(2,1)`;
* `|Z| ≥ 4` with `p(M) ≥ 2`, indefinite;
* `Z = ∅`.

**First look at `(2,1)`, `|Z| = 3`.**
* In the `H²` model, `ψ|_M` is the geodesic `g_ψ`. Small heights mean the mirrors cross `g_ψ` almost
  perpendicularly while running off toward the endpoint `v`.
* `det A_M` is fixed. Writing `z_i = a_i x̂' + w_i` with `w_i ∈ ker ψ`, it equals
  `−(Σ_cyc ω(w_i,w_j) h_k / |x'|)²`. This gives the **conservation law**
  `|Σ_cyc ω(w_i,w_j)·h_k| = |x'|·√|det A_M|`, where `ω(w_i,w_j) ≈ 2 sinh(τ_j − τ_i)`.
* Among three orientations two agree (pigeonhole again). So some pair is nested, with
  `A ≈ 2cosh(Δτ)`.
* The two large terms of the conservation law cancel exactly when that nested pair has `D → 0`. So the
  sign of `D` on the nested pair decides the case. *Unfinished.*

## 10. Round 6: infinite runs have unbounded Gram matrices

**Lemma 10.1 (finitely many Grams ⇒ finite run).** Hypothesis (R1): the Perron factor `f` of `χ_c` is
irreducible and palindromic, and `ρ^{±1}` are its only roots off the unit circle (`f` is a Salem
polynomial or has degree 2).

Under (R1), a run under any rule whose states take only finitely many χ-Gram matrices is finite. So
every infinite run has `sup_t max_{a<b} |G_ab(t)| = ∞`.

*Proof.*
1. Suppose the Gram `G*` occurs infinitely often. Two states with the same χ-Gram differ by
   `x ↦ xX`, where `X ∈ Aut(Zⁿ, χ)`: from `C₁UC₁ᵀ = C₂UC₂ᵀ` we get `C₁ = C₂X` with `XUXᵀ = U`.
2. Serre duality `χ(x,y) = −χ(y,Φx)` determines `Φ` from `χ`, so `X` commutes with `Φ`.
3. Then `λ₊∘X = κλ₊` and `λ₋∘X = κ'λ₋`.
4. `X` preserves χ, and `W_K = ker f(Φ)` is χ-orthogonal to the other isotypic parts. So
   `X|_{W_K} = q(Φ)`, with `κ = q(ρ)` and `κ' = q(ρ⁻¹) = σ(κ) = 1/κ`.
5. Hence `κ` is a unit of an order in `K = Q(ρ)` with `κσ(κ) = 1`. That group has rank
   `a + c₊ = 1` under (R1). So the values `|κ|` form a discrete subset of `(0,∞)`.
6. The heights of the state `C*X` are `sκλ₊(C*_i) + λ₋(C*_i)/(sκ) ∈ (0, H]`. As `κ → ∞` or
   `κ → 0` some height leaves `(0, H]`, because `λ₊` and `λ₋` are nonzero on the basis `C*`. So
   `|κ|` lies in a compact interval, and only finitely many values occur.
7. Equal `κ` gives equal heights on `C*`, hence equal total height. Strictly decreasing total height
   allows at most one such state.
8. So finitely many states have Gram `G*`, contradicting step 1. ∎

**Consequence for `Z = ∅`.**
* With Pair silent, positive pairings are `< K` (Lemma 8.1). So the unbounded entries are
  **negative pairings**, `A(γ_i,γ_j) → −∞` along a subsequence.
* Such configurations are locally YES-like:
  * a pair with `A(x,y) = −N` has `D = h_x² + h_y² + N h_x h_y > 0`;
  * a triple with all pairings `≤ −N` has `det < 0` and `p = 2`.

  So no pair or triple rule can see them. A proof for this regime has to use the dynamics: the
  overshoot moves with `α ≤ 2` that create the negative growth (Cor. 6.2).

**Consequence for regime (d).** Theorem 3.1 obtained "semidefinite" from bounded `Z`-Gram data.
Lemma 10.1 shows that the whole Gram is unbounded in every infinite run.

## 11. Round 7: with Pair silent, admissibility is combinatorial

**Lemma 11.1 (no stuck pairs).** Suppose Pair does not fire at a state and `ψ` is generic. Then a
wiggle-adjacent pair `(a,b)` with `G_ab > 0` always has a decreasing move.

*Proof.*
* With `α = G_ab`, having no decreasing move means `αh_a ≥ 2h_b` and `αh_b ≥ 2h_a`. That forces
  `α ≥ 2` and `t = h_b/h_a ∈ [2/α, α/2]`.
* `α = 2` forces `t = 1`. Then `D = (h_a − h_b)² = 0`, and Pair fires.
* For `α ≥ 3`, `[2/α, α/2] ⊂ [1/μ₊, μ₊]`, so `D ≤ 0`, and Pair fires. ∎

**Consequences.**
* While the rules are silent, first-found picks **the first wiggle-adjacent pair with `G > 0`**. Heights
  only decide which of the two vectors moves, and whether the move overshoots. An overshoot leaves its
  landing pair with `G = +α` (admissible); a non-overshoot leaves `G = −α`.
* A stall with Pair silent means every wiggle-adjacent pair has `G ≤ 0`. That is "obtuse on the Hasse
  diagram", and it can be strictly weaker than obtuse.
* In the `Z = ∅` regime (late moves are all overshoots), every move leaves a positive pair at its
  landing. After an `α = 1` move that pair may never be the first positive pair, since its move would
  lower the total by `≈ L_m`. So a positive wiggle-adjacent pair must exist lexicographically before
  it. Sustaining this is the combinatorial core of `Z = ∅`.

## 12. The `(2,1)`, `|Z| = 3` case as a three-body system (setup for a proof)

Take coordinates `z_i = a_i x̂' + w_i`, with `a_i = h_i/|x'|` and `w_i` in the `(1,1)` plane `ker ψ`.
In the isotropic basis `(v, v')` of that plane, `w_i ≈ ε_i(e^{τ_i} v + e^{−τ_i} v')`. Then:
* `A(z_i,z_j) ≈ 2ε_iε_j cosh(τ_i − τ_j) + a_ia_j`.
* So a positive pairing needs the same **branch** `ε`. A move has `α = 2` only when
  `|Δτ| ≈ |a_i − a_j|`, and `α ≥ 3` otherwise.
* **Pair silent ⇔ `|log h_i − log h_j| > |τ_i − τ_j|`** (to first order) for every same-branch pair.
* **A move `m` through `p`** reflects the position, `τ_m ↦ 2τ_p − τ_m`. An overshoot keeps the branch;
  a non-overshoot flips it.
* **Conservation law (§9):** `|Σ_cyc ε_iε_j sinh(τ_i − τ_j)·h_k| = const > 0`.
* Of the three branches, two agree (pigeonhole).

What is still needed: a potential showing that this three-body system cannot run forever with
`log h → −∞` under the first-found order. *Open.*

**Lead for `(2,1)`, `|Z| = 3` (worked out heuristically, not rigorous).**
* **Orientation parity.** With `S := Σ_cyc ε_iε_j sinh(τ_i − τ_j)h_k ∝ det(z₁,z₂,z₃)` (exactly, through
  the decomposition `z = a x̂' + w`), let `Ξ := sign(det)·ε₁ε₂ε₃`. Then `Ξ` **flips at every `Z`-move**:
  * an overshoot multiplies `det` by `−1` and keeps the mover's branch;
  * a non-overshoot keeps `det` and flips the mover's branch (`s_p` reverses `g_ψ`).
* **`D` is tied to `det`.** Take branches `(+,+,−)`, the same-branch pair `(1,2)` at bounded separation
  `δ = τ₂ − τ₁`, and particle 3 far away (`τ₃ → ∞`). The conservation law forces
  `h₁/h₂ = e^{δ} + 2e^{τ₂−τ₃}S/h₂`, and then `D₁₂ ≈ 4h₂ e^{τ₂−τ₃} S sinh δ`. So Pair silence pins
  `sign(S) = sign(δ)` in that configuration.
* **Only `(1,2)` can move then.** Opposite-branch pairings are negative, so every move happens inside
  `L₁₂`, where `D₁₂` is conserved and positive and the windows are finite.
* A branch therefore has to flip (a non-overshoot), and that flips `Ξ`. The hoped-for contradiction is
  that the parity cannot satisfy the sign constraints of every configuration the run revisits. This
  needs a full case analysis (branch patterns × orderings, with error terms).


## 13. All fast rules together (`allrules_check.py`, default `s`, 120 digits, cap 3000)

The rules checked are Pair (state pairs), Null pair (archive of null vectors) and TS (state triples).

| set | outcome |
|---|---|
| 129 stored suspects | 123 halted, a rule fired first · 4 hit the cap, caught at steps 0–25 · 2 halted, no rule fired (short runs) |
| 200 YES runs | 200 obtuse, **no rule ever fired** |

On every run of 600 steps or more, the first firing comes at step ≤ 25, and usually at step 0–2. TS is
usually first. The exception is U9 (1177 steps), where Pair and Null pair fire at step 0 and TS only at
1176.

## 14. Round 8: regime (d) with a bounded `Z`-Gram forces tangency

**Lemma 14.1.** Take an infinite run (any rule, any `s`) with `|Z| = k ≥ 2`, a `Z`-lattice `M`, and
`A_M` nondegenerate. Suppose the `Z`-Gram `G_Z(t)`, the χ-Gram of the `Z`-vectors in position order,
takes only finitely many values. Then `Q*_M(ψ|_M) := ψ_M A_M⁻¹ ψ_Mᵀ = 0`, i.e. `ker ψ|_M` is tangent
to the light cone of `M`.

*Proof.*
1. Some `G*` recurs at times `t_k`. Then `z(t_k) = z(t₀)·X_k` with `X_k ∈ Aut(M, χ_M)`, as in
   Lemma 10.1.
2. `X_k` preserves `A_M`, so it preserves `Q*_M` on `M*`.
3. `(ψ∘X_k)(z_i(t₀)) = h_i(t_k) → 0`, so `ψ∘X_k → 0`.
4. Hence `Q*_M(ψ|_M) = Q*_M(ψ∘X_k) → 0`. ∎

This generalizes the idea of Theorem 3.1: there, a bounded Gram gave `ψ((1−c_M)M) = 0` in the
semidefinite case; here it gives tangency in the nondegenerate case.

**At the algebraic `s`.** `Q*_M(ψ_s) = s²Q*_M(λ₊) + 2B_M(λ₊,λ₋) + s⁻²Q*_M(λ₋)`. When
`[Q(ρ,s²):Q(ρ)] ≥ 3`, its vanishing forces all three coefficients to vanish. So
`span(λ₊|_M, λ₋|_M)` is totally `Q*_M`-isotropic.
* If `min(p,q) ≤ 1` for `M`, this forces `λ₊|_M ∥ λ₋|_M`. The Galois involution `ρ ↦ 1/ρ` then
  confines `λ₊(M)` to a `K⁺`-line, which needs `rk M ≤ [K⁺:Q]`. This is the degenerate case. It is
  not excluded, but it is an exact coincidence.
* (For the global form, `Q*(ψ) = 2B(λ₊,λ₋) > 0` by the sign rule. So tangency never happens on all of
  `Zⁿ`.)

**Reduction of (d).** An infinite run in (d) that avoids the degenerate coincidence must have an
**unbounded `Z`-Gram**, while the `Z`-heights go to 0.
* A positive `Z`-pairing `A_ij → +∞` makes Pair fire unless `|log(h_i/h_j)|` keeps pace with it (in
  `(2,1)`, `> |Δτ|`).
* Negative `Z`-pairings are invisible to the pair and triple rules (§10).

## 5. Summary (updated through §22, 2026-11-24 ~15:05)

**Rules.** All are sound: they never fire if some run at the order ends obtuse.
* **Pair** (`D ≤ 0`).
* **TS**: three roots spanning a space with one positive eigenvalue.
* **ICC**: imaginary vectors `x + y` from pairs with `A ≤ −2`, and oriented null vectors from pairs with
  `A = 2`; fire if two of them pair positively (Dyer, arXiv:1210.5206, Thm 6.3).
* Null pair ⊂ ICC, Tri ⊂ TS, and R3.
* Entry cap: the only proved *complete* condition. PATCH-PROPOSAL.md packages Pair + TS + cap, with
  ICC optional.

**Proved coverage** (patched program; any `s` unless stated; (R1) = Salem or quadratic `ρ`).

| regime | covered by |
|---|---|
| `|Z| = 2` | Pair (`D = 0`) |
| semidefinite `Z` | R3 (Thm 3.1) |
| `Z`-lattice with `p ≤ 1` | TS (§9) |
| `Z = ∅` with infinitely many `α ≥ 3` moves | Pair (Thm 2.2) |
| **all of `Z = ∅`** | Pair + ICC + (R1) (**Thm 20.1**, any move rule; via level induction on `L_rL_s` and Lemma 10.1) |
| any regime with a bounded Gram | Lemma 10.1 (R1); with a bounded `Z`-Gram, Lemma 14.1 (tangency, exact algebraic) |

**Open.**
* Regime (d) only: `|Z| ≥ 3`, with an indefinite `Z`-lattice of `p(M) ≥ 2` and an unbounded `Z`-Gram
  (Lemma 14.1), plus the exact degenerate coincidences of Lemma 14.1. The smallest case is `(2,1)`
  with `|Z| = 3`; the orientation-parity lead is in §12.
* `Z = ∅` when (R1) fails (`ρ` not Salem or quadratic). Note that (R1) fails for all known loops
  (they are caught by TS anyway); see the caveat in §20.
* **Not complete for arbitrary `ψ` (§22).** An explicit periodic cascade on the ideal `(2,2,2)`
  triangle block, with `ψ ∈ Q(√5)` (tangency plus a rational kernel vector), evades Pair + TS + ICC.
  For the user's program it would need a degenerate `s`-independent coincidence on a rank-3 block with
  `V ≠ 0`; whether that occurs is open.
* **Revised conjecture.** Complete when `V = 0` (with (R1) for `Z = ∅`). On the `(2,1)` cascades with
  unbounded Gram that were found, ICC fires `ψ`-independently mid-cascade (§21).
* In every case the entry cap still guarantees halting.

**Data.**
* Pair, TS and ICC never fire on the 200 YES runs.
* Every long run among the 129 stored suspects is caught by step 25. ICC and TS catch all six
  certified loops by step 13.
* About 2·10⁶ adversarial runs found no evader. Every long run seen is a finite near-tie translation.

## 15. Roadmap for closing the gap (written 2026-11-24, end of the autonomous session)

The proved reductions all land on the same object: **first-found dynamics that keep producing
unboundedly negative pairings while every local shadow test stays silent.** Three attacks look
viable.

1. **`Z = ∅` via translations and zero-crossings.**
   * With Pair silent, every long `α = 2` translation in direction `δ` has `A(r,δ) ≤ 0` for every state
     vector `r` (Cor. 8.2). So all pairings with the translated vectors are non-increasing.
   * A translation can only be interrupted when such an entry hits exactly 0. That breaks a precedence
     chain and makes an earlier positive pair wiggle-adjacent (Lemma 11.1).
   * Each entry crosses 0 at most once per translation. Candidate potential: the number of pairs with
     `G ≥ 0`, which translations never increase.
   * Missing: control of the `α = 1` moves (`b ← a − b`), which can raise pairings.
2. **Invariants of the active suffix.** The coefficients of the characteristic polynomial of `c_M`
   (for `M` the active suffix lattice of Lemma 4.1) are fixed polynomials in the Gram entries. One
   example is `tr c = −m + Σ G_ij² − Σ G_ijG_jkG_ik + …`.
   * In rank 3 this is the Markov form `x² + y² + z² − xyz`. With positive entries `< K` it forces
     exactly two large negative entries sharing an index; TS stays silent then iff the triple invariant
     is `≥ 4`.
   * Missing: the analogous structure statement in rank `≥ 4`, combined with the TS and Pair
     constraints on every sub-triple and pair.
3. **Diophantine (V0-style).** Late null vectors `δ_t` with `ψ(δ_t) → 0` approximate an isotropic
   direction `v ∈ ker ψ`.
   * When `v` is quadratic over `Q`, it is badly approximable, so `ψ(δ_t) ≥ c > 0`: a contradiction.
   * In general `v` is algebraic over `Q(ρ, s)`, and Schmidt's subspace theorem only gives
     `ψ(δ_t) ≥ |δ_t|^{−ε}`. This is the same obstacle as in V0's Theorem V.

Engineering:
* The patch in PATCH-PROPOSAL.md is already sound and always halts.
* The fast rules have only ever fired early; the cap has never been reached.
* Formalizing the soundness of Pair and TS in Lean needs Lemma 6.1 (Igusa–Schiffler + Crawley-Boevey
  + Ringel). The rest is elementary linear algebra.

## 16. Adversarial search for evaders of Pair + TS (`evader_search.py`, 4 × 150 s)

Setup:
* random `U` (n = 4–7, entries up to `±4`) and random generic `ψ`;
* near-ties `|ψ_i| ≈ |ψ_j|` or `≈ 2|ψ_j|` skipped (about 1.05·10⁶ draws);
* first-found with float heights, cap 3000.

Results:
* About **2.1·10⁶ runs** were tested. About 2.12·10⁶ had a rule fire, and about 2.9·10⁵ halted with
  no firing.
* Three runs reached the cap with no firing. Rerunning them with `ψ` rounded to 4 decimals and a cap
  of 40 000:
  * one halts at step 4140, and the rules fire at 4137;
  * one halts at step 6;
  * one halts at step 3987.
* The two long ones are single **`α = 2` translations** along a null vector `δ` with
  `ψ(δ) ≈ 2–3·10⁻⁴`. That is a near-tie of a non-coordinate combination, so the run is finite. Pairings
  grow linearly during the translation; the last moves have `α ≈ 3984`.

No genuine evader was found. Every long run seen anywhere is a finite translation explained by a
small `ψ(δ)`.

## 17. Imaginary-cone consistency (ICC): a rule that sees negative pairings

**Rule.** Collect "imaginary vectors" from the current state:
* `z = x + y` for every state pair with `A(x,y) ≤ −2`;
* `z = ±(x − y)`, oriented so that `ψ(z) > 0`, for every state pair with `A(x,y) = 2`.

Fire (NO) if two of them satisfy `A(z,z') > 0`.

**Soundness.** Suppose some run at this order ends obtuse; Lemma 6.1(a) gives a based root system,
with simple roots `Γ` forming a basis and a symmetric GCM Gram.
1. For `A(x,y) ≤ −2`, Dyer's last clause makes `{x,y}` the canonical simple system of `⟨s_x,s_y⟩`. Then
   `x + y` has `A(x+y, x) ≤ 0` and `A(x+y, y) ≤ 0`, so it lies in the fundamental set `K'` of that
   dihedral subgroup, and hence in its imaginary cone `Z(W')`.
2. For `A(x,y) = 2`, the oriented `δ` is a positive multiple of the dihedral null root `ξ₁ + ξ₂ ∈ K'`.
3. `Z(W') ⊆ Z(W)`: M. Dyer, *Imaginary cone and reflection subgroups of Coxeter groups*,
   arXiv:1210.5206, Theorem 6.3. (Checked from the paper's abstract and summary; the full proof has not
   been read.) In addition, `Z̄ =` the convex cone generated by limit roots (Dyer–Hohlweg–Ripoll,
   arXiv:1303.6710).
4. `A ≤ 0` on `Z(W) × Z(W)`. Write `Z = W·K`; then `A(wk, w'k') = A(k, w⁻¹w'k') ≤ 0`, because `k ∈ K`
   pairs `≤ 0` with every simple root and `Z ⊂ cone(Π)` (Kac, Ch. 5). ∎

**Data** (`icc_rule.py`, default `s`, 120 digits):

| loop | D | D′ | D″ | E | U8 | U10 |
|---|---|---|---|---|---|---|
| ICC fires at step | 1 | 0 | 0 | 2 | 7 | 13 |

It fires on all six known loops, before TS on U8 and U10 and before Pair on D′. It never fires on the
200 YES runs.

**Why it matters for the crux.** §10 showed that the open regimes run on unbounded **negative**
pairings, which Pair and TS cannot see. ICC is a sound test built exactly from negative pairings. In
those regimes every deep imaginary vector `x + y` (with `A(z,z) = 4 + 2A(x,y) → −∞`) must pair `≤ 0`
with all the others. Showing that unbounded negative growth forces some `A(z,z') > 0` would close
both open regimes. This is now the most promising route.

## 18. Round 9: ICC controls `α = 2` moves. `Z = ∅` with only `α = 2` late moves is impossible

**Lemma 18.1 (ICC blocks negative growth under `α = 2`).** Take an `α = 2` move at the pair `(a,b)`
(so `A(a,b) = 2`). Let `δ⁺ = ±(a − b)`, with `ψ(δ⁺) > 0`, so the mover becomes `mover − 2(±δ⁺)`.
Let `r` be any other state vector, and suppose ICC and Pair are silent. Then
`A(r, mover') ≥ min(A(r, mover), −2 − K⁺)`, where `K⁺` is the current bound on positive pairings.

*Proof.* The overshoot moves the vector of larger height, and `A(r, mover') = A(r, mover) − 2A(r, δ⁺)`.
* If `A(r,a) ≤ −2` or `A(r,b) ≤ −2`, then `z = r + a` (or `r + b`) is an imaginary vector. Also
  `A(a,δ⁺) = A(b,δ⁺) = 0`. So ICC silence gives `A(r,δ⁺) = A(z,δ⁺) ≤ 0`, and the pairing does not
  decrease.
* Otherwise both pairings are `≥ −1`. Then `A(r, mover') = 2A(r,pivot) − A(r,mover) ≥ −2 − K⁺`. ∎

**Corollary 18.2 (long translations trigger a rule).** During a translation in direction `δ`, every
state vector `r` has `A(r, P + kδ)` monotone in `k`.
* If it increases, Pair fires once it reaches `K` (in `Z = ∅`, by Lemma 8.1).
* If it decreases, ICC fires once it reaches `−2`, using `z = r + P_k` and `δ⁺`.
* `δ ∉ rad A`: a radical vector lies in `ker(c − 1) ⊂ V`, so `ψ(δ) = 0`, which is impossible. Hence
  some `r` has `A(r,δ) ≠ 0`.

So in `Z = ∅` with the rules silent, **every translation has fewer than `K + 3` steps.**

**Theorem 18.3.** Assume (R1). In an infinite first-found run with `Z = ∅` in which Pair and ICC are
silent, infinitely many late moves have `α = 1`.

*Proof.* Suppose that from some time on every move has `α = 2` (Theorem 2.2 rules out `α ≥ 3`).
1. Only the mover's pairings change, and the pairing between mover and pivot stays 2.
2. By Lemma 18.1, the minimum pairing never drops below `min(m(T), −2 − K)`. By Lemma 8.1, positive
   pairings stay `< K`.
3. So only finitely many Grams occur, and Lemma 10.1 makes the run finite. ∎

**What is left in `Z = ∅`.** The `α = 1` moves (`b' = a − b`, pivot height `≈ 2×` mover height). They
can carry negativity from the pivot to the mover: `A(r,b') = A(r,a) − A(r,b)`. That lowers the
minimum by less than `K` per move, and only when `A(r,a) ≈ m` and `A(r,b) > 0`.

## 19. Validation with ICC included (`allrules_check.py`, ICC added)

| set | outcome |
|---|---|
| 129 stored suspects | **all 129 caught** (125 halted, 4 hit the cap). ICC catches the 2 that were silent before, and fires at step 0 on the run where Pair first fired at step 25 |
| 200 YES (`data_200`) | 200 obtuse, no rule fires |
| 117 long YES (`data_long_clean`, entries up to about 10², 250 digits, cap 20000) | 117 obtuse, **no rule fires**, including ICC, despite many large negative pairings |

The long YES set is the strongest soundness check so far for ICC, because YES runs legitimately
contain many pairs with `A ≤ −2`.

## 20. Round 10: `Z = ∅` is closed under (R1)

**Theorem 20.1.** Assume (R1): `ρ` is Salem or quadratic. In every infinite run (any move rule) with
`Z = ∅`, Pair or ICC eventually fires.

*Proof.* Suppose Pair and ICC never fire.
1. **Late moves.** Heights converge per particle to `L_i > 0`, and the decreases tend to 0.
   * By Theorem 2.2, eventually every move is an overshoot with `α ∈ {1,2}`.
   * Choose `T` so large that a late move between particles `s` (mover) and `p` (pivot) needs
     `L_p = 2L_s` for `α = 1` and `L_p = L_s` for `α = 2`. This is possible because there are
     finitely many pairs, and the decrease `2h_s − αh_p → 0`.
   * The mover keeps its identity and its limit: `h_{s'} = αh_p − h_s → L_s`.
   * By Lemma 8.1, positive pairings stay `< K` after `T`.
2. **Levels.** Give each particle pair the level `P_rs = L_rL_s`; there are finitely many levels. A
   move changes only the pairings `A(r, s)` of the mover `s` with the other vectors `r`:
   * `α = 1` (`s' = p − s`): `A(r,s') = A(r,p) − A(r,s) > A(r,p) − K`, and the pair `(r,p)` has
     level `2P_rs`.
   * `α = 2`: `A(r,s') ≥ min(A(r,s), −2 − K)` by Lemma 18.1 (ICC). The pair `(r,s)` keeps its level.
3. **Induction from the top level down.** Let `V_t(P)` be the least pairing at level `P` at time `t`.
   Set `B(P) = min(V_T(P), B(2P) − K, −2 − K)`, with `B(2P) = +∞` when `2P` is not a level. Induction on
   `t` gives `V_t(P) ≥ B(P)` for all `t ≥ T`.
4. **Conclusion.** All pairings lie in `[min_P B(P), K)`. So only finitely many χ-Grams occur, and
   Lemma 10.1 (which uses (R1)) makes the run finite. Contradiction. ∎

**Remarks.**
* The proof does not use the first-found order at all. It is a statement about the rules, valid for
  any move rule.
* It is consistent with Counterexample B (any-step, `Z = ∅`). There Pair fires on its `α ≥ 3`
  overshoots, and (R1) fails anyway: `f = x⁴ − 7x³ + 13x² − 7x + 1` has four real roots.
* **Updated open list:** only regime (d) remains. That is `|Z| ≥ 3` with an indefinite `Z`-lattice
  (TS covers `p ≤ 1`), with an unbounded `Z`-Gram (Lemma 14.1), plus the exact degenerate
  coincidences. Separately, (R1) is needed for `Z = ∅`. Without (R1) the program can fall back on the
  cap.

**Caveat on (R1) (checked 14:10).** For a reciprocal quartic `f = x²·g(x + 1/x)`, (R1) holds iff the
second root of `g` lies in `(−2, 2)`. The known loops all have four real roots, so (R1) **fails** for
D, D′, D″ and E:

| loop | roots `y` of `g` |
|---|---|
| D | 23.3, 3.69 |
| D′ | 89.4, 6.57 |
| D″ | 61.3, 3.67 |
| E | 12.6, 2.37 |

The same is true of Counterexample B. These loops are all `|Z| = 3` blocks caught by TS, so nothing is
lost there. Still, Theorem 20.1 covers `Z = ∅` only for Salem or quadratic `ρ`. Removing (R1) would
need control of the χ-automorphisms on the other real eigenvalue pairs `(μ, 1/μ)`, which `ψ` cannot
see.

## 21. Round 11: Vieta cascades also exist on `(2,1)` blocks, and Pair/ICC fire on them (numerical)

`v0/cone_dfs2.py` runs a cone-splitting DFS over first-found runs of a rank-3 block with an *unknown*
functional `ψ`. Every first-found decision is a linear sign condition on `ψ`, and the search follows
feasible branches with the number of phases as the objective. Translation runs are capped at 12 steps,
so that near-tie `α = 2` translations do not dominate.

* **Cyclic (3,3,3), signature (1,2).** A Markov-type cascade with 13 phases in 16 steps; the pairings
  run 3, 6, 15, 87, 1299, 112998, …. This reproduces V0's cascades, and TS catches it at step 0.
* **Signature (2,1) blocks.** U entries tried: (3,3,−3), (2,2,−2), (2,2,−3), (2,3,−4), (3,−2,4),
  (3,3,−1), (4,3,−2), (3,4,−5). All of them admit cascades of 12–16 phases in 18–26 steps, with
  super-exponentially growing `α` (up to about 10²⁷) and heights down to about 10⁻⁴⁰. So
  **regime (d) with `p = 2` is realized by special `ψ`.** TS cannot fire here, because `p = 2`.
* **Rules along these cascades.** Replayed at the centroid `ψ` of the final cone:

  | block | Pair fires at step | ICC fires at step |
  |---|---|---|
  | (2,2,−2) | 18 | 7 |
  | (3,3,−3) | 3–7 | 9–13 |
  | (3,4,−5) | 11 | 16 |

  The firings come mid-cascade, well before the run's end.
  * Caveat: the final cones are far too thin to sample at 80 digits. Random points in a cone fail to
    replay the path, so it is not verified that the firing holds for *every* `ψ` in the cone, nor for
    the limiting cascade functional.
* **Reading.** Consistent with the limit-set picture of §3.2. On a `(2,1)` cascade, `ψ` takes both
  signs on the limit set, so dihedral pairs with `D < 0` exist near `v`, and the cascade's own state
  pairs seem to reach them. A proof would need: (i) existence of the witness among state pairs, and
  (ii) exclusion of the tangent case (an exact algebraic condition).

**Robustness of the ICC firing (rerun at 15:00).** ICC built only from pairs with `A ≤ −2` is a pure
integer condition on the state. The state at step `k` is fixed by the itinerary, so such a firing holds
for *every* `ψ` that realizes the itinerary, including the limiting cascade functional.

| block | ICC fires at step | kind | Pair fires at step |
|---|---|---|---|
| (2,3,−4) | 11 | pure integer | 3 |
| (3,3,−3) | 10 | pure integer | 3 |
| (3,4,−5) | 15 | pure integer | 7 |
| (2,2,−2) | 4 | uses a null-vector orientation (linear in `ψ`, not checked over the cone) | 16 |

So, for the cascade itineraries found, **ICC provably catches every realization**. Pair fires even
earlier at the centroid. This supports the conjecture that Pair + TS + ICC are complete on regime (d)
as well, but it is not a proof: other itineraries, longer cascades and larger `|Z|` are untested.

## 22. Round 12: an explicit evader of Pair + TS + ICC for a special `ψ` (tangency case)

Search: cone-DFS, pruning every state where pure-integer ICC fires
(`cone_dfs2.py X Y Z T 12 prune_icc`).
* On all six `(2,1)` blocks tried, long ICC-avoiding runs remain: 45–143 phases.
* Two of them are **periodic**, with only 2 distinct Grams, and their limiting `ψ` is quadratic.

**Evader** (`v0/periodic_check.py`, 300 digits):
* Block: `U = [[1,2,2],[0,1,−2],[0,0,1]]`, so `A = [[2,2,2],[2,2,−2],[2,−2,2]]` with signature
  `(2,1)`. It is congruent to the acyclic `(2,2,2)` triangle, an ideal hyperbolic triangle group.
* Functional: `ψ = (−1, φ−1, −(2−φ))`, with `φ` the golden ratio. It satisfies:
  * `Q*_M(ψ) = 0`: tangency, Lemma 14.1;
  * `ψ(1,1,−1) = 0`: a rational, spacelike kernel vector, `A(w,w) = 10`.
* Result:
  * first-found runs forever, periodically;
  * heights fall below `10⁻⁸⁴` within 400 steps, while entries grow past `10⁸²`;
  * **no rule fires**: Pair (`α = 2` only, so `D = (h−h')² > 0`), ICC including null-vector
    orientations, and TS (since `p = 2`).
* The `(3,3,−3)` block has a similar periodic ICC-avoiding cascade, with `ψ ∈ Q(√3)` and again
  `ψ(1,1,−1) = 0`. There Pair does fire, at step 100.

**What this means.**
* The fast rules are **not complete for arbitrary `ψ`**. Regime (d) has a genuine evader in the
  tangency case of Lemma 14.1.
* For the user's program the block only sees `ψ|_M`. Reproducing this evader would therefore need the
  **degenerate s-independent coincidence**: `λ₊|_M ∥ λ₋|_M`, isotropic for `Q*_M`, vanishing on a
  rational `w ∈ V`.
  * This is the `(2,1)` analogue of mechanism D, whose `K = 0` Markov block needs `W ∈ V`. It requires
    `V ≠ 0`, together with `rk M = 3 ≤ [K⁺:Q]`, hence `n ≥ 6`.
  * It is *not ruled out*. Whether it embeds in an actual NO quiver with a chain condition (as in
    Theorem 9.3) is open.
* **Possible fix (unproved).** A tangency rule: a state triple of signature `(2,1)` with
  `Q*_S(ψ|_S) = 0` exactly means NO. It is sound when the triple's reflection group has full limit
  set (finite covolume, for example the ideal `(2,2,2)` triangle), because there `ψ > 0` on the whole
  closed nappe in a YES run. In general the tangent point could lie outside the limit set.
  Alternatively, an R3-style exact test for the degenerate coincidence. Either way the **entry cap
  still guarantees halting**.
* **Revised conjecture.** Pair + TS + ICC are complete when `V = 0` (no rational kernel vectors). With
  `V ≠ 0`, the degenerate `(2,1)` tangency trap has to be handled separately, just as R3 handles
  mechanism D.

## 23. Round 13: the tangency rule TAN′ catches the §22 evader (sound, silent on YES)

**Rule TAN′.** Take a state triple `S` whose `A`-Gram `M_S` satisfies:
* signature `(2,1)` (`det M_S < 0`);
* off-diagonal entries in `{0, ±1, ±2}` with product `≤ 0`.

After sign changes, these are the simple roots of a hyperbolic triangle group with angles in
`{π/2, π/3, 0}`, which has **finite area**. Fire (NO) if `Q*_S(ψ|_S) = ψ_S M_S⁻¹ ψ_Sᵀ ≥ 0`.

**Soundness.** Suppose some run at this order ends obtuse.
1. The reflection group `W_S` is a finite-covolume Fuchsian group (Poincaré's polygon theorem), so its
   limit set is the whole circle. Hence `Z̄(W_S) =` the closed future nappe of `span(S)`
   (Dyer–Hohlweg–Ripoll).
2. `Z(W_S) ⊆ Z(W)` (Dyer, Thm 6.3) and `Z(W) ⊂ cone(Γ)`, where `ψ > 0` (Lemma 6.1(a)). So `ψ > 0` on
   the whole closed nappe minus 0.
3. Write `ψ|_S = A(x',·)`. Then `x'` is timelike, so `Q*_S(ψ|_S) = A(x',x') < 0`. ∎

**Data** (`tan_rule.py`):
* It fires at step 0 on the §22 evader (the ideal `(2,2,2)` triangle with `ψ ∈ Q(√5)`, where
  `Q* = 0`).
* It never fires on the 200 + 117 YES runs (`data_200`, `data_long_clean`).

**Status.** With TAN′ added, the known `(2,1)` evaders are caught. What remains possible for special
`ψ`:
* tangent cascades on `(2,1)` triples whose triangle group has **infinite area** (some `|A| ≥ 3` after
  sign adjustment), where the tangent point can lie outside the limit set;
* the analogous phenomena for `|Z| ≥ 4`.

## 24. A second evader: infinite-area triangle, tangent `ψ ∈ Q(√3)` (TAN′ does not apply)

`v0/periodic_check3.py` (300 digits):
* Block: `U = [[1,3,3],[0,1,−3],[0,0,1]]`, an infinite-area triangle (`|A| = 3`).
* Functional: `ψ = (−(2−√3), −(√3−1), −1)`, with `Q*_M(ψ) = 0` and `ψ(1,1,−1) = 0`, where
  `A(w,w) = 12`.
* Result: first-found is **periodic** (4 Grams), with heights below `10⁻¹¹⁵` in 400 steps. Pair, ICC
  and TS stay silent; TAN′ is not applicable. (The "Pair fires at step 100" in §22 was an artifact of
  using the cone centroid.)

**Common features of both evaders.**
* Exact tangency `Q*_M(ψ|_M) = 0`.
* A rational spacelike kernel vector `w` of `ψ|_M`.
* A periodic itinerary, hence a bounded Gram, exactly as Lemma 14.1 predicts.

For the user's program at `s² = 2^{1/(n+1)}`, this needs the `s`-independent degenerate coincidence on
a rank-3 sublattice:
* `w ∈ V`, so `V ≠ 0`;
* `λ₊|_M ∥ λ₋|_M`, isotropic for `Q*_M`.

Candidate exact rule, **not yet proven sound**: "a state triple `S` with `span(S) ∩ V ≠ 0` and
`Q*_S(λ₊|_S) = Q*_S(λ₋|_S) = B_S(λ₊|_S, λ₋|_S) = 0`". To prove soundness, one must show that a YES run
never has a triple on which the Perron functionals `p` and `q` are proportional and dual-isotropic.

**Revised overall picture.**
* Every known way for the fast rules to fail is an *exact `s`-independent coincidence that needs
  `V ≠ 0`*. That was the K = 0 Markov block before R3/TS, and it is the tangent `(2,1)` blocks now.
* For `V = 0`, the conjecture "Pair + TS + ICC are complete" stands. (`Z = ∅` is proved under (R1);
  (d) is supported by the cascade data of §21.)
* The cap remains the guarantee.
