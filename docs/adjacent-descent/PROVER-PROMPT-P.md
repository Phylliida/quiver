# Prover prompt: rigidity of infinite adjacent-descent runs (Conjecture P)

You are asked to help with an open problem in the arithmetic dynamics of exceptional sequences. Its
origin is a deterministic algorithm for deciding mutation-acyclicity of quivers.

This prompt is self-contained. Everything marked **proved** was proved by us in informal notes. Proof
sketches are included, and you should check them rather than trust them. Everything marked
**evidence** is numerical.

**What we would most like from you, in decreasing order of value:**
1. A proof of **Conjecture P** in the smallest open case (§4): `n = 4`, signature `(2,2)`, all four
   heights tending to 0.
2. A proof of the "collapse" step (P1) or the Roth-type step (P2) of §7 in that case.
3. A counterexample to P, meaning an infinite run of the kind ruled out below at an algebraic
   parameter, with exact data.
4. Any genuinely different route to (C0) (§3), even a partial one. We have been stuck in one style
   (potential functions plus Diophantine bounds), and complementary ideas are explicitly welcome.

---

## 1. Setting

### Objects

* `U` is an integer, upper unitriangular `n × n` matrix.
* `χ(x,y) = xᵀUy` and `A = U + Uᵀ`. So `A` is symmetric with diagonal 2, and `χ(x,x) = A(x,x)/2`.
* A **root** is a vector `v ∈ Zⁿ` with `A(v,v) = 2`. Its reflection is `s_v(x) = x − A(x,v)v`.
* `c = −U⁻¹Uᵀ` is the Coxeter transformation. It satisfies `c = s_{e₁} s_{e₂} ⋯ s_{eₙ}` and
  `cᵀAc = A`, and its characteristic polynomial `χ_c(x) = det(xU + Uᵀ)` is reciprocal.

### Standing assumptions

* `c` has a simple real eigenvalue `ρ` with `|ρ| > 1` and strictly dominant modulus.
* `λ₊, λ₋` are left eigenvectors (covectors) for `ρ` and `ρ⁻¹`. Each is normalized so that its first
  nonzero entry is 1, so the entries lie in `K = Q(ρ)`.
* The relative sign is fixed by the **sign rule**: `χ(x,x) > 0` for `x = U^{−T}(λ₊ + λ₋)ᵀ`.

### The beacon pencil

* `ψ_x = √x·λ₊ + λ₋/√x` for `x > 0`.
* The algorithm uses **`x = s² := 2^{1/(n+1)}`**, which has degree `n + 1` over `Q` (Eisenstein).
* `V` is the largest rational subspace on which every `ψ_x` vanishes.
  * Equivalently, `V = ker h(c) ∩ Qⁿ` with `h = χ_c / lcm(f, f*)`, where `f` is the minimal polynomial
    of `ρ` and `f*` that of `ρ⁻¹`.
  * At `x = s²`, a rational vector `β` has `ψ(β) = 0` iff `β ∈ V`.
  * **We always assume `V = 0`.**
* For `n = 4` with valid inputs, `V = 0` forces `χ_c = f` irreducible and palindromic. The
  alternative `f·f*` would give eigenvalues `±ρ`, which the program rejects as a tie. So
  `σ: ρ ↦ ρ⁻¹` is an automorphism of `K`, with fixed field `K⁺ = Q(ρ + ρ⁻¹)`, and
  `λ₋ = ε·σ(λ₊)` with `ε = ±1`.

### States and moves

* A **state** is an ordered basis `Γ = (γ₁, …, γₙ)` of `Zⁿ` whose χ-Gram matrix `G_ab = χ(γ_a, γ_b)`
  is upper unitriangular. Every state vector is a root (an exceptional sequence, numerically).
* The **height** of `γ_a` is `h_a = ψ(γ_a)`, and it is always positive.
* The start is `γ_i = ±e_i`, with signs chosen to make the heights positive.
* **Precedence:** `≺` is the transitive closure of the relation "`a < b` and `G_ab ≠ 0`". A pair
  `a < b` is *wiggle-adjacent* if there is no `r` with `a ≺ r ≺ b`.
* **Move** at a wiggle-adjacent pair with `α := G_ab > 0`. Put `L = {r ∈ (a,b) : r ≺ b}` and let `R` be
  the rest of `(a,b)`. Reorder as `[0..a) + L + [a, b] + R + (b..n)`, and let `p = a + |L|`. Then do one
  of:
  * `σ`: replace `γ_b` by `±(γ_b − αγ_a)` and place it at position `p`, with `γ_a` at `p+1`;
  * `σ⁻¹`: replace `γ_a` by `±(γ_a − αγ_b)` and place it at position `p+1`, with `γ_b` at `p`.
* The move is **admissible** iff the replaced height strictly decreases, i.e.
  `|h(γ_moved − αγ_pivot)| < h(γ_moved)`. The sign `±` makes the new height positive.
* **First-found rule:** scan pairs `(a,b)` in lexicographic order, try `σ` before `σ⁻¹`, and take the
  first admissible move.
* **Halting:** the run halts when no admissible move exists.
  * If all off-diagonal Gram entries are `≤ 0`, the state is "obtuse" and the answer is YES. This
    happens exactly in the mutation-acyclic case, at the right ordering.
  * Otherwise the run has stalled, and the answer is NO.

Reference implementation (Python; exact integer frames, heights evaluated with any real `beacon`):

```python
def first_found(C, beacon, U):              # C = list of n integer row vectors (the state)
    n = len(C)
    G = [[sum(C[a][i]*U[i][j]*C[b][j] for i in range(n) for j in range(n)) for b in range(n)] for a in range(n)]
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    ht = lambda v: sum(v[k]*beacon[k] for k in range(n))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = [C[moved][k] - al*C[pivot][k] for k in range(n)]
            if abs(ht(r)) < ht(C[moved]):
                v = [-x for x in r] if ht(r) < 0 else r
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return rows
    return None                              # halt
```

### Invariants (proved)

* Gram matrices stay upper unitriangular.
* Every vector is a real root.
* Each particle's height is non-increasing, and the total height `L = Σ h_a` strictly decreases.
* `s_{γ₁} ⋯ s_{γₙ} = c` at every state. Hence `det(xG + Gᵀ) = χ_c(x)` for every state's Gram matrix
  `G`.

---

## 2. Infinite runs: the regime decomposition (proved)

For an infinite run (any rule, any `x`), let `L_i` be the limit height of particle `i`, and let
`Z = {i : L_i = 0}`.

* **(a)** `Z`-particles move infinitely often, and their norms tend to `∞`.
* **(b)** After some time, every move whose mover is in `Z` has its pivot in `Z`.
* **(c)** After that, `M = span_Z{γ_i : i ∈ Z}` is constant of rank `|Z|`, and `ψ` vanishes on a nonzero
  `A`-isotropic vector of `M_R`.
* **(d)** `|Z| ≠ 1`.
* **(e)** If `|Z| = 2` (a **pair regime**), then:
  * `α = |A(γ_i, γ_j)| ≥ 3` is constant;
  * the two particles alternate moves, and their heights decay geometrically with ratio `μ⁻¹`, where
    `μ² − αμ + 1 = 0`;
  * `ψ` vanishes on `γ_i − μγ_j`.

---

## 3. The target

**(C0).** At `x = s²` with `V = 0`, the first-found run halts.

**Conjecture P.** Let `V = 0` and let `x > 0` be algebraic. Every infinite first-found run on the beacon
pencil at parameter `x` ends in a pair regime (`|Z| = 2`).

**P implies (C0)** (proved, shown here for `n = 4`).
1. Suppose `ψ_{s²}(γ_i − μγ_j) = 0`, and put `u = λ₊(γ_i)` and `v = λ₊(γ_j)`.
2. If `λ₊(γ_i − μγ_j) ≠ 0`, then `s² ∈ K(μ)`, a field of degree 4 or 8. That is impossible, since
   `5 ∤ 4, 8`.
3. So `u = μv`. Since `λ₊` is injective on `Qⁿ` (`V = 0`), `μ ∈ K`. Applying `λ₋ = εσλ₊` gives
   `σ(μ) = μ`, so `μ ∈ K⁺`.
4. Every `c`-invariant symmetric form on `K` has the shape `A(z,z') = Tr_{K/Q}(β u σ(u'))` with
   `β ∈ K⁺`. Put `w = βvσ(v)`. Then:
   * `Tr(w) = A(γ_j, γ_j) = 2`;
   * `Tr(μw) = A(γ_i, γ_j) = α`;
   * `Tr(μ²w) = A(γ_i, γ_i) = 2`.
5. But `μ² = αμ − 1` gives `Tr(μ²w) = α² − 2`. So `α = 2`, contradicting `α ≥ 3`. ∎

(For general `n` the same idea works using `[Q(s²):Q] = n + 1`. Only the degree bookkeeping
changes.)

**Patched-program variant (C1)**, secondary. Three cheap sound stopping rules are known:
* **Pair:** fire if `h_i² + h_j² − A(γ_i,γ_j) h_i h_j ≤ 0`.
* **TS:** fire if some three state vectors have an `A`-Gram matrix with at most one positive
  eigenvalue.
* **ICC:** imaginary-cone consistency.

(C1) asks that every infinite run at `s²` with `V = 0` fires one of them. In a pair regime `D → 0`, so
Pair fires. So P implies (C1) as well.

---

## 4. The smallest open case: `n = 4`, signature `(2,2)`, `|Z| = 4`

What remains open:
* `n ≤ 3` always terminates.
* For `n = 4` with `V = 0`, these are excluded at `x = s²` (proved):
  * `|Z| = 2` (above);
  * every `|Z| = 3` case. This uses Theorem B and Lemma A in §5; `Z`-lattices of signature `(1,2)` or
    semidefinite ones, by separate arguments; and the observation that the tangent sub-case needs
    `n ≥ 6`.
  * `Z = ∅` with a bounded Gram (§5, Thm C);
  * signature `(3,1)`, since then `ρ > 1` and the window `{roots with ψ ≤ H}` is finite.
* **Open for (C0)**, all with `|Z| ∈ {0, 4}`:
  * signature `(2,2)` with `|Z| = 4`, meaning all four heights tend to 0. **This is the case we most
    want.**
  * signature `(1,3)` with `|Z| = 4`. For (C1), TS fires here.
  * `Z = ∅` with an **unbounded** Gram. For (C1) this is closed: with Pair and ICC silent the Gram is
    bounded, and Theorem C applies.

`n = 5` is vacuous: odd rank forces `V ⊇ ker(c + 1) ≠ 0`.

### Geometry of `(2,2)`

**Eigenstructure.**
* `χ_c = f` has real roots `ρ^{±1}` and `μ^{±1}`, with `sign μ = sign ρ`, because
  `det A = f(1) = (2 − ρ − ρ⁻¹)(2 − μ − μ⁻¹) > 0`. (Complex quadruples also give `(2,2)`, but the
  program rejects them.)
* `R⁴ = W₁ ⊕ W₂` is an `A`-orthogonal sum of hyperbolic planes: `W₁` is the `ρ^{±1}`-eigenplane and `W₂`
  the `μ^{±1}`-eigenplane.

**The vector `x'`.** Write `ψ = A(x', ·)`. Then `x' ∈ W₁` and `A(x',x') = A(x,x)/(2 − ρ − ρ⁻¹)`, where
`A(x,x) > 0` by the sign rule. So:
* **`(2,2)⁻`, `ρ < −1`.** `x'` is spacelike and `ker ψ ≅ R^{1,2}`. A root of small height is
  `z = γx̂ + w`, with `w` within `O(γ²)` of the **hyperbolic plane** `H² = {A = 2}` (two sheets) in
  `ker ψ`.
  * Late `Z`-pairings satisfy `A ≈ ±2cosh d(w_i, w_j)`, so `|A| ≥ 2 − o(1)`, and positive pairings come
    from the same sheet.
  * A move is a **point reflection (half-turn) of `w_m` about `w_p`**, with new height
    `|h_m − αh_p|`.
* **`(2,2)⁺`, `ρ > 1`.** `x'` is timelike and `ker ψ ≅ R^{2,1}`. Small-height roots lie near **de Sitter
  space** `dS₂`.
  * Equivalently, each particle is a geodesic line `w^⊥` in the hyperbolic plane `{A = −2} ⊂ ker ψ`,
    and a move reflects one line across another.
  * Pairings `0, ±1` are possible. Moves with `α = 1` are `A₂` steps (three lines through a point at
    60°).
  * Random samples give about 65% `ρ > 1`.
* The geodesic `γ₀ := W₂ ∩ {A = 2}` and its endpoints, the `μ^{±1}`-eigenlines, are canonical, because
  they do not depend on `x`.

---

## 5. What is already proved

### Arithmetic coordinates (`n = 4`, both signs)

* `u(z) := λ₊(z) ∈ K`. The map `u: Z⁴ → K` is injective (`V = 0`), with image a lattice `I`. In these
  coordinates `c` is multiplication by `ρ`.
* `λ₋(z) = εσ(u)`, and `A(z,z') = Tr_{K/Q}(β u σ(u'))` with `β ∈ K⁺`.
* Let `ι₁, ι₂` be the real places of `K⁺`, and put `X_j(z) = ι_j(β u σ(u))`. Then:
  * `X₁ = ι₁(β) ε λ₊(z) λ₋(z)`;
  * `X₁ + X₂ = A(z,z)/2`.
* **Lemma E1.** For roots, and separately for nonzero isotropic vectors, `X₁` takes values in a
  discrete subset of `R ∖ {0}`. For each `M`, `{z : A(z,z) ∈ {0,2}, |X₁| ≤ M}` is a finite union of
  orbits of `U₁ = {κ ∈ O(I)^× : κσ(κ) = 1} ≅ ±Z²`.
  * `U₁ ⊂ Aut(Z⁴, χ)`, and it acts by `ψ_x(κz) = ψ_{x k²}(z)` with `k = ι₁(κ)`.
  * `κ ↦ (log|k|, log|k'|)` is a lattice embedding into `R²`, where `k'` is the image of `κ` under
    `ρ ↦ μ`.
* **Thresholds lie on a torus.** Every test of the algorithm is the sign of `x λ₊(w) + λ₋(w)` for an
  integer `w`. So a run depends on `x` only through its position among the thresholds
  `t_w = −λ₋(w)/λ₊(w) = −εσ(u)/u`. These are rational points of the norm-one torus
  `T¹ = {q ∈ K : qσ(q) = 1}`.

### The proved pieces

**Theorem B** (`|Z| = 3`, `Z`-lattice `M` of signature `(2,1)`, `Q*_M(ψ|_M) ≠ 0`, any rule, `x = s²`):
impossible. The proof combines two ingredients.
* **Lemma D potential.** Write small roots as `z = γx̂ + w`, with `w` on `H¹`. Put
  `f = log γ + c·d(o, w)` with `0 < c < 0.42`.
  * A move with `α ≥ 3` gives `f(pivot) < f(mover) − δ₀`, because
    `log(2/α) + c·arccosh(α/2) < 0`.
  * A move with `α = 2` gives `f(pivot) < f(mover)`.
  * So `F* = min f` is non-increasing, and it drops by `δ₀` whenever the minimizer moves with `α ≥ 3`.
* **Extended Theorem V (Schmidt subspace theorem).** For each `ε`, only finitely many `v ∈ M` with
  `A(v,v) ∈ {0,2}` have `ψ(v) < ‖v‖^{−ε}`. The point is that the isotropic lines of `ker ψ ∩ M` are
  algebraic.
* **Conclusion.**
  * A minimizer making an `α = 2` move would give an isotropic `δ` with `ψ(δ) < ‖δ‖^{−c}`, contradicting
    Extended Theorem V. So every minimizer move has `α ≥ 3`, and `F* → −∞`.
  * The minimizers then satisfy `ψ(z) < e^{F*}‖z‖^{−c}`, again contradicting Extended Theorem V.

**Lemma A** (`|Z| = 3`, bounded `Z`-Gram): impossible. If a `Z`-Gram recurs, then `z(t_k) = z(t₀)X_k`
with `X_k ∈ Aut(M, χ_M)`, a polynomial in `c_M`. Contraction forces `ψ|_M` to be an eigen-covector of
`c_M`, and a field-degree argument then gives `V ≠ 0`.

**Theorem C** (`Z = ∅`, bounded Gram, any `x`): impossible.
* States with the same Gram differ by `X ∈ Aut(χ) = {q(c)}`, which acts on the pencil by
  `x ↦ x k²`. So each state is a pair (Gram, parameter).
* The run converges to a "limit orbit" with zero height decrease. That orbit is periodic, and
  periodicity contradicts strict decrease.

**Theorem E** (`n = 4`, `(2,2)⁻`, `|Z| = 4`, `x = s²`): impossible if `λ₊` stays bounded on the
particles. This is the case where the particles stay near `γ₀`. Ingredients:
* bounded `λ₊` leaves finitely many `U₁`-orbits (E1);
* on an orbit, `ψ(κz₀) = 2√|a₀b₀| sinh(log(s√|a₀/b₀|) + m log|k₁| + n log|k₂|)`, so by Baker–Wüstholz
  `ψ ≥ c (1 + log‖z‖)^{−C}`;
* then the Lemma D argument of Theorem B goes through on `H²`.

**Lemma E4** (`n = 4`, either sign). Let `J_t` be the interval of `x` that reproduce the first `t` moves,
and `J_∞ = ∩ J_t`. If `|Z| = 4` and `J_∞ ≠ {x*}`:
* `x*` is an endpoint of `J_∞`. If it were interior, then `λ₊, λ₋ → 0` on a particle, so `X₁ → 0`,
  contradicting E1.
* `λ₊` is eventually confined to `[a_min, M]`.

Hence in `(2,2)⁻` (with Thm E), every infinite `|Z| = 4` run has `J_∞ = {s²}`: it is unstable under any
change of `x`.

**Lemma F** (`A` of signature `(2,2)`).
* For three independent vectors, TS fires iff their `3 × 3` Gram determinant is positive.
* TS is silent on a state iff its `A`-dual basis consists of negative vectors.
* In `(2,2)⁻` with `|Z| = 4`, TS-silence forces all four `w_i` to lie within `O(max h)` of one moving
  geodesic of `H²`.

---

## 6. Evidence (numerical)

**Pencil tree search.**
* For 114 random instances (`n = 4`, `V = 0`, signature `(2,2)`, real `ρ`; 62 with `ρ > 1` and 52 with
  `ρ < −1`, entries of `U` in `[−4, 4]`), we searched exhaustively over `x ∈ (s²/20, 20s²)`. Every
  branch was followed by splitting `x`-intervals at thresholds, up to node and precision limits.
* **All 148 accumulation points of long runs were pair regimes.** They are isolated `x*`, and the run
  length near each grows like `log(1/|x − x*|)`.
* 42 further deep branches were long **finite** linear drifts.
  * Gram entries grow linearly, and the run lasts about `C/|x − x₀|`, where `x₀` is the threshold of a
    rational translation vector.
  * They halt.
* **No `|Z| ≥ 3` regime and no infinite `Z = ∅` regime appeared.**

**Example.**
* `U = [[1,2,2,−4],[0,1,3,0],[0,0,1,−1],[0,0,0,1]]`, with `ρ ≈ 29.81` and `s² = 2^{1/5}`, halts at `s²`.
* It has a pair point at
  `x* ≈ 0.8753377091603731344208271645596151536817722086500528130151`.
  * There the first two particles form a pair with `α = 3` and `μ = (3+√5)/2`. Their heights shrink
    by a factor of about `μ` per move (`μ⁶ ≈ 322` every 6 moves), while the other two stay frozen.
  * By §3, `x*` should lie in `K(√5)`.

**Cone searches.** These are exact 3-D and 4-D searches over cones of general `ψ`, not just the pencil.
* Long `|Z| ≥ 3` cascades do exist, but only for `ψ` in extremely thin cones.
* The only known infinite evaders of Pair, TS and ICC together are isolated tangent points, and they
  need `V ≠ 0`.

**Why `V = 0` matters.** With `V ≠ 0`, genuine infinite runs exist at `s²` itself. One certified
example (`n = 6`) is
`B_E = [[0,2,1,−1,−1,0],[−2,0,0,0,−2,0],[−1,0,0,−2,0,2],[1,0,2,0,2,−2],[1,2,0,−2,0,2],[0,0,−2,2,−2,0]]`.
They come from a Markov or tubular block on which `ψ` is blind.

---

## 7. Heuristics, proof program, and where we are stuck

**Codimension heuristic.**
* Beacons `ψ'` that follow the same infinite path roughly form the annihilator of `ℒ`, the limiting
  span of the growing directions of the vanishing particles.
* A pair regime has `dim ℒ = 1`. That is codimension 1 in beacon space, so a line (the pencil) meets
  it in isolated points, matching the data.
* `|Z| ≥ 3` regimes typically have `dim ℒ ≥ 2`, which a line misses unless there is extra coincidence
  or a large Cantor family of paths.

**Dirichlet exponents for roots.** For a generic `ψ`, the best exponent `e` with infinitely many roots
`z ∈ M` satisfying `ψ(z) < ‖z‖^{−e}` is:
* `e = 0` for rank-3 `M` of signature `(2,1)` (roots near two lines);
* `e = 1` for `(2,2)`. Heuristically, about `h·R·log R` roots with `‖z‖ ≤ R` have `ψ < h`, concentrated
  near generic points of the boundary circle `∂H²`.

**Proof program.**
* **(P1) Collapse dichotomy.** An infinite run either has a bounded `Z`-Gram, or ends in a pair regime,
  or has `Z`-vectors with **beyond-Dirichlet** approximation, `ψ(z) ≤ ‖z‖^{−e(M) − δ}`, infinitely
  often.
* **(P2) Roth-type theorem for roots.** At an algebraic beacon with `V = 0`, `ψ(z) ≥ ‖z‖^{−e(M) − δ/2}`
  for all but finitely many roots `z ∈ M`.
  * Done for rank 3 (Schmidt).
  * Done for `(2,2)` near `γ₀` (Baker).
  * Open near generic boundary points. A general algebraic covector only gives Schmidt's
    `‖z‖^{−3−ε}`.
* **(P3) Bounded Gram.** Done (Lemma A, Theorem C).

**The gap: (P1) in rank 4.**
* Lemma D forces only `ψ ≲ ‖z‖^{−c}` with `c < 0.42`. With Pair silent the factor `2/α` improves to
  `e^{−d}`, but still `c < 1`.
* That is **below** the Dirichlet exponent 1. So potential arguments of this type cannot succeed alone.
* Yet the data shows that `|Z| = 4` runs never occur, even at generic `x`. So some stronger mechanism
  is at work.

**Exact invariants of the four particles** that a proof could use (all proved identities):
1. **Determinant.** Write `z_i = γ_i x̂ + w_i`, with `x̂ ∝ x'` a unit vector and `w_i ∈ ker ψ`. Then
   `Σ_i ν_i γ_i = ±√(det A)`, where `ν_i = (−1)^{i+1} det(w_j, w_k, w_l)` in an `A`-orthonormal basis of
   `ker ψ`, and `Σ ν_i w_i = 0`. So the heights must cancel exactly against the growing 3-volumes.
2. **Pfaffian.** `u₁₂u₃₄ − u₁₃u₂₄ + u₁₄u₂₃ = ±√f(−1)`, with `u_ij = A(γ_i, γ_j)` for `i < j`. To leading order
   (`u ≈ ±2cosh d`) this is a Ptolemy-type relation, and it forces the four points to be "noncrossing"
   in the tree approximation of `H²`.
3. **The full Coxeter polynomial.** `det(xG + Gᵀ) = f(x)` for the state's Gram matrix `G`. For `n = 4`
   this gives `det A = f(1)`, the Pfaffian identity, and one more coefficient.
4. **Lemma E1** discreteness and the `U₁`-action, as in §5.

---

## 8. Suggestions (take or leave)

* **Prove P directly for `n = 4`, `(2,2)`.** Show that a `|Z| = 4` run must eventually "collapse": two
  particles decouple into a pair regime, or the Gram becomes bounded. Natural tools are the determinant
  and Pfaffian identities together with the half-turn dynamics on `H²` or the line-reflection dynamics
  in the de Sitter case.
* **Prove (P2) in rank 4 at generic boundary points**, using the torus structure of the thresholds.
  Small heights mean `ι₁(q) ≈ s²` for `q = −εσ(u)/u ∈ T¹(Q)`, with `ψ = |λ₊(z)|·|s² − ι₁(q)|/s`. This is
  a Roth-type problem for rational points of a rank-1 torus over a real quadratic field.
* **A completely different invariant.** Examples: an entropy or volume argument on the parameter
  intervals `J_t` (they must shrink to `{s²}`, with torus-point endpoints); a renormalization or
  Rauzy–Veech-type induction on the pencil; or a cluster-algebra or stability-condition
  interpretation of the run that holds even for non-acyclic `U`.
* **A counterexample to P.** An infinite `|Z| ≥ 3` run at an algebraic `x` on a `V = 0` pencil would be
  very informative, even at `x ≠ s²`.

Please state clearly which parts of any argument are complete and which rely on unproved claims. If you
use the Schmidt subspace theorem or Baker's theorem, state the exact version used.

---

## 9. Update (later the same evening)

**Two more exact invariants** (proved, and checked numerically along runs). Let `x'` be defined by
`ψ = A(x', ·)`, put `w* = (1 − c)x'`, and let `γ` be the state's height vector. Then for every state
of every run:
* `γᵀ U_t⁻¹ γ = χ(w*, w*) = (2 − ρ − ρ⁻¹) A(x',x') / 2`.
  * This is `> 0` in both signs of `ρ`, by the sign rule.
  * Proof: `γ_i = χ(z_i, w*)`, because `χ(u, v) = A(u, (1−c)⁻¹v)`. So `γ = U_t ω`, where `ω` is the
    coordinate vector of `w*` in the frame, and `χ(w*,w*) = ωᵀU_tω = γᵀU_t⁻¹γ`.
* `γᵀ G_t⁻¹ γ = A(x', x')`, where `G_t = U_t + U_tᵀ`. Its sign is `−sign ρ`.

For `n = 2` the first invariant is exactly the Pair quantity `D`. It is a "global Pair quantity" for
the whole frame. In a `|Z| = 4` run all heights tend to 0, so `U_t⁻¹` must blow up along `γ` while
keeping `γᵀU_t⁻¹γ` fixed and positive.

**Lemma G** (bounded directions, any `n`, proved). The covectors `ψ'` that reproduce an entire run
form a convex set inside `ψ + B`, where `B` is the space of covectors bounded on the run. On the beacon
pencil this means: the run's parameter interval is nondegenerate iff `λ₊` and `λ₋` are bounded on the
run.

**Conditional closure of `n = 4`.** At `s²` with `V = 0`, every regime except the following is proved
impossible or caught by a rule:
* four vanishing particles in signature `(2,2)`, plus `(1,3)` for the unpatched program;
* `Z = ∅` with an unbounded Gram, for the unpatched program only.

So for the patched program (Pair + TS + ICC) it suffices to exclude `|Z| = 4` runs in `(2,2)` that
keep all three rules silent.

**Important new evidence.** Four-particle cascades **do** exist off the beacon pencil.
* An exact search over cones of general `ψ` (no rules, every vector replaced within 12 steps) found
  44–60-step cascades in three of eight `(2,2)` blocks, with all four vectors growing to 10⁴–10⁶
  digits.
* They chain pair phases with `α ≈ 10^{2600}`–`10^{2900}`.
* So a proof of the `|Z| = 4` exclusion **must** use either the beacon-pencil structure
  (`ψ ∈ span(λ₊, λ₋)`, so `W₂ ⊂ ker ψ`) or the stopping rules. Pure geometry of `(2,2)` is not enough.
* On the pencil itself, 114 instances showed none.
