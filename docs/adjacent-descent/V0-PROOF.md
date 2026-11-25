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

## Theorem C (`Z = ∅` with a bounded Gram): impossible when `V = 0`, with no Salem hypothesis

**Theorem C.** Assume `V = 0`, so that `χ_c = f` is irreducible of degree `n` and `c` is regular
semisimple. Take an infinite first-found run (any `s`) with `Z = ∅` whose χ-Gram takes finitely many
values. Then a contradiction follows.

*Corollary C′ (patched program).* With `V = 0`, every infinite first-found run with `Z = ∅` triggers
Pair or ICC. Reason: with Pair and ICC silent, the Gram is bounded (COMPLETENESS Thm 20.1, steps 1–3;
that part does not use (R1)), and Theorem C applies. **This removes (R1) from Theorem 20.1 when
`V = 0`.**

*Proof.*
1. **Parametrization.**
   * Fix a representative frame `C*_G` for each Gram `G` that occurs. A state with Gram `G` is
     `C*_G·X` with `X ∈ Aut(Zⁿ, χ)`.
   * `X` commutes with `c`, and `c` is regular with irreducible characteristic polynomial. So
     `X = q(c)`, and `X` is determined by the unit `κ = q(ρ) ∈ K` (with `κσ(κ) = 1`).
   * Hence `ψ_s∘X = ψ_{sκ}`, where `ψ_σ := σλ₊ + λ₋/σ`.
   * By equivariance, the run from the state `C*_G·X` at `ψ_s` is the `X`-image of the run from
     `C*_G` at `ψ_{sκ}`.
   * So each time `t` gives a pair `(G(t), σ(t))` with `σ(t) = sκ(X(t))`.
2. **Convergence.**
   * `Z = ∅` makes every height converge. Choose a Gram `G*` that recurs at times `t_k`, with a fixed
     assignment of positions to particles. Then `ψ_{σ_k}(C*_{G*,i}) → L_i` for every `i`.
   * The map `σ ↦ (ψ_σ(C*_i))_i` is injective, because `λ₊ ∦ λ₋`. So `σ_k → σ∞ ∈ (0,∞)`. Pass to a
     subsequence that converges from one side, say from below.
3. **The limit orbit.**
   * First-found's choice at a frame `C` and parameter `σ` is decided by the Gram together with the
     signs of finitely many linear forms `ψ_σ(w)` (`w` integer), such as `2C_b − αC_a` and
     `C_b − αC_a`.
   * Each such form vanishes at no more than one `σ`, and its derivative there is
     `λ₊(w) − λ₋(w)/σ² = 2λ₊(w) ≠ 0`, because `V = 0`.
   * So for every `N` there is `η_N > 0` such that all runs from `C*_{G*}` with
     `σ ∈ (σ∞ − η_N, σ∞)` follow one and the same symbolic path for `N` steps. Call the resulting
     sequence of integer frames `C^{(0)} = C*_{G*}, C^{(1)}, …` the left-limit orbit.
4. **Zero decrease.**
   * The total height `L(t)` of the actual run decreases strictly to some `L∞`, so `L(t) > L∞` for all
     `t`.
   * The total height of the left-limit orbit at step `j` (evaluated at `σ∞`) equals
     `lim_k L(t_k + j)`. It equals `L∞` at `j = 0` and is non-increasing in `j`, so it equals `L∞` for
     every `j`.
   * So every move of the limit orbit has zero decrease at `σ∞`, and therefore preserves the mover's
     height. Each particle's height is constant along the limit orbit.
5. **Periodicity.**
   * Two frames of the limit orbit with the same Gram and the same height vector satisfy
     `C' = CX` with `ψ_{σ∞κ(X)} = ψ_{σ∞}` on a basis. That gives `κ = 1`, hence `X = I`.
   * With finitely many Grams and finitely many permutations of heights, the limit orbit takes
     finitely many frames, so it is eventually periodic: `C^{(p₀)} = C^{(p₀+P)}`.
   * It never stops: stopping depends only on the Gram (Lemma 11.1) and on choices that are fixed near
     `σ∞`, so the actual run would stop too.
6. **Contradiction.**
   * Choose `k` with `σ_k ∈ (σ∞ − η_{p₀+P}, σ∞)`. The actual run from time `t_k` is the `X_k`-image of
     the run from `C*_{G*}` at `σ_k`, which follows the limit orbit for `p₀ + P` steps.
   * So the actual states at `t_k + p₀` and `t_k + p₀ + P` both equal `C^{(p₀)}X_k`. They have equal
     total height, contradicting strict decrease. ∎

**Remark.** Theorem C needs neither the Salem nor the quadratic property of `ρ`, nor the algebraic `s`.
It replaces the unit-discreteness argument of Lemma 10.1 with a "shadowing of the limit orbit"
argument. For the unpatched program, `Z = ∅` with an **unbounded** Gram remains open.

## Where (C0) and (C1) stand (15:45)

`V = 0` means `χ_c = f` is irreducible of degree `n`. The `s` column is the parameter each row needs.

| regime | (C1) patched | (C0) unpatched | `s` | proved by |
|---|---|---|---|---|
| `|Z| = 2` | ✔ | ✔ | algebraic | TP Thm 2.1 |
| semidefinite `Z` | ✔ | ✔ | algebraic | TP Cor 3.2 |
| `Z`-lattice with `p ≤ 1` | ✔ (TS) | ✔ for `|Z| = 3` (V0 Thm 1); `|Z| ≥ 4` open | any | — |
| `|Z| = 3`, `(2,1)`, transversal | ✔ | ✔ | algebraic | **Thm B** |
| `|Z| = 3`, `(2,1)`, tangent | ✔ if `n ≤ 5` | ✔ if `n ≤ 5` | algebraic | Thm B remark |
| `Z = ∅` | ✔ | open (unbounded Gram) | any | **Thm C** + level argument |
| `|Z| ≥ 4`, `p ≥ 2` | open | open | — | — |

The ✔ in the `(2,1)` tangent row for `n ≤ 5` holds because the tangent case needs `n ≥ 6`.

**So (C1) is proved for `n ≤ 3`**, since `|Z| ≥ 4` needs `n ≥ 4` (and `n ≤ 3` was already known to
terminate).

**For `n = 4, 5`,** the only remaining case is `|Z| = n` or `|Z| = n − 1` with `p ≥ 2`.
* When `|Z| = n` the `Z`-lattice is everything and `ψ` is the beacon itself.
* The Lorentzian `(n−1,1)` subcase is already excluded, because `x'` is timelike (TERMINATION
  Prop. 1.1) and the windows are finite.

## The first open case: `n = 4`, `V = 0`, `A₀` of signature `(2,2)`, `|Z| = 4` (analysis, not closed)

**Structure.**
* `V = 0` makes `f` an irreducible reciprocal quartic. Signature `(2,2)` happens exactly when its four
  roots `ρ^{±1}, μ^{±1}` are all real; a unit-circle pair would give `(3,1)` or `(1,3)`.
* `R⁴ = W₁ ⊕ W₂` is an `A`-orthogonal sum of hyperbolic planes (the `ρ^{±1}` and `μ^{±1}`
  eigenplanes). Both are defined over the real quadratic field `K⁺ = Q(ρ + ρ⁻¹)` and are swapped by its
  Galois automorphism.
* `ψ = A(x',·)` with `x' ∈ W₁` spacelike (sign rule). So `ker ψ = W₂ ⊕ Ry'` has signature `(1,2)`.

**Lemma D's structure is present.** A root with small height is `z = γx̂ + w` with `w ∈ ker ψ` and
`A(w,w) = 2 − γ²`. So `w` lies on the two-sheeted hyperboloid `≅ H²` of `ker ψ`.
* Pairings are `≈ ±2cosh d(w_i,w_j)`.
* Positive pairings come from the same sheet and satisfy `α ≥ 2`.
* An `α ≥ 3` move lowers `f = log γ + c·d(o,w)` by `δ₀` (V0 Lemma D, with `H²` in place of `H^{k−1}`).
* An `α = 2` pair has a rational isotropic difference, as in Theorem B.
* So the proof of Theorem B goes through **provided** there is a Diophantine lower bound
  `ψ(v) ≥ ‖v‖^{−ε}` for roots and isotropic vectors near the limit directions.

**What is missing.** The limit directions lie on the circle `ker ψ ∩ cone`, which has a whole family
of directions. They may be transcendental, so V0's Schmidt argument does not apply.
* The norm form gives some arithmetic. With `u = λ_ρ(z)`, the quantity `X(z) := λ_ρ(z)λ_{ρ⁻¹}(z)`
  lies in an arithmetic progression `X₀ + Zη` (since `Tr_{K⁺/Q}(κ₁X) = A(z,z) = 2`). Then
  `ψ(z) = (X + s²u²)/(su)`.
* So small heights mean `s² ≈ −X/u² ∈ K`, i.e. approximating the degree-5 number `s²` by elements of
  the quartic field `K`.
* Schmidt's theorem on approximation by algebraic numbers only gives `ψ ≥ ‖z‖^{−C}` with a large fixed
  `C`. Lemma D's decay `ψ ≤ ‖z‖^{−0.28}` does not contradict that.

**Numerics** (`v0/n4_22.py`, unpatched first-found at `s = 2^{1/10}`): all 321 random `U` with `V = 0`
and signature `(2,2)` (entries `≤ 4`) halt, within at most 49 steps.

**Ideas still to try.**
* (i) Exploit the `K⁺`-splitting through the arithmetic group (a Hilbert-modular-type `O(2,2)`
  structure), where `c` acts as a pair of hyperbolic elements.
* (ii) A projective version of Theorem C (shadowing) for `|Z| = n`.
* (iii) For (C1), a sound rule tailored to the `H²`-projection.

## Probe (option 2): rank-4 `(2,2)` blocks with a general `ψ` (`v0/cone4.py`, inconclusive)

Method: cone-splitting DFS with hit-and-run samples in place of exact cones (4-D, mpmath). States where
TS or pure-integer ICC fires are pruned, and samples where Pair fires are discarded.

The four blocks are random `(2,2)` blocks with irreducible `χ_c`.

| block | with pruning | without pruning (80 s) |
|---|---|---|
| block 1 | exhausted after 44 nodes; max 4 phases / 5 steps | ≥ 158 nodes, 6 phases |
| block 2 | exhausted after 334 nodes; max 6 phases / 9 steps | 6 phases / 11 steps |
| block 3 | exhausted after 169 nodes; max 3 phases / 4 steps | not run |
| block 4 | every starting pattern pruned | not run |

**Caveat.** The sampler is much weaker than the exact 3-D cone search. On the rank-3 block where the
exact search finds 13–16-phase cascades, it reaches only 6 phases. So these numbers show that the rules
prune heavily, but they **do not** decide whether deep silent cascades exist in rank 4. An exact 4-D
cone search (an LP or double-description method with growing integers) would be needed.

## Exact 4-D probe (`v0/cone4x.py`: double description with big-integer extreme rays)

**Validation in rank 3.** With TS and ICC pruning, the `(2,2,−2)` block gives a 162-phase path, which
is the §22 tangent-evader type. Without pruning, the search sinks into one translation branch (its rays
grow beyond 4300 digits).

**Rank-4 `(2,2)` blocks, pruning TS and pure-integer ICC, about 150–230 s each.**

| block | phases / steps | largest `α` | Pair fires at step |
|---|---|---|---|
| `[[1,0,3,−2],[0,1,2,−3],[0,0,1,−2],[0,0,0,1]]` | 12 / 50 | about 10²⁸⁰ | 0 |
| `[[1,1,−3,1],[0,1,−2,−3],[0,0,1,2],[0,0,0,1]]` | 15–16 / 62–74 | about 10³⁰⁰ | 13 |
| `[[1,3,2,2],[0,1,1,−3],[0,0,1,3],[0,0,0,1]]` | 12 / 46 | about 10¹⁵⁰ | 0 |
| `[[1,0,−2,3],[0,1,3,−3],[0,0,1,−2],[0,0,0,1]]` | every start pruned | — | — |

* So **TS + ICC alone do not stop rank-4 cascades**, which exist for special `ψ`.
* **Pair catches every one found.** It was checked exactly at an integer interior point of the final
  cone, which is extremely thin, so effectively at the cascade's `ψ`.

**A failed attempt to search for triple evaders.** I pruned wherever Pair fires at the cone's interior
point. That is only a heuristic, because Pair is quadratic in `ψ`. The trees then exhaust at once, even
for the rank-3 blocks that carry the known §22/§24 tangent evaders, whose `ψ` is a single exact point.
So this heuristic search proves nothing about evaders of all three rules. What it does show is that
those evaders are **isolated, degenerate points**: Pair fires near them, but not at them.
