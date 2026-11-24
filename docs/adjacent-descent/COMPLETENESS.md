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
     (Dyer–Hohlweg–Ripoll: `Z̄` is the cone over the limit roots; *to be checked*).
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

## 5. Summary

* **Proved:**
  * all rules are sound, at any order, under any rule and at any `s`;
  * they are complete on `|Z| = 2`, on semidefinite `Z`, and on `Z = ∅` runs with infinitely many
    `α ≥ 3` moves;
  * `Z = ∅` reduces to `α ≤ 2` overshoots.
* **Open:**
  * (i) `Z = ∅` with `α ≤ 2` (the cross terms in §3.1; the `α = 1` case);
  * (ii) indefinite `|Z| ≥ 3`: higher rank, and locating the witness among the pairs the rule actually
    checks.
* **Empirically:** Pair ∪ Tri catches every long run among the 129 stored suspects, and nothing fires
  on YES runs.
* **Most useful next evidence:** a run in (i) or (ii) on which all rules stay silent. The V0 agent's
  (3,3,3) probe targets (ii).
