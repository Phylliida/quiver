# A looping detector from the obtuse end: the pair discriminant

## Principle

A detector does not have to prove that the run is infinite. It only has to prove that **the run cannot
end obtuse**: that is the only way the program answers YES. Lemma 6.1 of TERMINATION-PROOF.md says
what a run that ends obtuse at `Γ` looks like at every earlier moment:
* every state is a complete exceptional sequence of modules over `kQ_Γ`;
* every subset `S` of a state is a complete exceptional sequence in a wide subcategory
  `C_S ≅ mod kQ_S`, with `Q_S` acyclic;
* the simples of `C_S` have module classes, so `ψ > 0` on them.

Any cheap consequence of this that fails at some state is a sound NO, at any time, under any rule and
at any `s`. The existing rules are instances:
* Tri (no rank-1 triple) is (c1);
* R3 (a semidefinite subset with `ψ ≡ 0` on `(1−c_S)span S`) is (c2);
* R1 (a pair with `ψ = 0` on an isotropic line) uses (a).

## The pair rule

For two vectors `x, y` of a state, put
```
D(x,y) = ψ(x)² + ψ(y)² − A(x,y)·ψ(x)ψ(y).
```

**Claim.** If the run ends obtuse, then `D(x,y) > 0` for every pair of every state. Hence
`D(x,y) ≤ 0` ⇒ NO.

*Proof.*
1. Write `A_S` for the 2×2 matrix of `A` on `(x,y)` and `ψ_S = (ψ(x), ψ(y))`. Then
   `2D = ψ_S · adj(A_S) · ψ_Sᵀ`.
2. Under a change of basis `P ∈ GL₂(Z)`, `adj(PᵀA_SP) = (det P)²·P⁻¹ adj(A_S) P⁻ᵀ`, and `ψ_S` becomes
   `ψ_S P`. So `D` depends only on the lattice `Zx + Zy` and on `ψ`.
3. By Lemma 6.1(c), `(x,y)` and the simples `(σ₁,σ₂)` of `C_S` are both `Z`-bases of `K₀(C_S)`. So `D`
   can be computed in the basis `(σ₁,σ₂)`.
4. There `A(σ₁,σ₂) = −m ≤ 0`, where `m` is the number of arrows of `Q_S`, and `ψ(σ_i) > 0`. So
   `D = ψ(σ₁)² + ψ(σ₂)² + m·ψ(σ₁)ψ(σ₂) > 0`. ∎

The test is exact: it is the sign of an element of `Q(ρ, s)`. It costs `O(n²)` per step.

**Geometry.** When `A(x,y) ≥ 3`:
* `D = 0` means `ψ` vanishes on an isotropic line of the pair. That is R1, so this rule extends R1 from
  `=` to `≤`.
* `D < 0` means `ker ψ` cuts through the pair's imaginary cone.

**Consequence for YES runs.** A pair with `α = A(x,y) ≥ 3` must have height ratio
`t = ψ(x)/ψ(y)` outside `[1/μ₊, μ₊]`, where `μ₊ = (α + √(α²−4))/2`. For example `μ₊ = 2.618` at `α = 3`.

**Consequence for `Z = ∅`.**
* Each particle's height only decreases and the total converges, so the decreases tend to 0. Late
  moves are therefore overshoots, with `αh_p → 2h_m`, i.e. `t → α/2`.
* Since `α/2 < μ₊(α)`, every late overshoot with `α ≥ 3` has `D < 0`, and the rule fires.
* So the rule closes regime (a) of Question 1′, except for runs whose late moves all have `α ≤ 2`.
  Lemma 4.4 says late front-pair moves have `α ≥ 3` or `L ≠ ∅`.

## Data (`pair_rule.py`; first-found at `s = 2^{1/(2(n+1))}`, 300 digits)

| loop | first firing | pair, `α`, `D/(ψ(x)ψ(y))` |
|---|---|---|
| D | step 2 | (1,3), 4, −1.75 |
| D′ | none in 300 steps (min `D/ψψ` = 6·10⁻¹⁰, at step 0) | caught by Tri instead |
| D″ | step 1 | (1,3), 4, −2.00 |
| E | step 4 | (1,4), 5, −1.54 |
| U8 | step 10 | (4,7), 5, −1.73 |
| U10 | step 15 | (6,9), 5, −0.67 |

Sanity check: on the first 200 YES instances of `user-impl/dataset/data_200.jsonl` (80 digits), every run
ended obtuse and the rule never fired. This is consistent with the proof and checks the sign
conventions.

The rule fires on states that are a block vector paired with an outside vector. The block vectors have
small heights and growing pairings, so `A·ψ(g)` becomes comparable to `ψ(e_j)`.

## Stronger form: any two real roots

**Claim.** If some run at this order ends obtuse, then `D(x,y) > 0` for every two linearly independent
real roots `x, y ∈ Δ_U`, not only for vectors of a state. So `D ≤ 0` on *any* pair of real roots
(for example `x` and `s_z(y)` for state vectors `x, y, z`) means NO.

*Proof.*
1. By Lemma 6.1(a), `(W_U, Γ)` is a based root system with `Δ_U = W_UΓ ⊂ ±NΓ`, and
   `P = {ψ > 0} = Δ_U ∩ NΓ` is its standard positive system.
2. By Dyer's theorem, the reflection subgroup `⟨s_x, s_y⟩` has a canonical simple system
   `{ξ₁, ξ₂} ⊂ P` with `A(ξ₁,ξ₂) ≤ 0`. It spans `span(x,y)`.
3. Under a rational change of basis `P`, `adj` gains the factor `det(P)² > 0`, so the sign of `D` is
   unchanged.
4. Hence `sign D(x,y) = sign(ψ(ξ₁)² + ψ(ξ₂)² − A(ξ₁,ξ₂)ψ(ξ₁)ψ(ξ₂)) = +`. ∎

So `D > 0` on all root pairs is a property of `(U, ψ)` alone: it is necessary for `ψ` to lie in a Tits
cone.

## Sweep of the stored suspects (`sweep_rules.py 120 3000`)

The sweep covers 129 distinct `U` taken from the `termination/ffh/*.log` suspect logs and from
`evasion/cand_*`. Each was run under first-found at the algebraic `s`, with 120 digits and a cap of
3000 steps.

| outcome | count |
|---|---|
| halted (stall), pair rule fired earlier | 99 |
| halted (stall), pair rule and Tri fired | 22 |
| halted (stall), only Tri fired | 2 |
| halted (stall), nothing fired | 2 |
| hit the 3000-step cap, pair rule fired (at step ≤ 25) | 4 |

* Every run that hit the cap, and every run that stalled only because the precision ran out, had
  the pair rule fire within 25 steps. This includes D, D″, U8, U9 and U10.
* No run hit the cap without a firing.
* The rule fired on no obtuse run (here and on 200 YES runs).
* The one long run without Tri is the rank-4 `[[1,3,-3,2],[0,1,1,-3],[0,0,1,-2],[0,0,0,1]]`, where the
  pair rule fires at step 25.

## Completeness: a sketch, not a proof

How each regime of Theorem 3.3 / T-Thm 5.1 is covered:
* **`|Z| = 2`.** `D = 0` on the `Z`-pair. This is R1.
* **Semidefinite `Z`.**
  * `K = 0` gives exact ties `ψ(x) = ψ(x + kW)` between real roots with `A = 2`, so `D = 0` on such pairs.
  * Tri and R3 also cover this regime.
* **`Z = ∅`, late overshoots with `α ≥ 3`.** The moving pair has `D < 0` (above).
* **`|Z| ≥ 3`, indefinite (regime (d)).** Heuristically: let `Λ` be the limit set of the reflection
  group of `M`. `ψ|_M` vanishes at a limit direction `v ∈ Λ`.
  * If `ψ` takes both signs on `Λ`: dihedral limit roots are dense in `Λ` (Hohlweg–Labbé–Ripoll /
    Dyer–Hohlweg–Ripoll; to be checked). So some dihedral root pair in `M` has its two isotropic rays
    on opposite sides of `ker ψ`, i.e. `D < 0`.
  * If `ψ ≥ 0` on `Λ` and `v` is a dihedral limit root: `D = 0` exactly, an algebraic coincidence.
  * If `ker ψ` is tangent to a full-sphere `Λ`: `ψ_M adj(A_M) ψ_Mᵀ = 0`, again an exact algebraic
    condition.
  * **Residual:** `ψ` supports a fractal `Λ` at a non-dihedral point, or `M` has a higher-signature
    form. Separately, the argument needs a based root system on `M`, which NO inputs may lack.
* **`Z = ∅` with every late move of `α ≤ 2`.** Not covered.
