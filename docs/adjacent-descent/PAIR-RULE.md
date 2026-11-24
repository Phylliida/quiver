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
