# Termination of the adjacent (braid) descent

2026-11-20. Notation and procedure as in `PROOF.md` ("The procedure") and `writeup/acyclicity.tex`.
Journal: `termination-journal.md`. Scripts and logs: the subdirectory `termination/`.

## Summary

**The claim is false**, for every reading of the move rule, and in particular for the user's actual
program. The adjacent descent does not always terminate, even at a strictly dominant real eigenvalue
`ρ > 1` and a generic beacon. There are four counterexamples. All are certified with exact arithmetic
plus outward-rounded interval arithmetic: A and B by `termination/certify_counterexamples.py` ("ALL CHECKS
PASSED"), A′, C and D by `termination/certify_firstfound.py` ("ALL FIRST-FOUND CHECKS PASSED").

| | rule for choosing moves | `U` | beacon | mechanism | heights |
|---|---|---|---|---|---|
| **A** (§3) | **greedy** (largest decrease, as in `adj_experiment.py`); also the user's first-found rule (A′, §9.1) | `U1`, rank 4, `ρ ≈ 32.09`, signature (2,2) | one algebraic `s* ≈ 0.6015461` | rank-2 *pair* | `→ 0` geometrically |
| **B** (§4) | some admissible sequence (the Lean `AStep` reading: "any step") | `U2`, rank 5, `ρ ≈ 4.39`, signature (3,2) | the rational `s = 1.12` (also 1.37, 1.61; an open interval of `s`), Sage normalization | rank-1 *triple* (Markov block) doing the subtractive Euclidean algorithm | `→ K > 0` |
| **C** (§9.1) | **first-found** (the user's `descend_adjacent`) | `U_a`, rank 4, `ρ = (7+3√5)/2`, `A` degenerate | the rational `s = 2` (and `s = 1/2`) | rank-2 pair sitting at positions (0,1) | `→ 0` geometrically |
| **D** (§9.3) | **first-found** (the user's `descend_adjacent`) | `U_m`, rank 5, `ρ ≈ 23.27`, signature (3,2); also D′ (rank 5, the orchestrator's) and D″ (rank 6) | **the user's default `s = 2^{1/(2(n+1))}`, every rational `s ≠ 1`**, indeed all but countably many `s` | Markov block at the front whose alternating vector lies in `ker B = ker(c+1)`, so `K = 0` for *every* `s` (Euclidean algorithm, Prop. 2.5) | `→ 0` |

```
U_m = [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]]
```
So `is_mutation_acyclic(U_m)` (user's code, default `s`) never returns.

**At SELECT's order (§10).** The orchestrator's pipeline (SELECT's order, then first-found) also fails
to terminate on NO inputs. Counterexample **E**:
* `B_E = [[0,2,1,-1,-1,0],[-2,0,0,0,-2,0],[-1,0,0,-2,0,2],[1,0,2,0,2,-2],[1,2,0,-2,0,2],[0,0,-2,2,-2,0]]`,
  SELECT order `(4,0,1,2,5,3)`;
* the run is infinite at `s = 2^{1/14}` and at `s = 28/25`;
* certified by `certify_select.py`, with 12 further certified rank-6 instances.

The mechanism is again a `K = 0` Markov block forced by `ker B`, this time at the end of the order. In
~32 500 NO inputs from other structured families, every run halted.

What remains true:
* **Every** run terminates whenever the root window `R_H = {β ∈ Δ_U : |ψ(β)| ≤ H}` is finite (§1). This
  covers Case A (`U` braid-equivalent to the Euler form of an acyclic quiver, in particular seed orders
  and `Λ(B)` orders), the Lorentzian case, and every `U` of rank `≤ 3` (Prop. 1.4). So an infinite run
  certifies that `U` is *not* braid-equivalent to an acyclic Euler form.
* At the user's algebraic `s`, every coincidence that a known non-terminating mechanism needs must come
  from the rational subspace `V = ker λ_+ ∩ ker λ_- ∩ Qⁿ`, which does not depend on `s` (Lemma 2.4(c)).
  `V` contains `ker B` (`B = Uᵀ − U`), so it is nonzero in every odd rank.
  The pair mechanism is impossible there in rank `≤ 4` (Prop. 9.5), and an isolated Markov block under
  the first-found rule terminates unless `K = 0` (Prop. 9.2). Counterexample D is exactly a `K = 0` block
  produced by `V ≠ 0`.

§5 gives the structure of every infinite run, §6 what is still open, §9 the first-found rule, §10
SELECT's order. Open:
* the first-found rule at the algebraic `s` when `V = 0` (for example `χ_c` irreducible, which forces
  `n` even);
* the greedy rule at rational `s`. On `U_m` the greedy run is numerically infinite as well (§9.6), but
  we have no proof.

Step counts are **not bounded uniformly in `s`**: rational `s` close to `s*` gives arbitrarily long runs
that still terminate (§3.4, §9.1).

## 0. Setting

* `U` is an integer upper unitriangular matrix, `χ(x,y) = xᵀUy`, `A(x,y) = xᵀ(U+Uᵀ)y` (`= ⟨x,y⟩_U`),
  `c = −U⁻¹Uᵀ`, `s_v(x) = x − A(v,x)v`. `W_U = ⟨s_{e_1},…,s_{e_n}⟩` and `Δ_U = W_U·{e_i}` are the real roots.
* `ρ` is a simple, strictly dominant, real eigenvalue of `c`, with `|ρ| > 1`. `λ_±` are left
  eigenvectors for `ρ^{±1}`, with the relative sign fixed by the sign rule (`χ(x,x) > 0` for
  `x = U^{-T}(λ_+ + λ_-)`). The beacon is `ψ_s = sλ_+ + s⁻¹λ_-` (`s > 0`). It is *generic* if
  `ψ(β) ≠ 0` for all `β ∈ Δ_U`. Rescaling `λ_±` only rescales `ψ` and reparametrizes `s`, so the
  family `{ψ_s}` does not depend on the normalization. The *Sage normalization* (first nonzero entry
  `1`, used by `user-impl/is_mutation_acyclic.sage` and `user_v2_sim.py`) matters only when `s` is
  required to be rational or equal to the user's algebraic default (Lemma 2.4(b),(c)). What matters
  there is `λ_± ∈ Q(ρ)ⁿ`.
* A *state* is an ordered basis `Γ = (γ_1,…,γ_n)` with upper unitriangular Gram matrix
  `G_ab = χ(γ_a,γ_b)` and heights `h_a = ψ(γ_a) > 0`. A *move* at a wiggle-adjacent pair `a < b` with
  `α = G_ab > 0` is one of:
  * `σ`: replace `γ_b` by `±(γ_b − αγ_a)` and place it just before `γ_a`;
  * `σ⁻¹`: replace `γ_a` by `±(γ_a − αγ_b)` and place it just after `γ_b`.

  The move is *admissible* if the replaced height strictly decreases. The sign makes the new height
  positive.
* A *run* is a sequence of admissible moves from `Γ_0 = (±e_1,…,±e_n)`. Under the **any-step** reading
  every admissible move may be taken (Lean `AStep`). Under the **greedy** reading the move of largest
  decrease is taken (`adj_experiment.adj_descent`). Under the **first-found** reading, which is the
  user's `descend_adjacent`, the first admissible move in a fixed order is taken (§9).
* Facts used throughout (`PROOF.md`, "Invariants"):
  * Gram matrices stay upper unitriangular.
  * Every vector of a run lies in `Δ_U`, since a move is `γ ↦ ±s_{γ'}γ` with `s_{wγ''} = w s_{γ''} w⁻¹ ∈ W_U`.
  * For `a < b`, `G_ab = A(γ_a,γ_b)`.
  * A *particle* is a vector followed through the moves. Its height is non-increasing.

## 1. What is true: finite windows force termination

**Theorem 1.** Let `H = max_a |ψ(e_a)|`, the largest initial height. If `R_H = {β ∈ Δ_U : |ψ(β)| ≤ H}`
is finite, every run terminates, whatever rule chooses the moves. The same holds for the full descent.

*Proof.* All vectors of a run lie in `Δ_U` and have height at most `H`, so every state is an `n`-tuple
from the finite set `R_H`. The sum of the heights strictly decreases at each step, so no state repeats.
∎

**Proposition 1.1 (Lorentzian case).** `R_H` is finite, so every run terminates, if
`ρ > 1` and `A` has signature `(n−1,1)`, or if `ρ < −1` and `A` has signature `(1,n−1)`.

*Proof.* Write `ψ = A(x',·)`. As in the proof of `prop:lorentz` of the paper (that computation does not
use `ρ > 0`):
`A(x',x') = 2[κ_+κ_-(1−ρ)χ(y⁻,y⁺)] / ((1−ρ)(1−ρ⁻¹))`.
The bracket is positive by the sign rule, and `(1−ρ)(1−ρ⁻¹) = 2 − ρ − ρ⁻¹`. So `x'` is timelike if
`ρ > 1` and spacelike if `ρ < −1`. In the stated signatures `x'^⊥` is definite. Write `v = tx' + v_⊥`.
The conditions `|A(x',v)| ≤ H` and `A(v,v) = 2` bound `t` and `A(v_⊥,v_⊥)`, hence `v`. So only finitely
many lattice vectors qualify. ∎

**Proposition 1.2 (Case A).** Suppose `(e_1,…,e_n)` is carried by Hurwitz moves and sign changes to a
basis whose `χ`-Gram matrix is the Euler matrix `U_0` of an acyclic quiver `Q` (topological order),
and suppose `ψ` is generic. Then:
* `Q` is connected and wild, and `ρ > 1`;
* `R_H` is finite, so every run terminates.

*Proof.* Let `L` send that basis to the simples. Then `χ_0(Lx,Ly) = χ(x,y)` and `Lc L⁻¹ = Φ`
(Lemma `coxeter`).

1. *Roots.* Hurwitz moves replace a basis vector by its reflection in another and preserve the group
   generated by the reflections (`PROOF.md`, invariant 2). Hence `L W_U L⁻¹ = W_Q` and
   `L(Δ_U) = Δ_Q`.
2. *`Q` is connected.* If `Q = Q' ⊔ Q''`, then `K_0 = K' ⊕ K''` is `χ_0`-orthogonal in both orders and
   `Φ = Φ' ⊕ Φ''`. Say `ρ` is an eigenvalue of `Φ'`. Then so is `ρ⁻¹` (the characteristic polynomial
   of `Φ'` is reciprocal), and both are simple. So `λ_± ∘ L⁻¹` vanish on `K''`. Then `ψ` vanishes on
   `L⁻¹(S)` for every simple `S` of `Q''`, and these are real roots. This contradicts genericity.
3. *`Q` is wild.* Dynkin and affine quivers have all Coxeter eigenvalues on the unit circle, so `Q`
   is wild. By (H5), `ρ > 1`.
4. *Transport.* The proof of Lemma `transport`(a),(b) uses only `χ_0(Lx,Ly) = χ(x,y)` and the sign
   rule. It gives `ψ ∘ L⁻¹ = η φ_{u(s)}` with `η ≠ 0` and `u(s) > 0`. Since `ψ` is generic, so is
   `φ_{u(s)}` (step 1).
5. *Finite window.* By Lemma `axis`(b), `Inv(φ_u)` is finite. By Lemma `tits`,
   `{β ∈ P_{φ_u} : φ_u(β) ≤ C}` is finite. Every root lies in `P_{φ_u}` or `−P_{φ_u}`. So `R_H` is
   finite, and Theorem 1 applies. ∎

**Corollary 1.3.**
* An infinite run, at a generic beacon, proves that `U` is not in Case A.
* In Case B (no such braid-equivalence) no run ends obtuse. An obtuse end has an upper unitriangular
  Gram matrix with nonpositive entries above the diagonal, which is an acyclic Euler matrix.

  So in Case B a run either stalls or runs forever. §§3–4 show that "forever" happens.

The theorem of `PROOF.md` and the Lean `adj_descent_correct` (seed orders, and `Λ(B)` orders) fall
under Case A and are unaffected.

**Proposition 1.4 (rank ≤ 3).** If `n ≤ 3`, every run terminates.

*Proof.* For `n = 1` there is no eigenvalue with `|ρ| > 1`. For `n = 2` and `U = [[1,a],[0,1]]`,
`ρ + ρ⁻¹ = a² − 2`, so `|ρ| > 1` forces `|a| ≥ 3` and `ρ > 1`, and `A` has signature (1,1): Proposition
1.1 applies. For `n = 3` and `U = [[1,a,b],[0,1,c],[0,0,1]]`, a direct computation (sympy) gives
`χ_c = (x+1)(x² − mx + 1)` and `det A = −2(m − 2)`, where `m = a²+b²+c²−abc−2 = ρ + ρ⁻¹`.
* If `ρ > 1`, then `m > 2` and `det A < 0`. Since `tr A = 6 > 0`, the signature is (2,1).
* If `ρ < −1`, then `m < −2` and `det A > 0`. The signature is (3,0) or (1,2). It cannot be (3,0): then
  `W_U` would be finite and `ρ` a root of unity.

In both cases Proposition 1.1 applies. ∎

So the smallest rank with an infinite run is 4 (counterexamples A and C).

## 2. Local mechanisms

**Lemma 2.1 (blocks).** Let the positions `p, p+1, …, q` of a state form a block. Moves at pairs inside
the block change only the vectors at these positions and keep them there. They are exactly the moves
of the adjacent descent of the block, with Gram matrix `G[p..q]` and the restricted functional. So
under the any-step reading, an infinite run of the block gives an infinite run of the whole state.

*Proof.* For `a < b` in the block, wiggle-adjacency depends only on positions `r ∈ (a,b)` and the
entries `G_ar, G_rb`. The reordering for the move permutes only positions in `[a,b]`. ∎

**Proposition 2.2 (pair mechanism).** Let `(x,y)` be adjacent with `α = G_xy ≥ 3`, and let
`μ_± = (α ± √(α²−4))/2`.
* If `ψ(x) = μ_+ψ(y)`, then `σ⁻¹` at these two positions, repeated forever, is an admissible run.
* If `ψ(x) = μ_-ψ(y)`, the same holds for `σ`.

In both cases the pair's heights are multiplied by `μ_- < 1` at each step. The hypothesis says
exactly that `ψ` vanishes on an isotropic vector of `span(x,y)`. Those vectors are `x − μ_±y`, since
`A(x − μy, x − μy) = 2(μ² − αμ + 1)`.

*Proof.* Case `μ_+`:
* `σ⁻¹` replaces `x` by `±(x − αy)`. The new height is `|μ_+ − α|ψ(y) = μ_-ψ(y) < ψ(x)`, so the move is
  admissible.
* `ψ(x − αy) < 0`, so the new vector is `x' = αy − x`.
* The new pair is `(y, x')`, with `χ(y,x') = αχ(y,y) − χ(y,x) = α` and `ψ(y) = μ_+ψ(x')`, since
  `μ_+μ_- = 1`. This is the same situation again.

The case `μ_-` is symmetric: `(x,y) → (αx − y, x)`. ∎

Conversely, at a contiguous rank-2 block with `α ≥ 3`, the finite-window argument shows that the
block can run forever only under this hypothesis. Theorem 5.1(e) proves a version that holds inside
any infinite run.

**Proposition 2.3 (triple mechanism).** Let positions `p, p+1, p+2` hold `γ_1, γ_2, γ_3` with
`G_{12} = G_{13} = G_{23} = 2` (a normalized Markov block: `A` has rank 1 on its span). Let their
heights `P_1, P_2, P_3` satisfy all of:
* `P_2 > P_1` and `P_2 > P_3` (the middle height is largest);
* `K := P_1 − P_2 + P_3 > 0`;
* `(P_2 − P_1)/(P_2 − P_3) ∉ Q`.

Then the following is an infinite admissible run, under which the heights converge to `K`: if
`P_1 > P_3`, apply `σ` at `(p,p+1)`; otherwise apply `σ⁻¹` at `(p+1,p+2)`.

*Proof.* Put `u = P_1 − P_2 < 0` and `v = P_3 − P_2 < 0`. Then `P_1 = K − v`, `P_2 = K − u − v` and
`P_3 = K − u`, all greater than `K`.

Case `P_1 > P_3`, that is `|u| < |v|`. Then `γ_2 − 2γ_1` has height `−(P_1 + u)`, and
`P_1 + u = K + |v| − |u| > 0`. So `σ` gives `γ' = 2γ_1 − γ_2`, of height `2P_1 − P_2 < P_2`: the move
is admissible, with decrease `2|u|`. The new block is `(γ', γ_1, γ_3)`, and its Gram entries are again
`2`:
* `χ(γ',γ_1) = 2 − 0`;
* `χ(γ',γ_3) = 4 − 2`;
* `χ(γ_1,γ_3) = 2`.

The new data are `u' = u`, `v' = v + |u| = −(|v| − |u|) < 0` and `K' = K`.

The other case is symmetric: `σ⁻¹` gives `(γ_1, γ_3, 2γ_3 − γ_2)`, with `u' = −(|u| − |v|)` and
`v' = v`.

So `(|u|,|v|)` runs the subtractive Euclidean algorithm. Its ratio stays irrational, so it never stops
and never produces `|u| = |v|`, and `|u|, |v| → 0`. Heights stay above `K > 0`, and only block
positions are touched (Lemma 2.1). ∎

The user's observation that the sign pattern `(+,−,+)` freezes a rank-1 triple is correct. The
all-positive pattern with the middle height largest does not freeze. Note that the greedy rule always
takes the *other* move (decrease `2·max(|u|,|v|)`). That move overshoots, and in our tests the isolated
triple then stops after a few steps (`triple_forced2.py`: 1500 random triples, greedy max 2074 steps,
mean 6.6, never capped). The first-found rule examines `(p,p+1)` first, and `σ` there is admissible
whenever `P_1 < P_2`. So in this regime it always takes the `(p,p+1)` move, whatever the comparison of
`|u|` and `|v|`, and the isolated block stops unless `K = 0` (Proposition 9.2).

**Lemma 2.4 (rational and algebraic `s`).**
(a) Suppose `λ_± ∈ Q(ρ)ⁿ` (Sage's or the paper's normalization) and `s ∈ Q`. If a pair `(x,y)` of a
run satisfies the hypothesis of Proposition 2.2, then `√(α²−4) ∈ Q(ρ)`.

*Proof of (a).* `ψ_s(x)` and `ψ_s(y)` are nonzero elements of `Q(ρ)`, so their ratio `μ_±` lies in
`Q(ρ)`.

(b) *(Galois lemma.)* Suppose the factor `f` of the characteristic polynomial that contains `ρ` is
irreducible and palindromic, and use the Sage normalization. Let `s ∈ Q_{>0} \ {1}`. Then
`ψ_s(β) = 0` for a rational `β ≠ 0` iff `β ∈ V_0 := ker g(c)`, where `g` is the product of the
other factors.

*Proof of (b).* `τ: ρ ↦ ρ⁻¹` is an automorphism of `Q(ρ)`, and echelon normalization commutes with
`τ`, so `λ_- = ητ(λ_+)` with `η = ±1`. Put `z = λ_+(β)`. If `ψ_s(β) = 0`, then `s²z = −ητ(z)`.
Applying `τ` gives `s²τ(z) = −ηz`, hence `s⁴z = z`. So `z = 0`. Finally, `λ_+` vanishes on `V_0`, and
on the rational `c`-invariant complement it vanishes only at `0`, since `f` is irreducible. ∎

So at rational `s` with the Sage normalization, `ψ_s` is generic as soon as `V_0` contains no real root.
All ratios `ψ(β)/ψ(β')` with `β, β'` independent modulo `V_0` are then irrational.

(c) *(Degree lemma: the user's algebraic `s`.)* Suppose `λ_± ∈ Q(ρ)ⁿ` and `s² = 2^{1/(n+1)}`, the default
of `is_mutation_acyclic`. Then for rational `β`:
`ψ_s(β) = 0` iff `λ_+(β) = λ_-(β) = 0` iff `β ∈ V := ker h(c)`.
Here `h = χ_c / lcm(f, f*)`, `f*` is the reciprocal of `f`, and `V = V_0` when `f` is palindromic. No
irreducibility hypothesis is needed. In particular `V` does not depend on `s`.

*Proof of (c).* `x^{n+1} − 2` is Eisenstein, so `[Q(s²):Q] = n+1`. This does not divide
`[Q(ρ):Q] ≤ n`, so `s² ∉ Q(ρ)`. If `λ_+(β) ≠ 0`, then `ψ_s(β) = 0` would give
`s² = −λ_-(β)/λ_+(β) ∈ Q(ρ)`. So `λ_+(β) = 0`, and then `λ_-(β) = 0`. The rational kernel of `λ_+`
is `c`-invariant. It contains `ker(χ_c/f)(c)`, and it meets the complement `ker f(c)` only in `0`,
because the Galois conjugates of `λ_+` span the dual of `ker f(c) ⊗ C`. The same holds for `λ_-` with
`f*`. ∎

So at the algebraic `s`:
* `ψ_s` is generic iff `V` contains no real root;
* two block heights have a rational ratio only through a vector of `V`;
* every "special-`s`" coincidence (`K = 0`, the pair hypothesis, ties) is either impossible or holds
  for **every** `s`.

In odd rank `V ⊇ ker(c+1) ≠ 0` always: `det c = −1`, and the eigenvalues other than `±1` pair off with
product 1.

**Proposition 2.5 (forced triple at `K = 0`).** Let positions `p, p+1, p+2` hold a block with normalized
Gram entries `G_{12} = 2`, `G_{13} = G_{23} = −2` (a Markov block with signs `(+,+,−)`). Let its
heights satisfy `h_1 > h_2`, `h_3 = h_1 − h_2` and `h_2/h_3 ∉ Q`. Then at every step the block has
exactly one admissible move, and the run of these forced moves is infinite. So it is also the greedy
run as long as nothing outside the block moves, and all three heights tend to `0`.

*Proof.* In the line model of Proposition 2.3 the points are `(P_1,P_2,P_3) = (h_1, h_2, −h_3)`.
`K = P_1 − P_2 + P_3 = 0` is invariant. The pair `(p,p+2)` is never wiggle-adjacent, because all three
entries are nonzero. A pair of opposite signs has a negative entry. So at most one pair can move, and
for a same-sign pair exactly one of `σ, σ⁻¹` is admissible: the one that replaces the point farther
from `0`. Put `d = P_1 − P_2`.

*Phase 1.* `σ⁻¹` at `(p,p+1)` shifts the decreasing positive pair down by `d` until a point crosses
`0`. The state becomes `(a, a−d, −d)` with `a = P_2 mod d`.

*Phase 2.* `σ` at `(p+1,p+2)` shifts the negative pair, whose gap is `a`, up until a point crosses
`0`. The state becomes `(a, a − d_2, −d_2)` with `d_2 = d mod a`. This is again the situation of
Phase 1, with `(d, P_2)` replaced by `(d_2, a − d_2)`.

So the pairs `(d, a)` run the Euclidean algorithm `(d, a) ↦ (d mod a, a mod (d mod a))`. It never stops,
because `d/a ∉ Q` (since `h_2/h_3 ∉ Q`), and the remainders tend to `0`. ∎

The condition `K = 0` says that `ψ` vanishes on the norm-2 vector `γ_1 − γ_2 − γ_3`. That vector is not
a real root of the *block* (it lies in the fourth class modulo `2Λ`). It may or may not be a real root of
`W_U`; Theorem 9.3 uses a mod-2 orbit computation to decide this.
* If the vector does not lie in `V`, then `K = 0` is a codimension-one condition on `s`. It is excluded
  at rational `s ≠ 1` (Sage normalization, Lemma 2.4(b)) and at the algebraic `s` (Lemma 2.4(c)).
* If the vector lies in `V`, then `K = 0` holds for **every** `s`. Counterexample D (Theorem 9.3) is of
  this kind.

Proposition 9.2(b) treats all sign patterns with `K = 0`, not only `(+,+,−)`.

## 3. Counterexample A: the greedy run never stops

```
U1 = [[1,-3, 3,-1],
      [0, 1, 0,-4],
      [0, 0, 1,-4],
      [0, 0, 0, 1]]        (B1 = U1ᵀ − U1 is the ACYCLIC quiver 2→0→1→3, 0→3, 2→3, with b = 3,3,4,1,4;
                             the identity order is not a topological order)
```

### 3.1 Certified data

All of the following is checked exactly, or with intervals at 100 digits, in Part A of
`certify_counterexamples.py`.

* **Characteristic polynomial and `ρ`.** `det(x − c) = f = x⁴ − 47x³ + 480x² − 47x + 1`.
  * `f` is irreducible over `Q` and over `Q(√5)`, and palindromic.
  * All four roots are real: `0.0312, 0.0675, 14.82, 32.0857`.
  * `ρ = 32.0856774157386074…` is simple and strictly dominant.
  * `A` has signature (2,2).
* **Eigenvectors.** `λ_±` are rows of `adj(c − xI)` evaluated at `ρ^{±1}`, scaled to first entry `1`.
  The sign rule flips `λ_-` (`η = −1`).
* **The parameter `s*`.** `t = (3−√5)/2 = μ_-(3)` is a root of `t² + U1_{01}t + 1 = 0`. Define
  `s*² = −(λ_{-,0} + tλ_{-,1})/(λ_{+,0} + tλ_{+,1})`. Then `s*² > 0` and
  `s* = 0.601546104996343285049970827659…`. By construction `ψ(e_0) + tψ(e_1) = 0`, so
  `ψ(−e_0) = μ_-ψ(e_1)` exactly.
* **Genericity.** `D = λ_{-,0}λ_{+,1} − λ_{-,1}λ_{+,0} ≠ 0`. Hence `ψ_{s*}(β) ≠ 0` for every `β ∈ Zⁿ\{0}`,
  by the following argument.
  * Since `f` is irreducible, `λ_+(β) ≠ 0` for every rational `β ≠ 0`.
  * So `ψ(β) = 0` would force `s*² ∈ Q(ρ)`.
  * But `√5 ∉ Q(ρ)`, since `f` stays irreducible over `Q(√5)`. So `1` and `t` are independent over
    `Q(ρ)`.
  * Therefore `s*² ∈ Q(ρ)` would force `λ_{-,i} = −s*²λ_{+,i}` for `i = 0, 1`, that is `D = 0`.
* **Greedy transient**, replayed in interval arithmetic with every comparison decided. At the start
  `Γ_0 = (−e_0, e_1, −e_2, e_3)`, with heights `1.0608, 2.7773, 6.7864, 25.6896`.
  * Step 0: `σ` at `(2,3)` with `α = 4`. Its decrease is `24.233`; the other admissible decreases are
    `2.372` and `3.183`.
  * Step 1: `σ` at `(2,3)` with `α = 4`. Its decrease is `5.825`; the other admissible decrease is
    `2.372`.
  * Resulting state: `T_0 = (w_1, w_0, z_2, z_3)`, where `w_1 = −e_0`, `w_0 = e_1`, `z_2 = (0,0,15,4)` and
    `z_3 = (0,0,−4,−1)`.
  * Gram matrix of `T_0`: `[[1,3,−41,11],[0,1,−16,4],[0,0,1,−4],[0,0,0,1]]`.

### 3.2 Tail Lemma

Define `w_{k+1} = 3w_k − w_{k−1}` and `T_k = (w_{k+1}, w_k, z_2, z_3)`. For every `k ≥ 0`:
* the only admissible move at `T_k` is `σ` at positions `(0,1)`;
* that move produces `T_{k+1}`;
* `ψ(w_{k+1}) = μ_-ψ(w_k)`.

So the greedy run, and every run through `T_0`, is infinite, with heights
`ψ(w_k) = μ_-^k ψ(e_1) → 0`.

*Proof*, by induction on `k`.

*Heights.* At `k = 0`, `ψ(w_1) = μ_-ψ(w_0) > 0` (§3.1). Using `μ_-² = 3μ_- − 1`:
`ψ(w_{k+2}) = 3ψ(w_{k+1}) − ψ(w_k) = (3μ_- − 1)ψ(w_k) = μ_-ψ(w_{k+1})`.

*Gram matrix of `T_k`.* By linearity, `g2_k := χ(w_k, z_2)` and `g3_k := χ(w_k, z_3)` satisfy
`g_{k+1} = 3g_k − g_{k−1}`, with `(g2_0, g2_1) = (−16, −41)` and `(g3_0, g3_1) = (4, 11)`.

*Signs of the sequences.* If `g_k < g_{k−1} < 0`, then
`g_{k+1} − g_k = g_k + (g_k − g_{k−1}) < g_k < 0`. So `g2_k` decreases strictly and is negative for all
`k`. Symmetrically, `g3_k` increases strictly and is positive for all `k`.

*The Gram entries.* `G_{01} = χ(w_{k+1}, w_k) = 3`: it is invariant under the move, because
`χ(3w_{k+1} − w_k, w_{k+1}) = 3 − 0`. The other entries are
* `G_{02} = g2_{k+1} < 0` and `G_{12} = g2_k < 0`;
* `G_{03} = g3_{k+1} > 0` and `G_{13} = g3_k > 0`;
* `G_{23} = −4`.

*Candidate pairs.* Three pairs have positive entries: `(0,1)`, `(0,3)` and `(1,3)`.
* `(0,3)` is not wiggle-adjacent: `0 ≺ 1` because `G_{01} ≠ 0`, and `1 ≺ 3` because `G_{13} ≠ 0`.
* `(1,3)` is not wiggle-adjacent: `1 ≺ 2` because `G_{12} ≠ 0`, and `2 ≺ 3` because `G_{23} ≠ 0`.

So `(0,1)`, with `α = 3`, is the only candidate.

*The two moves at `(0,1)`.*
* `σ` gives height `|ψ(w_k) − 3ψ(w_{k+1})| = μ_-²ψ(w_k) < ψ(w_k)`, so it is admissible. Since
  `ψ(w_k − 3w_{k+1}) < 0`, the new vector is `3w_{k+1} − w_k = w_{k+2}`, placed first. The result is
  `T_{k+1}`.
* `σ⁻¹` gives height `(3 − μ_-)ψ(w_k) = μ_+ψ(w_k) > ψ(w_{k+1})`, so it is not admissible. ∎

### 3.3 Remarks

* `U1` is in Case B (Corollary 1.3), even though `B1` is acyclic: the identity order of `B1` is a bad
  order.
* Numerically, the greedy run on `U1` at `s*` takes 51/98/195 steps at 40/80/160 digits (`pair_run.py`).
  It stops only when the heights reach the working precision.
* **First-found rule at `s*` (A′).** Here no transient is needed. `Γ_0 = (−e_0, e_1, −e_2, e_3)` already
  carries the pair `(w_1, w_0)` at positions (0,1), with `G_01 = 3` and `ψ(−e_0) = μ_-ψ(e_1)`. The
  user's loop examines `(0,1)` first, so it takes `σ` at `(0,1)` at every step and never stops
  (Lemma 9.1). Numerically it runs 53/99/195/388 steps at 40/80/160/320 digits, all of them `σ` at
  `(0,1)` until precision runs out (`ff_sstar.py`).
* Such `s*` are common in bad signature. `pair_sstar.py` finds them in most random rank-4 `U` of
  signature (2,2) that have a start pair with `|U_ij| ≥ 3`. Greedy-infinite ones are rarer
  (`pg4.log`: 6 of 20 candidate pairs in one sample).

### 3.4 Rational `s` near `s*`: finite but unbounded

Greedy on `U1` at `s = ⌊s*·10^k⌋/10^k`, exact rationals, Sage normalization (`near_sstar.py`):

| k | 1 | 5 | 9 | 13 | 17 | 21 | 25 | 29 |
|---|---|---|---|---|---|---|---|---|
| steps (60/120/240 digits) | 5 | 8 | 13 | 18 | 23 | 27 | 32 | 37 |

The counts do not depend on the precision, so each run genuinely stops. They grow by about 1.2 steps
per digit, which is `1/log₁₀(μ_+²)`. So at rational `s` no step bound uniform in `s` exists.

## 4. Counterexample B: an infinite admissible run at rational `s`

```
U2 = [[1,-2, 2, 0, 3],
      [0, 1,-2,-2,-2],
      [0, 0, 1, 3, 1],
      [0, 0, 0, 1,-1],
      [0, 0, 0, 0, 1]]     (B2 = U2ᵀ − U2 contains the Markov triangle 0→1→2→0, weights 2)
```

Certified by Part B of `certify_counterexamples.py`, for each of `s = 28/25, 137/100, 161/100` with
the Sage normalization:

* **Characteristic polynomial and `ρ`.** It is `(x+1)·f` with `f = x⁴ − 7x³ + 13x² − 7x + 1`, which is
  irreducible and palindromic. All roots are real. `ρ = 4.39025688…` is simple and strictly dominant,
  and the sign rule gives `η = −1`. `A` has signature (3,2).
* **Genericity.** `V_0 = ker(c+1) = Q·(2,7,4,−4,2)`, and `A(v_0,v_0) = 58 ≠ 2`, so no real root lies in
  `V_0`. By Lemma 2.4(b), `ψ_s(β) ≠ 0` for every rational `β ∉ V_0`. So `ψ_s` is generic.
* **The block.** The block `U2[0..2]` has entries `(−2, 2, −2)`, whose product is `8`. At the three
  values of `s`:
  * `sign ψ(e_0..e_2) = (+,−,+)`, so every normalized block entry equals `+2`;
  * the heights are `(0.2271, 0.6954, 0.5130)`, `(0.6401, 0.9347, 0.6359)` and `(0.9889, 1.1535, 0.7528)`;
  * so the middle height is largest, and `K = 0.0448`, `0.341`, `0.588` respectively, all positive.
* **Irrational gap ratio.** `V_0` meets `span(γ_0 − γ_1, γ_2 − γ_1)` only in `0`, so the gap ratio is
  irrational.

By Proposition 2.3 and Lemma 2.1, an infinite admissible run exists from the start state. It repeats
the smaller-gap move in the block forever, and the heights converge to `K`.

The inequalities are open in `s`. The `markov_search.py` scan checks them on a grid of step `0.02` and
finds them on `[1.09, 1.97]`. The irrationality of the gap ratio fails only on a countable set of `s`. By
Lemma 2.4(b) it holds at every rational `s ≠ 1`, and by Lemma 2.4(c) at the algebraic `s`. The user's
default `s = 2^{1/12} ≈ 1.059` lies outside that interval.

So an infinite admissible run exists wherever the inequalities hold and `s` is rational `≠ 1`. This is
certified at the three values above and holds numerically on the whole grid. The deterministic rules do
not find it:
* the greedy run from the same start stalls after 10 steps at `s = 1.12`, and over 300 rational
  `s = k/60` it always stalls, with at most 163 steps (`sgrid.py`);
* the first-found run stalls after 11, 7 and 12 steps at `s = 1.12`, `1.37` and `2^{1/12}` (`ff.py`).

So the Lean-style statement "no infinite chain of `AStep U ψ` from `Γ_0`" is false at general orders,
even at rational `s`. The seed-order hypothesis of `adj_descent_correct` cannot be dropped.

## 5. Structure of an infinite run

**Theorem 5.1.** Fix an infinite run with generic `ψ`. Let `L_i = lim h_i(t)` (particle heights) and
`Z = {i : L_i = 0}`.
(a) Every particle of `Z` moves infinitely often, and its vector tends to infinity.
(b) There is `T` such that after time `T` every move whose mover is in `Z` has its pivot in `Z`.
(c) After `T`, the lattice `M = span_Z{γ_i : i ∈ Z}` is constant, of rank `|Z|`. `ψ|_M` vanishes on a
nonzero `A`-isotropic vector of `M_R`; any limit direction of `γ_i(t)/‖γ_i(t)‖` is such a vector.
(d) `|Z| ≠ 1`.
(e) Suppose `|Z| = 2`. After `T` the two particles move only through each other, `α = |A(γ_i,γ_j)| ≥ 3`
is constant, and the hypothesis of Proposition 2.2 holds at all late times, with `x, y` the two late
particle vectors and `μ` a root of `μ² − αμ + 1`. Hence one of two things holds:
* *degenerate case:* `λ_+(x − μy) = λ_-(x − μy) = 0`, so `ψ_s(x − μy) = 0` for **every** `s`;
* otherwise `s²` lies in the countable set `S_exc = {−λ_-(x − μy)/λ_+(x − μy) : λ_+(x − μy) ≠ 0}`, taken
  over pairs of lattice vectors and roots `μ`.

At rational `s` (with `λ_± ∈ Q(ρ)ⁿ`), moreover `√(α²−4) ∈ Q(ρ)`. (The first version of this note
omitted the degenerate case. Proposition 9.5 analyses it.)

*Proof.* Each move has mover `m`, pivot `p` and `α = A(γ_m,γ_p) ≥ 1`, and the new height is
`|h_m − αh_p| < h_m`.

(a) The heights of a `Z`-particle are positive and tend to `0`, so the particle never stops moving.
Its vector takes no value infinitely often, and a ball contains finitely many lattice points.

(b) A move forces `αh_p < 2h_m`. If every particle is in `Z` there is nothing to prove. Otherwise
choose `T` with `h_m(t) < δ/2` for all `m ∈ Z` and `t ≥ T`, where `δ = min_{p∉Z} L_p`. A pivot
`p ∉ Z` has `h_p ≥ δ`, so it cannot serve.

(c) After `T`, `Z`-vectors change only by `γ_m ← ±(γ_m − αγ_p)` with `m, p ∈ Z`. This change is
unimodular. A limit `v` of `γ/‖γ‖` has `A(v,v) = lim 2/‖γ‖² = 0` and `ψ(v) = lim h/‖γ‖ = 0`.

(d) If `|Z| = 1`, its particle would have no admissible pivot after `T`.

(e) A move of `γ_i` through `γ_j`, including the sign normalization, preserves `|A(γ_i,γ_j)|`. Then,
by cases on `α`:
* `α = 1`: `A|_M` is positive definite, which contradicts (c).
* `α = 2`: the only isotropic line is `ℝδ`, with `δ = γ_i + γ_j` if `A(γ_i,γ_j) = −2` and
  `δ = γ_i − γ_j` if `A(γ_i,γ_j) = 2`. In the first case `ψ(δ) = h_i + h_j > 0`, which contradicts (c).
  In the second case (c) gives `h_i = h_j`, and then a move between them gives the new height
  `|h − 2h| = h`, which is not a strict decrease.
* `α ≥ 3`: the isotropic lines are `ℝ(γ_i − μ_±γ_j)`. Vanishing on one of them is the hypothesis of
  Proposition 2.2, and that hypothesis is invariant under the pair moves.

Write `z_± = λ_±(x − μy)`, so that `ψ_s(x − μy) = s z_+ + s⁻¹z_-`. If `z_+ ≠ 0`, then
`s² = −z_-/z_+ ∈ S_exc`. If `z_+ = 0`, then `z_- = 0`. The rational statement is Lemma 2.4(a). ∎

All three types occur:
* Counterexample A has `|Z| = 2`.
* Counterexample B has `Z = ∅`: all heights converge to `K > 0`, and the moves are "overshoots" with
  `αh_p − 2h_m → 0`.
* Counterexample D has `|Z| = 3` (the `K = 0` Markov block). It is a whole first-found run, at every
  generic `s` (Theorem 9.3). Proposition 2.5 alone gives `|Z| = 3` only at the level of a block.

## 6. What is open

The rules behave differently.
* **Any-step:** refuted at rational `s` (B), and also by A, C and D.
* **First-found (the user's program):** refuted at the algebraic default `s` and at every rational
  `s ≠ 1` (D), and at `s = 2` in rank 4 (C). §9 has what survives.
* **Greedy:** refuted only at the special `s*` (A). On `U_m` (D) the greedy run is numerically infinite
  at every `s` we tried (§9.6), but unproven.

**SELECT's order (§10).** The first-found descent at SELECT's order also fails on some NO inputs
(counterexample E, certified). Again a `K = 0` block is forced by `ker B ⊆ V`.

**Question 1 (first-found, algebraic `s`, `V = 0`).** Let `V = ker λ_+ ∩ ker λ_- ∩ Qⁿ = 0`, for example
`χ_c` irreducible (then `n` is even). Does the first-found run at `s² = 2^{1/(n+1)}` always terminate?

Known (§9.4–9.5):
* every coincidence that a known mechanism needs would have to lie in `V`;
* the `|Z| = 2` mechanism is impossible, including the degenerate case, which needs `V ≠ 0`
  (Proposition 9.5);
* the `K = 0` triple is impossible, since its vector would lie in `V`;
* the only robust mechanism we know (Proposition 2.3) is not first-found in an isolated block
  (Proposition 9.2).

What remains is a robust `Z = ∅` or `|Z| ≥ 3` regime that the first-found order sustains because of
vectors *outside* the block. We found none (§9.6).

**Question 2 (greedy, rational `s`).** Prove or refute that the greedy run on `U_m` is infinite. More
generally: is there `U` and an `s` outside `S_exc` (or a rational `s`) for which the greedy descent runs
forever? Mechanism D adapts to greedy if, after a transient, no move outside the block is admissible.
`U_m` satisfies this numerically for 600 steps at 200 digits, at `s = 28/25, 2, 1/2, 2^{1/12}`.

Known for greedy:
* No, if `R_H` is finite (§1: Case A, Lorentzian, rank `≤ 3`).
* For `s ∉ S_exc`, an infinite greedy run needs `Z = ∅`, `|Z| ≥ 3`, or a degenerate pair (Theorem 5.1).
* The `Z = ∅` mechanism we know (Proposition 2.3) is not greedy. The greedy rule takes the
  overshooting move.
* An isolated Markov block with `K ≠ 0` stops under every rule once its signs are mixed
  (Proposition 9.2). The old remark "for `K ≠ 0` we have no proof" is superseded.
* At rational `s`, the non-degenerate `|Z| = 2` mechanism needs `√(α²−4) ∈ Q(ρ)` plus an exact
  coincidence in `Q(ρ)`.
  * If `√(α²−4)` lies in the fixed field `Q(ρ+ρ⁻¹)` of `τ`, the `τ` argument of Lemma 2.4(b) leaves only
    `s = 1`.
  * Otherwise the coincidence `τ(a − μ'b) = −ηs²(a − μb)` is `[Q(ρ):Q] − 1` rational conditions on `U`.
    Here `a = λ_+(x)`, `b = λ_+(y)` and `μ' = 1/μ`.

  Counterexample C realizes the second case with quadratic `ρ` (§9.1). For greedy, though, the pair
  must also win the comparison of decreases.

## 7. Numerics

Precision dependence is the test throughout. A run whose step count grows with the number of digits
is limited by precision. Unless stated otherwise, `s` ranges over `{1.12, 0.77, 1.61, 1.37, 0.613, 2.91}`
with the Sage normalization, and runs are greedy.

| experiment (script, log) | runs | result |
|---|---|---|
| random `U`, ranks 6/7/8, entries ≤2, ≤3 and ≤4 (`greedy_hunt.py random`; `gh_random*.log`, `big/random*.log`) | 2478 / 1770 / 1116 (dps 60 vs 120) | all stall or obtuse; max 815 / 82 / 181 steps (the 815-step run is an `α = 2` pair translating by a tiny gap) |
| planted Markov block in the triple regime, ranks 5–8 (`gh_markov_*.log`, `big/markov_*.log`) | 87 (7/38/33/9) | all stall, max 42 |
| planted `|U_{p,p+1}| ∈ {3,4,5}`, ranks 5–8 (`gh_pair_*.log`, `big/pair_*.log`) | 210 | all stall, max 71 |
| all runs above whose step count differed between precisions (`tiecheck.py`) | 38 | each met an exact tie of two greedy decreases; with a fixed tie-break the counts agree at 80 and 160 digits |
| `s`-grid of 300 rationals `k/60` on `U1`, `U2` and three more bad-signature `U` (`sgrid.py`) | 1500 | all stall, precision-independent; max 163 (`U2`, `s = 4/5`) |
| `U1` at rational truncations of `s*` (`near_sstar.py`) | 8 × 3 dps | finite, growing linearly in the digits (§3.4) |
| rank-3 blocks, random algebraic functionals; four policies (`block3.py`) | 1200 | no precision dependence |
| degenerate rank-3 blocks (74 types; `block3_degen.py`) | 888 per policy | no precision dependence |
| rank-4/5 blocks, random functionals (`block3.py 4/5`, `blk4.log`, `blk5.log`) | 2000 | one difference (greedy 1 vs 3 steps), an exact tie of two decreases (`blkdiff.py`) |
| at `s*` (`pair_greedy_search.py`, `pg4.log`, `pg5.log`) | 23 candidate pairs | 7 greedy runs precision-limited (infinite) |

No greedy run in these searches showed the signature of non-termination, a step count that grows with
the precision. The greedy run on `U_m`, found later by the first-found hunt, does show it (§9.6). The
38 runs whose counts differed between precisions were tie artifacts. `diverge.py`
traces one: at step 0, two moves have *exactly* equal decrease (`4.64684497…`), so the greedy
tie-break depends on rounding. When the hypotheses of Lemma 2.4(b) hold, an exact tie at rational `s ≠ 1`
forces the difference of the two decrease vectors into `V_0`. Such ties occur in odd rank (where
`V_0 ≠ 0`) and when the characteristic polynomial has further factors, both common for small entries.

Earlier data (`journal.md`): ~1800 random orders and ~650 planted triples, all terminating. This is
consistent: those used greedy at rational `s`, the regime still open. None of these searches planted a
Markov block whose alternating vector lies in `V`. That is the structure of counterexample D, which a
first-found hunt found within a few hundred rank-5 matrices (§9.6).

## 8. Reproduction

```
cd docs/adjacent-descent/termination
python3 certify_counterexamples.py            # A (greedy) and B (any-step); ends with ALL CHECKS PASSED
python3 certify_firstfound.py                 # A', C, D (first-found); ends with ALL FIRST-FOUND CHECKS PASSED
python3 tail_inspect.py "[[1,-3,3,-1],[0,1,0,-4],[0,0,1,-4],[0,0,0,1]]" 0 1 -1 60 12   # U1 tail
python3 near_sstar.py                         # §3.4
python3 ff_sstar.py                           # §9.1: first-found on U1 at s* and at truncations
python3 ff.py "[[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]]" alg   # D at the default s
python3 ff.py "[[1,3,3,3],[0,1,2,3],[0,0,1,3],[0,0,0,1]]" 2                            # C at s = 2
python3 rat_pair_search.py 4                  # §9.1: exact search that found C (~15 s)
python3 triple_trace.py 30                    # Prop. 2.3 on the line model
python3 certify_select.py                     # §10: counterexample E at SELECT's order; ALL SELECT CHECKS PASSED
python3 certify_select_batch.py               # §10: Theorem 10.1 on all 72 kerB suspects (13 certified)
python3 sel_hunt.py kerB 6 40000 5006 2       # §10.1 search (families rand | mcyc | plant | fnwalk | kerB)
```
`tt.py` holds the shared tools (eigen data with the sign rule, beacon, adjacent descent with policies).
`ff.py` is a line-by-line port of the user's `descend_adjacent` (first-found). The §9 searches are
`ff_hunt.py`, `dtype_search.py` and `rat_pair_search.py`, with logs in `ffh/` tallied by `ff_tally.py`.
`ff_triple_line.py` tests Prop. 9.2 on the line model, and `ffh/uc_check.py` runs D′ numerically.

One caveat for all searches: `tt.eigdata` silently returns `None` for some `U`. For example, for
`U_c` (D′) its tolerance-based `left_eigvec` fails at `1/ρ`. Such `U` were skipped as "no eigen data".
The certificates use exact eigenvectors instead.

## 9. The user's rule: first-found

`descend_adjacent` (`user-impl/is_mutation_acyclic_adj.sage`) works as follows:
* It examines the pairs `(a,b)` in `itertools.combinations` order: `(0,1), (0,2), …, (0,n−1), (1,2), …`.
* It skips a pair if `G_ab ≤ 0` or the pair is not wiggle-adjacent.
* For each remaining pair it tries `σ` (moved `b`, pivot `a`) first, then `σ⁻¹` (moved `a`). It takes
  the **first** move whose new height is strictly smaller.
* The reordering is `list(range(a)) + L + [a,b] + R + rest`. The new vector of a `σ` move goes just
  before `γ_a`, and that of a `σ⁻¹` move just after `γ_b`.
* `is_mutation_acyclic` uses `s = 2^{1/(2(n+1))}` by default. So `s² = 2^{1/(n+1)}` has degree `n+1`, and
  Lemma 2.4(c) applies.

`termination/ff.py` is a line-by-line Python port (mpmath; exact ties `|h_m − αh_p| = h_m` count as
inadmissible, as in exact arithmetic). It reproduces the orchestrator's checks:
* `U1` stalls after 1 step at `2^{1/10}`, `1.12` and `1.37`;
* `U2` stalls after 12, 11 and 7 steps at `2^{1/12}`, `1.12` and `1.37`;
* all counts agree at 60, 120 and 240 digits.

### 9.1 A pair at the front: A′ and C

**Lemma 9.1.** Suppose positions `(0,1)` of a state hold a pair `(x,y)` satisfying the hypothesis of
Proposition 2.2: `α = G_01 ≥ 3` and `ψ(x) = μ_±ψ(y)`. Then the first-found run from this state is
infinite and moves only positions `(0,1)`.

*Proof.* `(0,1)` is the first pair examined, and adjacent positions are always wiggle-adjacent. By
Proposition 2.2 the hypothesis persists after each pair move, and `G_01 = α` stays fixed.
* If `μ = μ_-`, `σ` is admissible and is taken.
* If `μ = μ_+`, `σ` is not admissible: its new height is `|1 − αμ_+|ψ(y) = μ_+²ψ(y) > ψ(y)`. So the rule
  takes `σ⁻¹`, which is admissible. ∎

**A′ (task 2(a)): `U1` at the exact `s*` of counterexample A.**
* At `s*`, `Γ_0 = (−e_0, e_1, −e_2, e_3)` with `G_01 = 3`, and `ψ(−e_0) = μ_-(3)ψ(e_1)` holds exactly, by
  the definition of `s*`.
* So the first-found run is infinite from step 0. It is `σ` at `(0,1)` forever, and
  `ψ(w_k) = μ_-^kψ(e_1) → 0`. Neither the greedy transient nor the Tail Lemma is needed.
* `certify_firstfound.py` Part A′ re-derives `s*`, the signs and `G_01` exactly or with intervals. It
  also replays the first 12 moves in interval arithmetic: all are `σ` at `(0,1)`.
* Numerically (`ff_sstar.py`) the run lasts 53/99/195/388 steps at 40/80/160/320 digits.
* At the truncations of `s*` to `k = 5/10/20/30/40` digits it lasts 10/16/28/41/53 steps, the same at
  60, 120 and 240 digits. These runs are finite, at about 1.2 steps per digit, and agree with the
  orchestrator's 41 steps at 30 digits.

**C: a rank-4 counterexample at a rational `s`.**
```
U_a = [[1,3,3,3],
       [0,1,2,3],
       [0,0,1,3],
       [0,0,0,1]]      s = 2  (also s = 1/2)
```
* **Spectrum.** `χ_c = (x−1)²(x²−7x+1)`. `ρ = (7+3√5)/2 = φ⁴ ≈ 6.854` is simple and strictly dominant;
  the other eigenvalues are `1, 1, ρ⁻¹`.
* **Form.** `A = U+Uᵀ` is degenerate: signature (1,2,1), `rad A = Q(e_1 − e_2)`.
* **Quiver.** `B_a = U_aᵀ − U_a` is acyclic: all arrows go `j → i` with `j > i`. So the identity order
  is the *reverse* of a topological order. `U_a` is not braid-equivalent to the Euler form `U_0` of
  that quiver, since `det A_a = 0 ≠ −720 = det(U_0 + U_0ᵀ)`.
* **Eigenvectors** (exact, Sage normalization).
  * `λ_+ = (1, 3/2 − 3√5/10, 3/2 − 3√5/10, 3/2 − √5/2)`.
  * `λ_-^{Sage} = τ(λ_+)`.
  * Sign rule: `χ(x,x) = −5`, so `η = −1`.
* **The pair.**
  * At `s = 2`: `ψ(e_0) = 3/2`, `ψ(e_1) = ψ(e_2) ≈ 0.5729`, and `ψ(e_0) = μ_+(3)ψ(e_1)` **exactly**
    (sympy, in `Q(√5)`).
  * At `s = 1/2`: `ψ(e_0) = μ_-(3)ψ(e_1)` exactly, with both values negative.
  * In both cases `G_01 = U_01 = 3` after normalization.
* **Genericity.**
  * `V_0 = ker(c−1)²` has the Z-basis `r = (0,−1,1,0)`, `v = (3,−5,0,3)`, and `A|_{V_0} = diag(0,−40)`.
    So no lattice vector of `V_0` has norm 2, and no real root lies in `V_0`.
  * By Lemma 2.4(b), `ψ_s` is generic at every rational `s ≠ 1`.
* **Conclusion.** By Lemma 9.1, the first-found run is infinite: `σ⁻¹` at `(0,1)` forever at `s = 2`,
  and `σ` forever at `s = 1/2`.
  * Certified: `certify_firstfound.py` Part C (exact identities, plus an interval replay of 10 moves).
  * Numerically: 72/144/288 steps at 60/120/240 digits.
  * Nearby rational `s` give short finite runs, for example 4 steps at `s = 2001/1000`. At the default
    `s = 2^{1/10}` the run stalls after 1 step.

*How C was found* (`rat_pair_search.py`, exhaustive over rank-4 `U` with `|U_ij| ≤ 4`, ~15 s).
* Setup: `ρ` quadratic (`f = x² − mx + 1`, `Q(ρ) = Q(√D)`), and the start pair `(0,1)` with
  `α = |U_01| ≥ 3` and `√(α²−4) = k√D ∈ Q(ρ)`.
* With `λ_{+,0} = 1` and `λ_- = ητ(λ_+)`, a short computation shows that the `s²` solving the pair
  condition is rational iff the rational part of `λ_{+,1}` equals `U_01/2`.
* Write `ε_0ε_1λ_{+,1} = α/2 + q√D`. Then `s² = −η(k−2q)/(k+2q)`.
* Results: the search found 64 solutions `(U, μ)` with rational `s²`, 16 of them with `s²` a rational
  square. All 16 are sign-equivalent to `U_a` with `s ∈ {2, 1/2}`. Bound 5 gives 176 solutions with
  rational `s²` but no new squares. Only one of these `U` (`s² = 5`) has `det A ≠ 0`.

### 9.2 An isolated Markov block under first-found

Use the line model of Proposition 2.3. The block vectors are `ε_i g_i`, with `A(g_i,g_j) = 2` for all
`i, j`. The signed points are `P_i = ψ(g_i)`, so the heights are `|P_i|` and `G_ij = 2ε_iε_j`.
* Every block move replaces the farther point `F` of a same-sign adjacent pair `(F, N)` by `2N − F`. The
  near value `N` moves into `F`'s slot, and `2N − F` goes into `N`'s slot.
* `(p,p+2)` is never wiggle-adjacent.
* For a same-sign pair exactly one of `σ, σ⁻¹` is admissible.
* The vector `g_1 − g_2 + g_3` and the number `K = P_1 − P_2 + P_3` are invariant.

**Proposition 9.2.** Run a single Markov block, with no other move ever taken, and `ψ` generic.
(a) Under the first-found order the run is finite if `K ≠ 0`. Once the signs are mixed, this holds
under *every* rule.
(b) If `K = 0` and `ψ` is injective on the block lattice modulo `g_1 − g_2 + g_3` (all ratios irrational),
the run is infinite under every rule and in every sign pattern, and the heights tend to `0`.

*Proof.*

*The all-same-sign state.* Here first-found moves `(p,p+1)` and keeps moving it. The pair *marches*
toward `0` with constant gap until one of its points crosses `0`. Genericity forbids landing on `0`.
After that the signs are mixed, and they stay mixed: a crossing turns a pattern with one same-sign pair
into another such pattern, or into a frozen `(+,−,+)` pattern.

*Phases.* In mixed patterns every move is forced. Call a maximal run of moves on one pair a *phase*.
* Within a phase the far point stays in the same slot.
* If that slot is the middle one, the crossing happens in the outer slot, and the result is frozen.
* So the run continues past a phase only if the far point is in the outer slot. The crossing then
  happens in the middle.

*The key identity.* Let `N_j` be the value that the crossing step of phase `j` puts into the outer slot,
`M_j` the new middle value, and `ε_j = sgn N_j`.
* The other outer slot still holds `N_{j−1}`.
* The signs are now `(ε_j, −ε_j, −ε_j)`, reading the outer slot of phase `j`, the middle, then the
  other outer slot.
* Hence `ε_jK = |N_j| + |M_j| − |N_{j−1}|`.
* Phase `j+1` continues only if `|N_{j−1}| > |M_j|`, so `ε_jK < |N_j|`.
* The crossing step of phase `j` lowers the total height by exactly `2|N_j|`.
* `ε_j` alternates, because phase `j+1` acts on the pair of sign `−ε_j`.

*(a)* If `K ≠ 0`, every second crossing lowers the total height by more than `2|K|`. So there are
finitely many phases, and each phase is finite because its gap is constant and positive.

*(b)* If `K = 0`, then `|N_{j−1}| = |N_j| + |M_j| > |M_j|`, so every phase continues. `P_2 = P_1 + P_3`
excludes the frozen patterns. If all signs agree, `P_2` is the largest point. A first phase on
`(p,p+1)` (the first-found choice) then has its far point in the middle and ends in the continuing
pattern `(−,+,+)`. A first phase on `(p+1,p+2)` ends, symmetrically, in `(+,+,−)`. Up to sign and mirror
image this is Proposition 2.5, the Euclidean algorithm. It never stops because the ratios are
irrational. ∎

So in an isolated block the first-found rule never sustains the robust triple mechanism of
Proposition 2.3. A Markov block can run forever under it only if `K = 0`. At rational `s ≠ 1` or at
the algebraic `s`, `K = 0` forces `g_1 − g_2 + g_3 ∈ V` (Lemma 2.4(b),(c)). Then `K = 0` holds for every
`s`, which is exactly what D uses.

### 9.3 Counterexample D: the user's program never stops

**A useful identity.** `ker(c+1) = ker B`, where `B = Uᵀ − U` is the exchange matrix: `cv = −v` iff
`Uᵀv = Uv` iff `Bv = 0`. Hence `λ_±` vanish on `ker B`, and **`ψ_s` vanishes on `ker B` for every `s`
and every normalization**. So `V ⊇ ker B`, and in odd rank `ker B ≠ 0` because `B` is skew. This is
where `s`-independent coincidences come from.

**Setting.** Let positions 0, 1, 2 carry a Markov block: `|U_01| = |U_02| = |U_12| = 2` and
`U_01U_02U_12 = 8`. Fix line-model signs `δ = (1, δ_1, δ_2)` with `δ_iδ_jU_ij = 2`, and put
`β = e_0 − δ_1e_1 + δ_2e_2`. Then `A(β,β) = 2`, and `β` is the invariant alternating vector of the
block. Let `Λ_B = span_Z(e_0,e_1,e_2)` and `φ_j = χ(·, e_j)|_{Λ_B} = (U_0j, U_1j, U_2j)` for `j ≥ 3`.

**Theorem 9.3.** Assume:
1. **(V)** `V ∩ span_Q(e_0,e_1,e_2) = Qβ`, and no real root lies in `V`.
2. **(chain)** Let `J = {j ≥ 3 : φ_j ≠ 0, φ_j(β) = 0}`. Every `k ≥ 3` lies in `J` or is preceded by some
   `j ∈ J` (`j < k`) in the precedence relation of the fixed entries `U_ab`, `a, b ≥ 3`.

Let `s > 0` be such that `ψ_s` is generic and `ker ψ_s ∩ Λ_B = Zβ`. This holds at the user's
`s = 2^{1/(2(n+1))}` by Lemma 2.4(c). It holds at every rational `s ≠ 1` by Lemma 2.4(b) when `f` is
palindromic and irreducible. It holds for all but countably many `s`.

Then the first-found run never stops:
* only positions 0, 1, 2 ever move;
* the block performs the Euclidean algorithm of Prop. 2.5 / 9.2(b);
* the three block heights tend to `0` (`|Z| = 3`).

If `β ∈ ker B`, then `φ_j(β) = (Bβ)_j = 0` holds automatically. In that case `J` is simply the set of
outside vertices joined to the triangle.

*Proof.*

*Hypotheses.* By (V) and Lemma 2.4(b),(c), `ψ_s` is generic at the named `s`, and its rational kernel
meets `Λ_B` in `Zβ`. Away from these values, each root `γ ∉ V` and each `v ∈ Λ_B \ Qβ` excludes at most
one value of `s²`.

*Block moves.* As long as only block moves happen:
* the line-model basis `(g_0, g_1, g_2)` (initially `(e_0, δ_1e_1, δ_2e_2)`) satisfies
  `g_0 − g_1 + g_2 = β`, so `K = ψ(β) = 0`;
* by Proposition 9.2(b) the block always has an admissible move, and its run is infinite in every sign
  pattern.

*First-found picks the block move.* That move is at `(0,1)` or `(1,2)`.
* A move at `(0,1)` is found first.
* For a move at `(1,2)`, the rule first examines `(0,1)`, `(0,2)` and the pairs `(0,k)`, `k ≥ 3`.
  * `(0,1)` is not a candidate (`G_01 = −2`). In a mixed sign pattern only one adjacent pair is a
    candidate. In the all-same-sign pattern both are, and the first-found block move is then at
    `(0,1)`.
  * `(0,2)` is not wiggle-adjacent, since `G_01, G_12 ≠ 0`.
  * For `j ∈ J`, `G_aj = ±φ_j(g_a)`. If `G_1j = G_2j = 0`, then `φ_j` vanishes on `g_1`, `g_2` and
    `β = g_0 − g_1 + g_2`, hence on `Λ_B`, a contradiction. So `1 ≺ j`, either directly or through `2`.
  * Positions `≥ 3` never move, so their mutual precedence is that of the fixed `U_ab`. By (chain),
    `1 ≺ k` for every `k ≥ 3`. With `0 ≺ 1`, no `(0,k)` is wiggle-adjacent.

So the rule never reaches a pair `(a,b)` with `a ≥ 1` other than `(1,2)`. ∎

**Instances.** `certify_firstfound.py` Part D checks (V) and (chain) exactly, and replays the first 40
first-found moves in interval arithmetic at `s = 2^{1/(2(n+1))}`, `28/25`, `2` and `1/2`. In every case
all 40 are block moves.

How each part of (V) is checked:
* `V = ker(χ_c/f)(c)` is computed exactly.
* The norm-2 vectors of `V ∩ Zⁿ` are enumerated, using that `A|_V` is positive definite in all three
  cases.
* Reflections preserve classes modulo `2Λ`. Each norm-2 vector is shown not to be a real root because
  its class modulo 2 is not in the orbit of the classes `e_i mod 2` under the reduced simple
  reflections.

| | `U` | `χ_c` | `ρ` | `V` | `J` |
|---|---|---|---|---|---|
| **D** | `U_m = [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]]` | `(x+1)(x⁴−27x³+88x²−27x+1)` | `23.27` | `Q(1,−1,1,0,0)` | `{3,4}` |
| **D′** | `U_c = [[1,-2,2,4,-2],[0,1,-2,0,5],[0,0,1,-4,-3],[0,0,0,1,4],[0,0,0,0,1]]` | `(x+1)(x⁴−96x³+590x²−96x+1)` | `89.41` | `Q(1,1,1,0,0)` | `{3,4}` |
| **D″** | `U_6 = [[1,2,2,0,-3,3],[0,1,2,-2,-2,3],[0,0,1,-2,1,0],[0,0,0,1,2,-3],[0,0,0,0,1,1],[0,0,0,0,0,1]]` | `(x+1)²(x⁴−65x³+227x²−65x+1)` | `61.32` | `ker(c+1)`, dim 2 | `{3,4,5}` |

In all three:
* `f` is irreducible and palindromic, `ρ` is real, simple and strictly dominant, `A` has signature
  (3,2) or (4,2), and `β ∈ ker B`;
* the only norm-2 vectors of `V` are `±β`, and they are not real roots (mod-2 orbits of 13, 8 and 30
  classes).

Further details:
* `B_m = U_mᵀ − U_m` has oriented cycles, for example `0→3→2→0`.
* D′ is the orchestrator's example. It is a Markov triangle `B_01 = B_12 = B_20 = 2` with
  `B_k0 + B_k1 + B_k2 = 0` for `k = 3, 4`, so `e_0 + e_1 + e_2 ∈ ker B`.
* D″ (found by `dtype_search.py`) is an even-rank instance, with `V = ker(c+1)` of dimension 2.

*Remarks.*
* In D, the move `(3,4)` is admissible from the start at the algebraic `s`: its new height is
  `1.474 < 2.283`. The first-found order never gets to it. In the 60-digit run it is taken only at
  step 325, when the block heights have hit the working precision.
* The proof never uses the sign rule or the normalization of `λ_±`. `K = 0` holds for every beacon in
  the family.
* `s = 1` is the only grid value where D stops (8 steps at 40 and 80 digits). This matches Lemma 2.4(b),
  which excludes `s = 1`.
* Numerically for D: 326/2159/2951 steps at 60/120/240 digits at the default `s`, and 286/1427/3339 at
  `s = 28/25`. On the grid `s = k/20` (`k = 1..40, 50, 60, 80, 100`), every run except `s = 1` gets longer
  from 40 to 80 digits.
* D′ at its default `s` starts with heights `(2.00334, 2.00329, 4.93·10⁻⁵, …)`. Its first Euclid phase
  alone is about 40000 steps long. Runs stop when precision runs out: at 41016 and 41364 steps (60 and
  120 digits) for the orchestrator, and at 41016 and 41366 for `ffh/uc_check.py`. Only then does an
  outside move `(3,4)` happen.
* The step counts are erratic because the Euclidean algorithm can have huge partial quotients, that is,
  very long phases.
* Random search (`dtype_search.py`, front block `U_01 = U_02 = U_12 = 2`, entries `≤ 3`). A *hit* is
  a `U` with `β ∈ V`, detected numerically.
  * Rank 5 (interrupted): 14 hits. Eight behave like D: six are precision-limited and two are at the
    3000-step cap inside a single long phase. The other six have quadratic `ρ = (7+3√5)/2` and stall
    within 3 steps. The three of these checked with `front_markov` have `dim V = 3` and violate (V)
    ("`V ∩ span(e_0,e_1,e_2)` is a line" fails). One of them even has `ψ(e_0) = 0`.
  * Rank 6: 4 hits among 1510 tested `U`, all with growing or capped step counts.
  * Rank 7: no hit among 1070 tested `U`.
  * Rank 4 (interrupted): no hit.

### 9.4 What the algebraic `s` does exclude

At `s² = 2^{1/(n+1)}` (Lemma 2.4(c)), every exact coincidence among heights comes from the
`s`-independent space `V`. Consequently:
* **Pair mechanism (`|Z| = 2`).** The non-degenerate case is impossible. The degenerate case is
  impossible if `n ≤ 4` or `V = 0` (Proposition 9.5).
* **`K = 0` Markov block.** It needs its alternating vector in `V`, for example in `ker B`. Then it is
  `s`-independent, as in D.
* **Robust triple (Prop. 2.3).** It is not realized by first-found in an isolated block (Prop. 9.2).
* **Finite windows.** Rank `≤ 3`, Case A and the Lorentzian case terminate for every rule.

### 9.5 The pair mechanism at the algebraic `s`

**Proposition 9.5.** Let `λ_± ∈ Q(ρ)ⁿ` and `s² = 2^{1/(n+1)}`. In an infinite run (any rule) with
`|Z| = 2`, the pair is degenerate in the sense of Theorem 5.1(e): `λ_+(x − μy) = λ_-(x − μy) = 0`, and
`μ ∈ Q(ρ)`. Moreover, let `O = ker(lcm(f,f*))(c)` and `V' = ker(χ_c/lcm(f,f*))(c)` (so `V' = V`), and
write `x = x_O + x_V`, `y = y_O + y_V`. Then
`A(x_V,x_V) − α'A(x_V,y_V) + A(y_V,y_V) = 4 − α'² < 0`, where `α' = A(x,y)`.
In particular `V ≠ 0`. So the pair mechanism is impossible at this `s` whenever `V = 0`, and always
when `n ≤ 4`.

*Proof.* Let `d = [Q(ρ):Q]`, `M = n+1`, `F = Q(ρ, μ)` and `e = [F:Q(ρ)] ∈ {1,2}`. Suppose
`z_+ = λ_+(x − μy) ≠ 0`. Then `s² = −z_-/z_+ ∈ F`, so `M = [Q(s²):Q]` divides `de`.
* *`e = 1`.* Then `M | d ≤ n`, which is impossible.
* *`e = 2`.* Then `M | 2d` and `2d ≤ 2n < 2M`, so `2d = M` and `F = Q(s²) = Q(2^{1/M})`.
  * *If `f ≠ ±f*`:* `f f*` divides `χ_c`, so `2d ≤ n < M`. Impossible.
  * *If `f = ±f*` and `d` is odd:* an irreducible (anti)palindromic polynomial of odd degree `> 1` has
    the root `∓1`. Impossible.
  * *If `f = ±f*` and `d` is even:* `Aut(F) = {1, θ}` with `θ(2^{1/M}) = −2^{1/M}`, because `F ⊂ R` and
    `M` is even. `F/Q(ρ)` is quadratic, hence Galois, so `Q(ρ) = F^θ = Q(2^{1/d})`. Then
    `F = Q(ρ)(√m)` with `m = α²−4 > 0`, and also `F = Q(ρ)(2^{1/M})` with `(2^{1/M})² = 2^{1/d}`. By
    Kummer theory `m/2^{1/d}` is a square in `Q(ρ)`. Taking norms from `Q(2^{1/d})` to `Q`,
    `Nm(m/2^{1/d}) = m^d / Nm(2^{1/d}) = m^d/(−2) < 0`, which cannot be a square.

So `z_+ = 0`, and then `z_- = 0`. If `μ ∉ Q(ρ)`, then `λ_+(x), λ_+(y) ∈ Q(ρ)` would both vanish, and
`ψ(y) = 0`. So `μ ∈ Q(ρ)`.

*The identity.*
* *The operators.* `λ_+` kills every component except the one in `O_+ = ker f(c)`, and
  `β ↦ λ_+(β)` is an isomorphism `O_+ ≅ Q(ρ)` under which `c` acts as `ρ`. So `λ_+(x) = μλ_+(y)` says
  `x_{O+} = T_+y_{O+}`, where `T_+ = p(c)` and `p(ρ) = μ`. Likewise, using `O_- = ker f*(c)`,
  `x_{O-} = T_-y_{O-}` with `T_- = p(c⁻¹)`. Since `c` is an `A`-isometry,
  `A(T_+u, w) = A(u, T_-w)`.
* *Palindromic case.* Here `O_+ = O_- = O`. The two descriptions of `x_O` give
  `μ = p(ρ) = τ(μ)`, so `T := T_+ ∈ Q[c+c⁻¹]|_O` is self-adjoint. Hence
  `A(x_O,x_O) = A(y_O, T²y_O) = α'A(y_O,x_O) − A(y_O,y_O)`, using `T² = α'T − 1` (which is
  `μ² − α'μ + 1 = 0`).
* *Non-palindromic case.* `O_±` are `A`-isotropic, and the same computation on `A(x_{O+}, x_{O-})`
  gives the same identity `A(x_O,x_O) − α'A(x_O,y_O) + A(y_O,y_O) = 0`.
* *Conclusion.* `O ⊥_A V'`. Subtracting the identity from `A(x,x) − α'A(x,y) + A(y,y) = 4 − α'²`
  gives the claim.

*The case `n ≤ 4`.* If `f` is palindromic, `μ ∈ Q(ρ+ρ⁻¹)` is a quadratic irrationality, so `d ≥ 4`, and
`V ≠ 0` forces `n ≥ 5`. If `f` is not palindromic, `d ≥ 2` and `n ≥ 2d + 1 ≥ 5`. ∎

At rational `s` the degree argument is unavailable. C shows that the non-degenerate pair mechanism
really occurs there.

### 9.6 Numerics for the first-found rule

All runs use the port `ff.py`. Each runs at 60 and 120 digits, with 240 digits for suspects. The
`s`-values are the default `2^{1/(2(n+1))}` and `28/25, 77/100, 161/100, 137/100, 613/1000, 291/100`.
Only non-Lorentzian `U` with a strictly dominant real `ρ` are counted.

| experiment (`ff_hunt.py`, logs `ffh/`) | `U` tested / runs | result |
|---|---|---|
| random `U`, entries `≤ 3` / `≤ 4` (rank 4), `≤ 2,3,4` (ranks 5–7) | rank 4: 2881 / 20167; rank 5: 1154 / 8078; rank 6: 463 / 3241; rank 7: 187 / 1309 | all stall or obtuse, except one timeout each in ranks 4 and 5 (finite `α = 2` translations, see below) and 8 precision-dependent rank-5 runs (all non-generic `ψ`); max 1075 / 1149 / 454 / 125 steps |
| planted Markov block at a random position, ranks 5–7 | 372 / 2604 | 12 precision-dependent runs: `U_m` at all 7 `s` (D), and one non-generic `U` at 5 `s`; max 3455 steps |
| planted `|U_{p,p+1}| ∈ {3,4,5}`, ranks 4–7 | 760 / 5320 | 3 precision-dependent runs, non-generic `ψ`; max 175 steps |
| near-bad `s`: rational `s` rounding a start-pair `s*` to 2/4/6 digits, ranks 4–6 | 488 / 2138 | 28 precision-dependent runs, all at absurd `s ≈ 10³⁰`; max 196 steps |
| front-block `K = 0` search (`dtype_search.py`), ranks 4–7 | see §9.3 | D-type runs, plus hits rejected by (V) |

Two rank-4 hunts did not finish within the session and are not counted: random entries `≤ 2`, and
planted Markov blocks.

*Precision-dependent runs.* Every precision-dependent run belongs to one of three classes:
* `U_m` itself, at all 7 `s` (this is how D was found);
* non-generic `ψ` (a simple root lies in `V`, so `ψ(e_i) = 0` exactly, for every `s`);
* `nearpair` runs at absurd `s ≈ 10^{30}`, where `λ_-/s` falls below the working precision.

Both timeouts (cap 4000) are `α = 2` pairs translating by a tiny gap, and both stop:
* `[[1,1,4,3,-1],[0,1,4,0,0],[0,0,1,2,-2],[0,0,0,1,-1],[0,0,0,0,1]]` at `s = 28/25`: gap `≈ 2.65·10⁻⁴`,
  stops after 7593 steps;
* `[[1,3,-3,2],[0,1,1,-3],[0,0,1,-2],[0,0,0,1]]` at the algebraic `s`: rank 4, `χ_c` irreducible, gap
  `≈ 5.5·10⁻⁴`, stops after 5588 steps.

No rank-4 run at the algebraic `s` showed precision dependence. This is consistent with Question 1:
these are mostly `U` with `V = 0`.

**Greedy on `U_m`.** The greedy rule takes one outside move, `(3,4)` at step 3. After that it moves only
the `K = 0` block. At 200 digits and `s = 28/25, 2^{1/12}, 1/2` no move outside the block is admissible
after step 3, over 600 steps. At `s = 2` none is admissible at all. The greedy runs give 289 steps at
60 digits and 3339 at 240 digits for `s = 28/25`, so they are precision-limited. At 120 digits the run
cycles in rounding noise once the heights reach `10⁻⁶⁰`. To prove the run infinite one would have to
exclude an outside `σ` at some `(a,j)`, which needs `G_aj h_a < 2h_j`. The products `G_aj h_a` behave
like `1/(partial quotient)`, so we have no proof.

### 9.7 Answers

* **(a)** At the exact `s*` of counterexample A, the first-found run is infinite. It is the pair at
  `(0,1)` from step 0 (Lemma 9.1). Certified by `certify_counterexamples.py` Part A (for `s*`) and
  `certify_firstfound.py` Part A′.
* **(b), algebraic `s`.** Refuted. At `s = 2^{1/(2(n+1))}` the user's `descend_adjacent` never stops on
  `U_m` (D), on the orchestrator's `U_c` (D′) and on the rank-6 `U_6` (D″) (Theorem 9.3, certified by
  Part D).
  * The mechanism is a Markov triangle at positions 0–2 whose alternating vector lies in
    `ker B = ker(c+1)`. Then `K = 0` for every `s`, the block runs the Euclidean algorithm with forced
    moves, and the first-found order never looks past the block.
  * What survives is in §9.4: rank `≤ 3`, finite windows, no pair mechanism if `V = 0` or `n ≤ 4`, and
    no first-found triple in an isolated block unless `K = 0`.
  * Every known failure at this `s` needs `V ≠ 0`, an `s`-independent coincidence.
  * Open (Question 1): does the first-found run terminate at this `s` whenever `V = 0`?
* **(b), rational `s`.** Refuted.
  * `U_m`, `U_c` and `U_6` fail at every rational `s ≠ 1` (Theorem 9.3).
  * `U_a` fails at `s = 2` and `s = 1/2` (Lemma 9.1 with an exact pair).
  * Rational `s` near `s*` (A) or near `2` (C) gives finite but arbitrarily long runs.

## 10. SELECT's order (the orchestrator's pipeline)

SELECT (`selected_order()` in `docs/adjacent-descent/selected_search.py`) picks one order:
* a totally proper order from `Λ(B)`,
* then the Perron rule,
* then the `λ_+` sign test.

The question is whether the user's first-found descent can run forever at SELECT's order. Only **NO**
inputs (not mutation-acyclic) that pass SELECT matter: at YES inputs SELECT's order is Case A, where
every run halts (Theorem 1).

**Answer: yes, it can.** We give a certified counterexample (§10.2) and 12 further certified instances.
All of them come from one structured family, `kerB` (§10.1). Every other family halted in all of the
~32 500 NO inputs tested.

### 10.1 Search (`sel_hunt.py`, logs `ffh/sel_*.log`)

Each input `B` is kept only if all of the following hold:
* `B` is connected;
* SELECT passes;
* `B` is NO, either by the vortex or BBH-subquiver filters, or by `decide()`, or by construction;
* the eigen data exist (computed with mpmath `eig`, Sage normalization and the sign rule).

Each kept input is run at SELECT's order with first-found, at 60 and 120 digits (240 for suspects), with
a 6000-step cap. The `s` values are:
* the user's `2^{1/(2(n+1))}`, `1.12` and `0.77`;
* near-bad `s`: rationals rounding the pair-special `s*` of start pairs to 2 and 4 digits.

| family | what it is | NO inputs passing SELECT / runs | result |
|---|---|---|---|
| `rand`, `n = 4..8`, `|b| ≤ 2,3,4` | random; NO by vortex, BBH triangle or `decide()` | 17 369 / 53 219 | all halt, precision-independent; max 5588 steps |
| `mcyc`, `n = 4..8` | planted BBH mutation-cyclic triangle `(2,2,2), (3,3,3), (2,3,3), (3,3,4), (3,4,4), (4,4,4)` | 7 157 / 22 549 | all halt; one 6000-step timeout, which is an `α = 2` translation with gap `2·10⁻⁵` (finite) |
| `plant`, `n = 6,7` | a *hard* NO core (no vortex, no BBH triangle, `decide()` NO; `n = 4,5`) planted as a full subquiver | 830 / 2 536 | all halt, max 312 steps |
| `fnwalk`, `n = 5` | random mutation walks from hard NO cores | 7 067 / 21 845 | all halt, max 875 steps |
| `kerB`, `n = 5..8` | Markov triangle on 3 random vertices; every other vertex has zero row-sum on it, so `e_i+e_j+e_k ∈ ker B` | 97 / 295 (`n = 5`: none passes SELECT) | **189 precision-dependent runs (131/50/8 for `n = 6/7/8`)**, at all three standard `s` |

Further notes on coverage:
* The Fomin–Neville quiver `Q = (1,2,−2,0,−2,2)` passes SELECT, with order `(3,0,1,2)`, and halts.
* The forkless 4-vertex Fomin–Neville pair fails SELECT ("type none").
* `fnwalk` from `Q` (`n = 4`) was stopped unfinished. Its only suspects are inputs whose entries reached
  about `4·10⁸`, beyond what 60 digits resolve.
* The hunts `rand n=5 |b|≤2` and `plant n=8` were stopped unfinished and are not counted.
* D's quiver `B_m` passes SELECT with order `(1,0,3,2,4)`. There the triangle is not contiguous at the
  front, and the run halts after 2–21 steps at every `s` tried.

The kerB suspects, in more detail:
* Their `K = 0` block sits at positions `3–5` (28 inputs), `2–4` (10) or `4–6` (4). In 29 inputs it is
  not contiguous at the start, and the wiggles make it contiguous later. It is **never** at positions
  `0–2`, so Theorem 9.3 does not apply directly.
* `sel_margin_all.py` ran all 72 distinct kerB suspects at 300 digits for up to 1500 steps. About 60
  reach the cap, with heights down to `10⁻²⁰…10⁻¹³⁵`.
* In those runs, no pair examined before the chosen block move is ever a candidate (`G > 0` and
  wiggle-adjacent). The one exception has candidates whose admissibility ratios are `2.07` and `1.61`,
  so they are inadmissible.

### 10.2 The tail-block theorem and the certified counterexample E

**Lemma 10.0.** Let positions `L, M, R = p, p+1, p+2` hold a Markov block in a mixed pattern with
`K = 0`. Write `g_L, g_M, g_R` for the line-model vectors and `P = ψ(g)`.
1. `w_M = w_L + w_R` for `w = (ψ(g), φ(g))`, where `φ` is any linear functional vanishing on
   `β = g_L − g_M + g_R`.
2. `sgn P_L = −sgn P_R` stays constant forever.
3. Every block move is `w_L ← w_L + w_R` (if `|P_L| > |P_R|`) or `w_R ← w_L + w_R` (otherwise).
4. If `β ∈ ker B`, then `φ_a := χ(γ_a, ·)` vanishes on `β` for every position `a ≠ p, p+1, p+2`.

*Proof.* Parts 1–3 are Prop. 9.2's phase analysis written in the basis `(g_L, g_R)`: the far point is
always an outer slot, and `K = 0` gives `g_M ≡ g_L + g_R` modulo `β`.

For part 4, `β ∈ ker B` makes `χ(β, x) = χ(x, β)` for all `x`. For `a < p`, `χ(β, γ_a) = 0` because
the Gram matrix is upper unitriangular. Hence `χ(γ_a, β) = 0`. For `a > p+2`, `χ(β, γ_a) = χ(γ_a, β) = 0`
for the same reason. ∎

So if two integer values `Q_L = φ_a(g_L)` and `Q_R = φ_a(g_R)` are ever nonzero and of the same sign,
they stay so, and `|Q|` never decreases. Since `G_{a,b} = sgn(P_b)·Q_b`:
* `G_{a,L} = σQ_L` has a fixed sign, where `σ = sgn P_L`;
* `G_{a,R} = −σQ_R` has the opposite fixed sign;
* `G_{a,M}` alternates;
* the zero pattern of `G`, and hence the precedence relation, is constant from then on.

**Theorem 10.1 (tail block).** Suppose that at some time `T` of a first-found run:
* (a) positions `n−3, n−2, n−1` hold a Markov block in a mixed pattern whose alternating vector `β`
  lies in `ker B`, and (V) of Theorem 9.3 holds for `span(block)`;
* (b) for each prefix position `a`, either `Q_L = Q_R = 0`, or both are nonzero of the same sign;
* (c) in the constant precedence relation, every wiggle-adjacent prefix–block pair has `G ≤ 0` forever.
  That is: for `b = L`, `σQ_L ≤ 0`; for `b = R`, `−σQ_R ≤ 0`; for `b = M`, `Q_L + Q_R = 0`;
* (d) no pair of prefix positions has an admissible move.

Then the run never stops: from `T` on it moves only the block, and the block heights tend to `0`.

*Proof.* We argue by induction on `t ≥ T`. The prefix vectors and heights are fixed, so the prefix
pairs stay inadmissible by (d). The prefix–block pairs are non-candidates by (b), (c) and Lemma 10.0.
The rule examines all of these before the block pairs. In a mixed `K = 0` block exactly one block move
is admissible (`(L,R)` is not wiggle-adjacent), so the rule takes it.

That move keeps (a)–(c), by Lemma 10.0. By (V) and Lemma 2.4(b),(c), `ψ` is generic and the ratios are
irrational at the algebraic `s` and at rational `s ≠ 1`. So Prop. 9.2(b) never stops. ∎

**Counterexample E** (`certify_select.py`, "ALL SELECT CHECKS PASSED").
```
B_E = [[ 0, 2, 1,-1,-1, 0],
       [-2, 0, 0, 0,-2, 0],
       [-1, 0, 0,-2, 0, 2],
       [ 1, 0, 2, 0, 2,-2],
       [ 1, 2, 0,-2, 0, 2],
       [ 0, 0,-2, 2,-2, 0]]
```
* **NO input.** It has the BBH Markov triangle on vertices `(2,3,5)`, and `decide()` returns NO.
* **SELECT passes.** The order is `(4,0,1,2,5,3)`, giving
  `U = [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],[0,0,0,0,1,-2],[0,0,0,0,0,1]]`.
* **Spectrum.** `χ_c = (x+1)²(x⁴−15x³+32x²−15x+1)`, and `ρ ≈ 12.544` is real, simple and strictly
  dominant.
* **`V` and genericity.** `V = ker(c+1) = ker B` has dimension 2, and `V ∩ span(e_3,e_4,e_5) = Q(e_3+e_4+e_5)`.
  The only norm-2 vectors of `V` are `±(e_3+e_4+e_5)`, which is not a real root (mod-2 orbit of 14
  classes).
* **The run.** Both at the user's `s = 2^{1/14}` and at `s = 28/25`, the interval replay of the first 4
  moves (all inside the tail block) reaches a state satisfying (a)–(d):
  * `σ = 1`;
  * the prefix data `(Q_L, Q_R)` are `(2,2)` for position 0, `(−3,−2)` for position 1, and `(0,0)` for
    position 2;
  * so `G_13 < 0` forever, and `1 ≺ 3` blocks `(0,3),(0,4),(0,5),(1,4),(1,5)`.

  A further 60 replayed moves are all block moves. By Theorem 10.1, the first-found run at SELECT's
  order never stops.

`certify_select_batch.py` (log `ffh/certify_select_batch.log`) certifies **13** of the 72 kerB suspects
at the algebraic `s`, all of rank 6, with transients of 3–7 steps. The other 59 fail limitations of
the script, not the phenomenon:
* the block is not at the end, or `V ∩ span(end slots)` is not the `β`-line;
* the spectrum is complex, which `spectral()` does not handle;
* `A|_V` is indefinite;
* a non-tail move occurs in the transient.

### 10.3 What this says

* **SELECT + first-found adjacent descent does not always terminate on NO inputs.** The failure is the
  `s`-independent mechanism of §9 (a `K = 0` Markov block forced by `ker B`). Here it sits at the end of
  the order and is protected by sign constancy (Lemma 10.0) instead of by position.
* **No other mechanism appeared.** In ~32 500 NO inputs from the other families no run was even
  precision-dependent. This includes hard NO cores, mutation-cyclic subquivers, Fomin–Neville walks,
  ranks up to 8, and near-bad `s`. In particular, nothing infinite appeared at SELECT's order in any
  family other than `kerB`.
* **The kerB family rarely passes SELECT:** 0 of 40 000 at `n = 5`, 71 at `n = 6`, 22 at `n = 7`, 4 at
  `n = 8`. When it passes, most runs are infinite.
* **Possible repair** (not implemented): before descending, compute `V ⊇ ker B` exactly. Treat a
  Markov block whose alternating vector lies in `V` as terminal, or quotient by `V`. Every
  non-terminating mechanism found at the algebraic `s` uses such a vector.
