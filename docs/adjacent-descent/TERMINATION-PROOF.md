# Termination of the first-found adjacent descent: what is proved

2026-11-20. Proof agent. Journal: `proof-journal.md`. Scripts: `proof/`. Notation and background:
`TERMINATION.md` (cited as T§…; for example T-Thm 5.1, T-Lemma 2.4(c), T-Prop 9.5). Not refereed.

## Status

> **Superseded (note added 2026-11-29).** The open regimes below were closed on 2026-11-28 by insight rounds 3, 5
> and 6 (`PROVER-INSIGHTS.md`). With structural rules every run halts, with no cap, for every `n`, `U` and `V`.
> * Minimal complete set: Pair + the quotient rule on height-sorted prefixes (with its `J ≤ 0` and `F < r`
>   clauses) + Flip.
> * Equivalent set: Pair + ICC + J + path shadow.
> * See `docs/STOPPING-CONDITION.md` Part B.
>
> The text below is the pre-round-5 analysis.

The question was whether `descend_adjacent` (user-impl/is_mutation_acyclic_adj.sage) always stops,
first at the algebraic default `s = 2^{1/(2(n+1))}`, and later (orchestrator's refocus) at the order
picked by SELECT.

* **Unconditionally: no.** The counterexample agent certified counterexample D (T§9.3): a Markov triangle
  whose alternating vector lies in `ker B = ker(c+1)`. Then `ψ_s` vanishes on that vector for every `s`,
  and the triangle runs the Euclidean algorithm forever. Theorem 3.1 below shows why this is the
  natural failure: it is a *positive semidefinite* regime, and those regimes need `ψ` to vanish on a
  lattice.
* **At SELECT's order: not proved.** It is probably false when `V ≠ 0` (§5). SELECT's hypotheses are
  sign conditions on the starting frame, and none of the arguments below uses them. All theorems below
  hold at every order, so in particular at SELECT's order.
* **Proved** (new here unless marked):
  1. *(Theorem 2.1; overlaps T-Prop 9.5.)* At the algebraic `s`, `|Z| = 2` is impossible unless
     `V ≠ 0`. The proof of the non-degenerate case is independent of T-Prop 9.5.
  2. *(Theorem 3.1, any rule, any `s`.)* If the lattice `M` spanned by the vanishing particles is
     positive semidefinite for `A`, then `ψ` vanishes on the nonzero sublattice `(1 − c_M)M`. At the
     algebraic `s` this lattice lies in `V`.
  3. *(Theorem 3.3, structure.)* At the algebraic `s`, every infinite run (any rule) has `Z = ∅`, or
     `|Z| ≥ 3` with `A|_M` indefinite, or else it uses `V ≠ 0` in an explicit way. If `V = 0` only the
     first two remain.
  4. *(Lemma 4.1, first-found.)* Suffix reduction: the active part of an infinite first-found run is an
     autonomous first-found run of a suffix block.
  5. *(Theorem 4.2, first-found.)* Every first-found run on a state whose form has rank one terminates,
     whenever `ψ` is injective on its lattice. This holds in every rank `k` and includes `Z = ∅`. The
     any-step reading fails here (T-Prop 2.3). T-Prop 9.2(a) is the case `k = 3`.
  6. *(Lemma 4.4, first-found, partial.)* In a `Z = ∅` run, late moves that land at the front pair have
     `α ≥ 3`.
  7. *(Theorem 6.2, stopping rules.)* Two cheap exact tests (R1 for pairs, R3 for semidefinite
     subsets) do two things:
     * they never change the program's answer on a run that halts (R1 and R2 self-contained; R3 uses
       standard facts on exceptional sequences);
     * they make the program halt on every input, except possibly when the first-found run is infinite
       with `Z = ∅`, or with `|Z| ≥ 3` and `A|_M` indefinite.
  8. *(§10, the patch {Tri, R1}.)* The rank-one-triple detector never changes an answer, and this is
     proved without literature (Lemma 10.1: a rank-one triple forces infinitely many roots of bounded
     height). With R1 it catches every vanishing-particle regime except two kinds: indefinite lattices
     with `|Z| ≥ 3`, and semidefinite ones of rank `≥ 2`, which need `dim V ≥ 2`.
     * If `dim V ≤ 1`, non-halting of the patched program reduces exactly to `Z = ∅` or an indefinite
       `|Z| ≥ 3` regime with no rank-one triple (Thm 10.4, Cor 10.5).
     * Halting on every input is **not** proved for any detector patch.
* **Open** (§7 and §10.3): at the algebraic `s` with `V = 0`, exclude first-found runs with `Z = ∅` or
  with an indefinite `|Z| ≥ 3` lattice. This is T-Question 1, now reduced to these two regimes.

## 0. Setting

As in T§0. `U` is integer upper unitriangular, `χ(x,y) = xᵀUy`, `A = χ + χᵀ`, `c = −U⁻¹Uᵀ`. `ρ` is a
simple, strictly dominant, real eigenvalue with `|ρ| > 1`. `λ_±` are left eigenvectors for `ρ^{±1}`,
normalized with first nonzero entry 1 and related by the sign rule. `ψ = ψ_s = sλ_+ + s⁻¹λ_-`.

* `K = Q(ρ)` and `d = [K:Q]`. `f` is the minimal polynomial of `ρ`, `f*` that of `1/ρ`, and `χ_c` the
  characteristic polynomial.
* `f` is *palindromic* if `f = f*`. Then `τ: ρ ↦ 1/ρ` is an automorphism of `K`, with fixed field
  `K⁺ = Q(ρ + ρ⁻¹)`.
* `h = χ_c / lcm(f, f*)` and `V = ker h(c) ∩ Qⁿ`. By T-Lemma 2.4(c), at the algebraic `s` a rational
  `β` has `ψ(β) = 0` iff `β ∈ V`, and `ψ` vanishes on all of `V` for every `s`.
* `V = 0` iff `χ_c ∈ {f, f·f*}`. In odd rank `V ⊇ ker(c+1) = ker B ≠ 0`.

**States and moves.** A state is an ordered basis `Γ = (γ_0,…,γ_{n−1})` with upper unitriangular Gram
matrix `G_ab = χ(γ_a,γ_b)` and heights `h_a = ψ(γ_a) > 0`. For `a < b`, `G_ab = A(γ_a,γ_b)`. Moves are
as in T§0. The **first-found rule** scans pairs `a < b` in lexicographic order. It skips a pair unless
`α = G_ab > 0` and the pair is wiggle-adjacent (no `r` with `a ≺ r ≺ b`). It tries `σ` (replace `γ_b`)
before `σ⁻¹` (replace `γ_a`) and takes the first admissible move. The reordering is
`range(a) + L + [a,b] + R + range(b+1,n)`, with `L = {r ∈ (a,b) : r ≺ b}`. The moved pair lands at
positions `p, p+1` with `p = a + |L|`.

**Facts used** (T§0, PROOF.md "Invariants"):
* every vector of a run lies in `Δ_U`;
* particle heights are non-increasing;
* the total height strictly decreases;
* `s_{γ_0} ⋯ s_{γ_{n−1}} = c` at every state.

`R_H = {β ∈ Δ_U : |ψ(β)| ≤ H}`, where `H` is the largest initial height.

**T-Theorem 5.1** (checked; used throughout). In an infinite run, let `L_i` be the limit height of
particle `i` and `Z = {i : L_i = 0}`. Then:
* (a) `Z`-particles move infinitely often, and their vectors tend to infinity;
* (b) after some time `T`, every move whose mover is in `Z` has its pivot in `Z`;
* (c) after `T`, `M = span_Z{γ_i : i ∈ Z}` is constant of rank `|Z|`, and `ψ` vanishes on a nonzero
  `A`-isotropic vector of `M_R`;
* (d) `|Z| ≠ 1`;
* (e) if `|Z| = 2`, then `α = |A(γ_i,γ_j)| ≥ 3` is constant, and `ψ` vanishes on an isotropic vector of
  the pair's span at all late times.

## 1. Results at a glance

| result | rule | hypothesis | conclusion |
|---|---|---|---|
| Thm 2.1 | any | algebraic `s` | `|Z| = 2` forces the degenerate case, `μ ∈ K` (`μ ∈ K⁺` if `f` palindromic) and `V ≠ 0` |
| Thm 3.1 | any | any `s`; `A|_M` positive semidefinite | `ψ((1−c_M)M) = 0`, a lattice of rank `rk A|_M ≥ 1` |
| Thm 3.3 | any | algebraic `s` | infinite ⇒ `Z = ∅`, or `|Z| ≥ 3` indefinite, or `V ≠ 0` used as in (b)/(c) |
| T-Prop 1.4 | any | `n ≤ 3` | terminates |
| Lemma 4.1 | first-found | — | suffix reduction |
| Thm 4.2 | first-found | `A` of rank 1 on the lattice, `ψ` injective there | terminates (every `k`) |
| Lemma 4.4 | first-found | `Z = ∅` | late front-pair moves have `α ≥ 3` |
| Thm 6.2 | first-found + R1, R3 | — | same answers; halts outside the two residual regimes |

## 2. The pair regime at the algebraic `s`

**Theorem 2.1.** Let `s² = 2^{1/(n+1)}`. Assume `λ_± ∈ Kⁿ`, and, if `f` is palindromic,
`λ_- = κ·τ(λ_+)` for some `κ ∈ K*`; both hold for the Sage normalization, with `κ = ±1`. Let `x, y` be
lattice vectors with `ψ(y) ≠ 0`, and let `μ` be a root of `μ² − aμ + 1`, where `a = A(x,y)` and
`|a| ≥ 3`. If `ψ(x − μy) = 0`, then:
* (i) `λ_+(x − μy) = λ_-(x − μy) = 0`;
* (ii) `μ ∈ K`, and `μ ∈ K⁺` if `f` is palindromic;
* (iii) if moreover `A(x,x) = A(y,y) = 2`, then `V ≠ 0`.

So in an infinite run (any rule) at the algebraic `s` with `V = 0`, `|Z| ≠ 2`.

*Proof.* Write `P(ν) = λ_+(x) − νλ_+(y)` and `Q(ν) = τ(λ_+(x)) − ντ(λ_+(y))` (palindromic case). Note that
`[Q(s²):Q] = n+1` (Eisenstein), and `F := K(μ) ⊂ R` has degree `2d` or `d` over `Q`.

(i) Suppose `P(μ) ≠ 0`. Then `s² = −λ_-(x−μy)/P(μ) ∈ F`, so `n+1` divides `[F:Q] ∈ {d, 2d}`.
* If `μ ∈ K`, then `n+1 | d ≤ n`, which is impossible.
* If `μ ∉ K`, then `n+1 | 2d ≤ 2n`, so `2d = n+1` and `F = Q(s²)`.
  * If `f` is not palindromic, `f·f*` divides `χ_c`, so `2d ≤ n`. Contradiction.
  * So `f` is palindromic. It then has even degree, since an irreducible palindromic polynomial of odd
    degree vanishes at `−1`.
* Let `σ` be the nontrivial automorphism of `F/K`, so `σ(μ) = μ' = 1/μ`. It is an automorphism of
  `F = Q(s²) ⊂ R`, so it maps `s²` to a real root of `X^{n+1} − 2`, and `σ ≠ id` forces `σ(s²) = −s²`.
* Extend `τ` to an embedding `ι: F → C`. Then `ι(s²) = ζs²` with `ζ^{n+1} = 1`.
  * If `ζ = ±1`, then `ι(F) = F` and `ι ∈ Aut(F) = {id, σ}`. Both restrict to the identity on `K`,
    whereas `ι|_K = τ ≠ id`. So `ζ ∉ R`.
  * Put `ν = ι(μ) ∈ {μ, μ'}`, a root of the same rational quadratic.
* The relation is `s²P(μ) = −κQ(μ)`. Applying `σ` gives `s²P(μ') = κQ(μ')`. Applying `ι` gives
  `ζs²Q(ν) = −τ(κ)P(ν)`. Here `P(μ') = σ(P(μ)) ≠ 0`.
  * If `ν = μ`: eliminating `Q(μ)` gives `ζs⁴ = κτ(κ)`.
  * If `ν = μ'`: it gives `ζs⁴ = −κτ(κ)`.
  * Both right-hand sides are real (`κτ(κ) = N_{K/K⁺}κ`), but `ζ ∉ R`. Contradiction.

So `P(μ) = 0`, and then `λ_-(x − μy) = 0` because `ψ(x−μy) = 0`.

(ii) If `μ ∉ K`, then `P(μ) = 0` forces `λ_+(x) = λ_+(y) = 0`. By (i) also `λ_-(y) = 0`, so
`ψ(y) = 0`, which is excluded. So `μ ∈ K`, and `b = λ_+(y) ≠ 0` by the same argument. In the
palindromic case:
* `λ_-(x) = μλ_-(y)` reads `κτ(μb) = μκτ(b)`;
* hence `τ(μ) = μ`, that is, `μ ∈ K⁺`.

(iii) This is the identity of T-Prop 9.5, re-checked here (`proof-journal.md`).
* Write `x = x_O + x_V` and `y = y_O + y_V` with `O = ker lcm(f,f*)(c)`.
* Choose `p ∈ Q[t]` with `p(ρ) = μ`. Then (i) says `x_O = p(c)y_O` on `ker f(c)` and
  `x_O = p(c⁻¹)y_O` on `ker f*(c)`.
* `c` is an `A`-isometry and `p(c)² − ap(c) + 1 = 0` on `O`. This gives
  `A(x_O,x_O) − aA(x_O,y_O) + A(y_O,y_O) = 0`:
  * in the palindromic case, `p(c)|_O` is `A`-self-adjoint;
  * otherwise `ker f(c)` and `ker f*(c)` are `A`-isotropic and `A`-dual.
* `O ⊥_A V`, because `f*` and `h` are coprime. Subtracting from `A(x,x) − aA(x,y) + A(y,y) = 4 − a²`
  gives `A(x_V,x_V) − aA(x_V,y_V) + A(y_V,y_V) = 4 − a² < 0`.
* So `x_V` and `y_V` are not both zero.

The last sentence of the theorem follows from T-Thm 5.1(e). ∎

*Remarks.*
* The edge cases of the brief are covered: `n` odd with `d = (n+1)/2` reaches the `ι` step, and
  "`1/ρ` not conjugate to `ρ`" is the non-palindromic branch.
* The argument does not use Kummer theory or the subfield structure of `Q(2^{1/(n+1)})`. It thus
  double-checks T-Prop 9.5 by a different route.
* At rational `s` the non-degenerate case does occur (counterexample C, T§9.1).

## 3. Semidefinite vanishing lattices (any rule)

Let `M` be a lattice of rank `k` with the restriction `χ_M` of `χ`, and suppose some basis `z_1,…,z_k`
of `M` has upper unitriangular `χ_M`-Gram matrix `G`. Define `c_M` by the matrix `−G⁻¹Gᵀ` in that basis.
* Under `z ↦ zP` with `P ∈ GL_k(Z)` the matrix becomes `P⁻¹(−G⁻¹Gᵀ)P`. So `c_M` is an intrinsic
  automorphism of `M`: the Coxeter transformation of `(M, χ_M)`.
* `1 − c_M = G⁻¹(G + Gᵀ) = G⁻¹A_M`, so `(1−c_M)M` is a sublattice of rank `rk(A|_M)`.

**Theorem 3.1.** Take an infinite run (any rule, any `s > 0`) with `|Z| ≥ 2`, and let `M` be as in
T-Thm 5.1(c). If `A|_M` is positive semidefinite, then `ψ((1 − c_M)x) = 0` for every `x ∈ M`. So `ψ`
vanishes on the nonzero lattice `(1 − c_M)M`.

*Proof.*
1. *A unitriangular basis.* For `t ≥ T`, list the `Z`-vectors in position order as
   `z_1(t),…,z_k(t)`. Their `χ`-Gram matrix `G(t)` is the restriction of the state's Gram matrix to
   the `Z`-positions, so it is upper unitriangular. Hence `(1 − c_M)x = Σ_j a_j(t) z_j(t)`, with
   `a(t) = G(t)⁻¹b(t)` and `b_i(t) = A(z_i(t), x)`.
2. *Boundedness.* Let `R = rad(A|_M)`. It is saturated, and `A` induces a positive definite form `Ā` on
   the lattice `M/R`.
   * `Ā(z̄_j, z̄_j) = 2`, so each `z̄_j(t)` lies in a finite set.
   * So the entries `G_ij(t) = Ā(z̄_i, z̄_j)` (for `i < j`) and `b_i(t) = Ā(z̄_i, x̄)` take finitely
     many values.
   * Only finitely many unitriangular `G(t)` occur, so `a(t)` is bounded, say by `C(x)`.
3. *Limit.* `ψ(z_j(t))` is the height of a `Z`-particle. Hence
   `|ψ((1−c_M)x)| ≤ C(x) Σ_{i∈Z} h_i(t) → 0`. The left side does not depend on `t`. ∎

**Rank-one case.** If `A|_M = 2ℓ⊗ℓ`, then `ℓ(z_j) = ±1`. Solving `Ga = b` gives
`(1−c_M)x = ±2ℓ(x)·W`, where `W = Σ_j (−1)^j ℓ(z_j) z_j` is the alternating vector of T-Prop 2.3.
So Theorem 3.1 says `ψ(W) = 0`, the condition `K = 0` of T-Prop 2.5. `proof/thmP_check.py` confirms
`(1−c_M)M = 2Z·W` with `W` spanning `ker(c+1)` for `U_m` (D) and for the orchestrator's example (D′).

**Corollary 3.2.** At the algebraic `s`, `(1 − c_M)M ⊂ V` in Theorem 3.1. Hence `rk(A|_M) ≤ dim V`.
In particular:
* if `V = 0`, no vanishing lattice is positive semidefinite;
* if `dim V = 1`, every semidefinite vanishing lattice has `A`-rank one and `W ∈ V`. This is
  mechanism D, and only it.

*Proof.* Every vector of `(1−c_M)M` is rational and `ψ`-null, so it lies in `V` by T-Lemma 2.4(c). ∎

Unlike T-Prop 9.2, Corollary 3.2 needs neither an isolated block nor contiguity nor the first-found
rule.

**Theorem 3.3 (structure at the algebraic `s`).** Let `s² = 2^{1/(n+1)}` and let `ψ` be generic. Every
infinite run, under any rule, satisfies exactly one of:
* (a) `Z = ∅`;
* (b) `|Z| = 2`, the pair is degenerate, `μ ∈ K` (`μ ∈ K⁺` if `f` is palindromic) and `V ≠ 0`;
* (c) `|Z| ≥ 3`, `A|_M` is positive semidefinite, and `0 ≠ (1−c_M)M ⊂ V ∩ M`;
* (d) `|Z| ≥ 3` and `A|_M` is indefinite.

If `V = 0`, only (a) and (d) are possible.

*Proof.*
* `|Z| = 1` is excluded by T-Thm 5.1(d).
* `|Z| = 2`: T-Thm 5.1(e) gives `α ≥ 3`, and Theorem 2.1 applies.
* `|Z| ≥ 3`: `A|_M` is not positive definite, since `M_R` contains an isotropic vector
  (T-Thm 5.1(c)). If it is semidefinite, Theorem 3.1 and Corollary 3.2 apply. ∎

## 4. First-found specifics

**Lemma 4.1 (suffix reduction).** Take an infinite first-found run from any state, with any
functional. Let `a*` be the least `a` such that moves at pairs `(a, ·)` occur infinitely often. Then
there is `T` such that for `t ≥ T`:
* positions `< a*` are constant;
* no pair `(a', b)` with `a' < a*` is admissible;
* the suffix `S(t) = (γ_{a*},…,γ_{n−1})` evolves as an infinite first-found run of the state `S(T)`,
  with `ψ` restricted to its span, and its first position is the smaller index of infinitely many
  moves.

*Proof.*
* A move at `(a,b)` changes only positions in `[a,b]`, since the rows are
  `range(a)+L+[a,b]+R+range(b+1,n)`.
* After the last move with `a < a*`, the prefix is frozen.
* The chosen move is the lexicographically first admissible one, so every pair `(a',·)` with
  `a' < a*` is inadmissible.
* For `a ≥ a*`, wiggle-adjacency, admissibility, the wiggle and the move depend only on positions in
  `[a,b]`. So the global choice is the suffix's first-found choice. ∎

**Theorem 4.2 (rank-one states).** Let `Γ` be a state spanning a lattice `M` with `A|_M` of rank one,
and suppose `ψ(v) ≠ 0` for all `v ∈ M \ {0}`. Then every first-found run from `Γ` is finite. This holds
for any number `k` of vectors and includes the case `Z = ∅`.

*Proof.*

*The line model.* Write `A|_M = 2ℓ⊗ℓ`, so that `ℓ(γ_a) = ±1` and `G_ab = 2ℓ(γ_a)ℓ(γ_b) ≠ 0`.
* Hence `a ≺ b` for all `a < b`, and only consecutive pairs are wiggle-adjacent. No wiggle ever occurs.
* Put `w_a = (−1)^aℓ(γ_a)γ_a`, a basis of `M`, and `y_a = ψ(w_a) ≠ 0`. Then the heights are `|y_a|`.
* `G_{a,a+1} > 0` iff `y_ay_{a+1} < 0`. Call such a pair a *bond*.
* At a bond exactly one move is admissible, since `|y_a| = |y_{a+1}|` would give
  `ψ(w_a + w_{a+1}) = 0`.
  * `σ`, when `|y_a| < |y_{a+1}|`: `(w_a, w_{a+1}) ↦ (2w_a + w_{a+1}, −w_a)`.
  * `σ⁻¹`, when `|y_a| > |y_{a+1}|`: `(w_a, w_{a+1}) ↦ (−w_{a+1}, w_a + 2w_{a+1})`.
  * Both are checked directly from `v = ±(γ_{a+1} − 2γ_a)` and `ℓ(v) = ∓ℓ(γ_a)`.
* These maps are unimodular. So at every time the `w_a` form a basis, and every segment sum
  `Σ_{a∈I} y_a` over an interval `I` is `ψ` of a nonzero lattice vector, hence nonzero. A move at
  `(a,a+1)` preserves `y_a + y_{a+1}`.
* So first-found means: act at the *first bond*.

*Phases.* At the first bond `(a,a+1)`, let `m < m+g` be the two moduli.
* While `m > g`, the move keeps both signs and maps the moduli to `{m−g, m}`. The pair stays a bond,
  positions `< a` are untouched, and so it stays the first bond.
* After `⌊m/g⌋` such steps a final move leaves both positions with the sign of the larger modulus. The
  final moduli are `r` and `g − r`, where `r = m mod g ∈ (0, g)`.
* Call this maximal run of moves a *phase*. It is finite and never interrupted. It lowers the total
  height by `2m`.

*The number of bonds does not increase.* Let the leading block `0..ℓ−1` have sign `ε` and `y_ℓ` sign
`−ε`, and let the phase end with common sign `τ`.
* If `τ = ε`, only position `ℓ` changes sign: bond `(ℓ−1,ℓ)` disappears and `(ℓ,ℓ+1)` toggles.
* If `τ = −ε`, only position `ℓ−1` changes sign: `(ℓ−1,ℓ)` disappears, and `(ℓ−2,ℓ−1)` becomes a bond.
  It was not one before, since this is the first bond.
* So the count is non-increasing. If it is unchanged, the first bond (the *wall*) moves by exactly `±1`.

*The carrier.* After a phase that keeps the count, the new wall contains exactly one of the two
positions just modified. Its value, the *carrier*, has modulus `g − r`. The other modulus `r` is left
behind. If `m < g`, then `r = m` and the carrier is `(m+g) − 2m`. If the carrier is larger than its
next opponent, the wall moves again in the same direction.

*Conclusion.* Suppose the run is infinite.
1. *Confinement.* The bond count stabilizes at some `c ≥ 1`. From then on each phase moves the wall by
   `±1`, and positions that are not wall neighbours never change.
   * Let `J` be the set of wall locations visited infinitely often. It is an interval.
   * Let `W` be the set of their neighbouring positions. After some time `T₁` the wall stays in `J`,
     and `S := Σ_{i∈W} y_i` is constant and nonzero.
2. *Small costs.* The phase costs `m` are summable. Write `R_T` for the total cost after time `T`.
3. *Late phases are small.* Fix `θ > 0` and take `T ≥ T₁` with `R_T < θ/4`. Suppose a later phase has
   larger modulus `≥ θ`.
   * Its smaller modulus is `< θ/4`, so its carrier is `> θ/2`.
   * Every following phase has cost `< θ/4`, so the carrier beats its opponent.
   * The carrier loses at most `2R_T < θ/2` in total, so it stays `> θ/4` and keeps winning.
   * Then the wall moves in one direction forever and leaves the finite `J`. Contradiction.
   * So after `T`, both moduli of every phase are `< θ`, and so are the pieces it produces.
4. *Contradiction.* Every position of `W` is a wall neighbour infinitely often. So eventually
   `|y_i| < θ` for all `i ∈ W`, and `|S| < |W|θ`. Since `θ` is arbitrary, `S = 0`. Contradiction. ∎

`proof/line_model_check.py` tests the phase, bond-count and carrier lemmas on 3000 random
configurations (`k ≤ 7`): all pass. With `S = 0` (`K = 0`, `k = 3`) the run continues until the working
precision is exhausted, as T-Prop 2.5 predicts.

**Corollary 4.3.** In an infinite first-found run with `ψ` injective on `Zⁿ` (at the algebraic `s`:
`V = 0`), the active suffix lattice `M_{a*}` of Lemma 4.1 has rank `≥ 3`. Moreover `A|_{M_{a*}}` is
* not of rank one,
* not positive definite, and
* not semidefinite with a radical of rank one.

*Proof.*
* *Rank one:* Theorem 4.2.
* *Positive definite, or semidefinite with radical `Zδ` (`ψ(δ) ≠ 0`):* the set
  `{v ∈ M : A(v,v) = 2, |ψ(v)| ≤ H}` is finite, so the suffix run stops (as in T-Thm 1).
* *Rank 2:* the form is semidefinite (handled above), or Lorentzian with `α ≥ 3`. In the Lorentzian
  case the window is finite unless `ψ` vanishes on an isotropic line. Then the run is forced and its
  heights tend to 0, so `|Z| = 2`, which Theorem 2.1 excludes. ∎

**Lemma 4.4 (front pair under `Z = ∅`).** In an infinite first-found run with `Z = ∅`, use positions
relative to `a*` (Lemma 4.1). After some time, every move at a pair `(a*, b)` with `L = ∅` has
`α ≥ 3`. This includes every move at `(a*, a*+1)`.

*Proof.* Such a move lands its pair at `(a*, a*+1)`, the first pair the suffix scans. Choose `T` so
that the total decrease after `T` is `< min_i L_i`. Late moves are overshoots (`2h_m − αh_p` small).
* *`α = 1`.* For both `σ` and `σ⁻¹`, the new front pair has an admissible move of decrease about
  `min(h)`, which first-found takes next. That is too large.
* *`α = 2`.* The new front pair `(v, γ)` has `h_v = h_γ − g < h_γ`. First-found then runs the
  translation at the front to its end, uninterrupted, because `(a*,a*+1)` is scanned first and stays
  admissible. Its total decrease is `2h_v ≥ 2 min_i L_i`. That is too large. ∎

So a `Z = ∅` regime must be driven by `α ≥ 3` overshoots at the front, or by moves with `L ≠ ∅`. We
could not exclude either.

## 5. Why unconditional termination fails, and SELECT

**Mechanism D** (T-Thm 9.3, certified by the other agent): a Markov triangle at the front whose
alternating vector `β` lies in `ker B = ker(c+1) ⊂ V`.
* `ψ_s(β) = 0` for **every** `s`, so no choice of `s` repairs it. Neither does any other functional of
  the form `sλ_+ + s⁻¹λ_-`.
* By Corollary 3.2, when `dim V = 1` this is the only semidefinite failure mode.

**SELECT.** In the pipeline the descent runs only at SELECT's order `O⁺`.
* At YES inputs `O⁺` lies in the seed class (paper, Theorem `select`). Then Case A holds and every run
  halts (T-Prop 1.2).
* At NO inputs that pass SELECT (Case B), SELECT's hypotheses are:
  * `Λ(B) ≠ ∅`;
  * no zero entries in the Perron vector;
  * the flip-class condition;
  * the `λ_±` sign tests.

  All of these concern the *initial* frame. They put no restriction on `V`, nor on the form of a
  vanishing lattice. I found no way to use them.
* Reported by others (not verified here):
  * the orchestrator: the kernel-vector family `B_m` of D is rejected or rescued at SELECT's order
    (the triangle is not at the front there);
  * the counterexample agent (termination-journal, latest entries): precision-dependent, apparently
    D-type, first-found runs at SELECT's order for kernel-vector quivers with `n = 6, 7, 8`, generic
    `ψ` and `dim V ∈ {1, 2}`. At the time of writing these are uncertified.
* If they are certified, "halts at SELECT's order" is false when `V ≠ 0`. Corollary 3.2 then predicts
  their form: `A|_M` semidefinite with `(1−c_M)M ⊂ V`. Rule R3 below stops exactly these.
* For `V = 0`, the question at `O⁺` is Question 1 of §7, as at every order.

## 6. Stopping rules that cannot change the answer

The program returns YES only when its run ends **obtuse** (and then certifies). The following
lemma makes rules safe.

**Lemma 6.1.** Suppose a run (any rule, any `s`) reaches an obtuse state `Γ`. Then:
* (a) `ψ(β) ≠ 0` for every real root `β`, and `R_H` is finite;
* (b) in `Γ`-coordinates, every state of the run is a complete exceptional sequence of *modules* over
  `kQ_Γ`, where `Q_Γ` is the acyclic quiver whose Euler matrix is the Gram matrix of `Γ`;
* (c) for every subset `S` of every state of the run, `A|_{span S}` is `Z`-equivalent to the
  symmetrized Euler form of an acyclic quiver `Q_S` with `|S|` vertices. The simples of the wide
  subcategory `C_S ≅ mod kQ_S` generated by `S` have module classes. Hence:
  * (c1) no three vectors of a state span a rank-one form;
  * (c2) no subset `S` has `A|_{span S}` semidefinite with `ψ ≡ 0` on `(1−c_S)span(S)`.

*Proof.*

(a) The Gram matrix of `Γ` is a symmetric generalized Cartan matrix, and the `s_γ` (`γ ∈ Γ`) generate
`W_U` (PROOF.md, invariant 2). So `Δ_U = W_U·Γ ⊂ ±NΓ` [Kac], as in the paper's Lemma `R1`. Since
`ψ > 0` on `Γ`, `ψ(Σ n_γγ) ≥ Σ n_γ·min ψ(Γ)` for `n ≥ 0`. So `R_H` is finite and `ψ` is generic.

(b) The reflections of each state multiply to `c`, which is the Coxeter matrix of `Q_Γ` in these
coordinates. So [IS, Thm 4.1] gives an exceptional sequence in `mod kQ_Γ ∪ mod kQ_Γ[−1]`. By (a) and
positive heights, all classes are positive, so all objects are modules.

(c) Any subsequence of an exceptional sequence is exceptional.
* It generates a wide subcategory `C_S ≅ mod kQ_S`, with `Q_S` acyclic and `|S|` simples, and `S` is a
  complete exceptional sequence in it [CB93], [Ri94]. Hence its classes form a basis of `K_0(C_S)`.
  `C_S` is extension-closed, so its Euler form is the restriction of `χ`.
* (c1) A rank-one form forces all off-diagonal Tits entries to be `−2`. But
  `det[[2,−2,−2],[−2,2,−2],[−2,−2,2]] = −32 ≠ 0`.
* (c2) A semidefinite Tits form means every component of `Q_S` is Dynkin or affine.
  * If all components are Dynkin, `1 − c_S` is invertible over `Q`. Then `ψ ≡ 0` on `span S`,
    contradicting positive heights.
  * Otherwise take the null root `δ` of an affine component. `Im(1−c_S)_Q = G⁻¹Im(A)`, and `δ` lies in
    it iff `χ(r, δ) = 0` for every `r ∈ ker A`. This holds: `ker A` is spanned by the null roots,
    distinct components are `χ`-orthogonal, and `χ(δ,δ) = A(δ,δ)/2 = 0`.
  * So `Nδ ∈ (1−c_S)span(S)` for some `N ≥ 1`. But `δ` is a nonzero module class, so `ψ(δ) > 0` by
    (a). Contradiction. ∎

**Rules.** Each is checked after every step (R3 may be checked every `N` steps). When one fires, the
program returns NO.

* **R1 (pair).** Two vectors `x, y` of the state with `|A(x,y)| ≥ 3` and `ψ(x − μy) = 0`, for a root
  `μ` of `μ² − A(x,y)μ + 1`.
  * *Sound, self-contained.* `(s_xs_y)^k x` are real roots. In the basis of the two isotropic vectors
    `u = x − μy` and `u'`, they are `a_ku + b_ku'` with `ψ = b_kψ(u')` and `|b_k|` geometric. So
    infinitely many real roots have `|ψ| ≤ H`, and `R_H` is infinite. By Lemma 6.1(a) the run never
    ends obtuse, so its answer, if any, is NO.
  * *Complete for `|Z| = 2`* (T-Thm 5.1(e)).
  * At the algebraic `s` with `V = 0` it never fires (Theorem 2.1).
* **R2 (rank-one null set, self-contained).** A set `S` of `k ≥ 3` state vectors such that
  * `A|_{span S}` has rank one,
  * `ψ(W_S) = 0`, and
  * `ψ` is injective on `span S` modulo `ZW_S`.

  *Sound:* the line model on `S` (formal moves, legality ignored) has `Σ y = 0`, so it is never
  all-one-signed and never tied. It therefore produces infinitely many distinct real roots of height
  `≤ H`. Then argue as for R1.
* **R2′ (rank-one triple).** Any three state vectors spanning a rank-one form. *Sound* by Lemma 6.1(c1),
  which uses [IS, CB93, Ri94]. It costs `O(n³)` per step.
* **R3 (semidefinite null subset).** A subset `S` with `A|_{span S}` positive semidefinite and `ψ ≡ 0`
  on `(1−c_S)span(S)`. At the algebraic `s` this means `(1−c_S)span(S) ⊂ V`: rational linear algebra.
  *Sound* by Lemma 6.1(c2). *Complete for semidefinite `Z`-regimes* by Theorem 3.1: once `t ≥ T`,
  `S = Z` triggers it. It costs `2ⁿ` small linear-algebra tests per check.

**Theorem 6.2.** Augment the user's program with R1 and R3, or R1 and R2 for a fully self-contained
version that is complete only for rank-one regimes.
* (a) *Same answers.* If the original program halts, the augmented program returns the same answer. A
  rule never fires on a run that ends obtuse (Lemma 6.1). Every other halting run returns NO.
* (b) *Halting.* If the first-found run is infinite with `|Z| = 2`, or with a semidefinite `Z`-lattice,
  the augmented program halts. So the augmented program halts on every input, except possibly where
  the first-found run is infinite with `Z = ∅`, or with `|Z| ≥ 3` and `A|_M` indefinite.
* (c) At the algebraic `s` with `V = 0`, neither R1 nor R3 ever fires, so the augmented program is the
  original. ∎

So the rules handle every *known* non-terminating mechanism at the algebraic `s` (D, D′, D″, and the
SELECT-order leads if they are of D-type). They add nothing to the `V = 0` question. The paper's
Algorithm SELECT halts by the caps of Lemma `caps` instead. Those caps are valid but astronomically
large.

## 7. What remains

**Question 1′ (refines T-Question 1).** Let `s² = 2^{1/(n+1)}` and `V = 0` (for example `χ_c`
irreducible). Can a first-found run be infinite? By Theorem 3.3 it would need:
* **(a) `Z = ∅`:** all heights converge to positive limits and late moves are overshoots. By
  Lemma 4.4, front moves have `α ≥ 3` or `L ≠ ∅`. By Corollary 4.3, the active suffix has rank `≥ 3`
  with a form that is not of rank one, not definite, and not semidefinite with a radical of rank one.
* **(d) `|Z| ≥ 3` with `A|_M` indefinite.** `ψ` vanishes on an irrational isotropic vector of `M_R`.
  This is an open condition when `rk M ≥ 3`, so no field-degree argument can exclude it.

The same two regimes are what remains at SELECT's order. No argument above uses SELECT.

**Why the methods stop here.**
* The any-step reading does have a robust `Z = ∅` regime (T-Prop 2.3). So a proof must use the
  first-found order, as Theorem 4.2 does.
* Theorem 4.2 rests on two facts: translations at the first bond are never interrupted, and the bond
  count is monotone.
* In a general state, a translation `x ↦ x − jδ` changes `G(γ_r, x − jδ)` linearly in `j`. So earlier
  pairs can become admissible or change their wiggle-adjacency, and both facts fail.
* Theorem 3.1 needs bounded Gram data, which holds exactly in the semidefinite case. For indefinite
  `M` the `Z`-Gram entries can be unbounded.

**Conjecture.** At the algebraic `s` with `V = 0`, every first-found run halts. Evidence:
* T§9.6: no precision-dependent run with `V = 0`;
* §9 of the termination journal: the long `V = 0` runs are finite `α = 2` translations;
* `proof/logs/` (first-found with random functionals that have no rational zero):
  * general states of ranks 3–5 (logs `rk*.log`): 5452 runs, plus 322 in a first test. All stalled or
    ended obtuse, the longest after about 650 steps;
  * rank-one blocks with `k = 3…6` (logs `mk*.log`): 2399 stalls, and one timeout, which
    `proof/mk6_trace.py` shows to be a finite `α = 2` translation;
  * every run gave the same result at 40 and 80 digits.

## 8. Self-critique

* T-Theorem 5.1 (a)–(e) is used as stated. I re-read its proof. Part (e)'s degenerate case is
  completed by Theorem 2.1(ii)–(iii).
* Theorem 2.1 assumes `λ_± ∈ Kⁿ` and `λ_- = κτ(λ_+)` with `κ ∈ K*`. This is true for Sage's echelon
  eigenvectors. A normalization by a scalar outside `K` would break (i).
* Theorem 3.1 is short. Its only inputs are that the `Z`-Gram matrix is unitriangular in position order,
  and the finiteness of norm-2 vectors in a positive definite lattice. It was checked on D and D′
  (`proof/thmP_check.py`).
* Theorem 4.2 was checked lemma by lemma numerically (`proof/line_model_check.py`). The proof uses
  injectivity of `ψ` on `M` for three things: ties, phase finiteness, and nonzero segment sums.
* Lemma 6.1(c) relies on [CB93] and [Ri94] for wide subcategories generated by exceptional sequences.
  These are not formalized here. R1 and R2 avoid them.
* §5's statements about SELECT are reported from other agents, except that I checked D's algebraic data
  (`proof/s1_check.py`).
* Theorem 6.2(b) does **not** claim that the augmented program halts in general.

**References.**
* [Kac] V. Kac, *Infinite root systems, representations of graphs and invariant theory*, 1980.
* [IS] K. Igusa, R. Schiffler, *Exceptional sequences and clusters*, J. Algebra 2010, Thm 4.1
  (formalized: `ST.exists_isExcSeq_of_reflProd`).
* [CB93] W. Crawley-Boevey, *Exceptional sequences of representations of quivers*, 1993.
* [Ri94] C. M. Ringel, *The braid group action on the set of exceptional sequences of a hereditary
  Artin algebra*, 1994.

## 9. Scripts (`docs/adjacent-descent/proof/`)

* `s2_trace.py`, `mk6_trace.py`: trace long first-found runs. Both are `α = 2` translations.
* `rank3_ff.py`, `markovk_ff.py`: first-found with random functionals that have no rational zero.
  Logs are in `logs/`.
* `rank3_identity.py`: the rank-3 identities `χ_c = (x+1)(x²−mx+1)` and `det A = −2(m−2)`.
* `s1_check.py`: algebraic data of `U_m`.
* `thmP_check.py`: Theorem 3.1 on D and D′.
* `line_model_check.py`: the lemmas of Theorem 4.2.

## 10. The patch {rank-one-triple detector, R1}: what is proved

The goal set by the orchestrator was to prove that the user's program at the algebraic `s` halts on
every input, at SELECT's order or at any order, when it is patched with two tests:
* **(Tri)** return False as soon as three current vectors have pairwise Gram entries `±2` with product
  `+8`;
* **(R1)** the pair test of §6, if needed.

Result: soundness is proved without any literature, and halting is proved in every regime except two.
For those two the question stays open, so **no detector patch is proved to halt on every input.**

### 10.1 Soundness of (Tri), self-contained

Pairwise entries `±2` with product `+8` means exactly that `A` has rank one on the span of the three
vectors. The proof: put `ℓ_1 = 1` and `ℓ_j = A_{1j}/2`. Then the product condition gives
`A_{23} = A_{12}A_{13}/2 = 2ℓ_2ℓ_3`.

**Lemma 10.1.** Let `z_1, z_2, z_3` be vectors of a state that span a rank-one form. Then `R_H` is
infinite, for every functional `ψ`.

*Proof.*
* Put `w_i = ℓ_iz_i`, so that `A(w_i,w_j) = 2`. On `span(w_1,w_2,w_3)` we have `A = 2ℓ⊗ℓ`, with
  `ℓ(w_i) = 1`.
* For `v` in this span, `s_{w_p}s_{w_q}(v) = v + 2ℓ(v)(w_p − w_q)`.
* Hence the group generated by these reflections contains the maps `v ↦ v + 2r` on `{ℓ = 1}`, for every
  `r` in `L = {Σn_iw_i : Σn_i = 0} ≅ Z²`. (The three vectors are independent, since they belong to a
  basis.)
* So `w_1 + 2r ∈ Δ_U` for all `r ∈ L`, with height `ψ(w_1) + 2ψ(r)`.
* If `ψ|_L` is injective, `ψ(L)` is a subgroup of `R` of rank 2, hence dense. Then infinitely many of
  these roots have `|ψ| ≤ H`.
* Otherwise some `r_0 ≠ 0` has `ψ(r_0) = 0`, and the roots `w_1 + 2nr_0` all have height `ψ(w_1) ≤ H`. ∎

**Corollary 10.2.** (Tri) never fires on a run that ends obtuse, because such a run has finite `R_H`
(Lemma 6.1(a)). So (Tri) never changes the answer of a run that halts. This replaces Lemma 6.1(c1)
and needs neither [CB93] nor [Ri94]. R1 is self-contained in the same way (§6).

### 10.2 What (Tri) and R1 catch

**Lemma 10.3 (semidefinite regimes).** Take an infinite run (any rule) whose vanishing lattice `M` is
`A`-semidefinite, with radical `R = rad(A|_M)`. Then:
* (a) `ψ|_R ≠ 0`;
* (b) the skew form `χ|_R` is nonzero, so `rk R ≥ 2`;
* (c) if `rk(A|_M) = 1`, then (Tri) fires at every time after `T`;
* (d) if `rk(A|_M) ≥ 2`, then `|Z| ≥ 4`, and at the algebraic `s`, `dim V ≥ rk(A|_M) ≥ 2`.

*Proof.*

(a) Suppose `ψ|_R = 0`. Then a `Z`-vector `z` has `ψ(z)`, which depends only on its class in `M/R`.
That class has norm 2 in a positive definite lattice, so it lies in a finite set. Hence `Z`-heights take
only finitely many values. But each `Z`-particle moves infinitely often (T-Thm 5.1(a)), and each move
strictly lowers its height. Contradiction.

(b) Write `I = (1 − c_M)M` and recall `1 − c_M = G⁻¹A`.
* `v ∈ I_Q` iff `Gv ⊥ ker A`, that is, iff `χ(r, v) = 0` for all `r ∈ R`.
* So `R_0 := {r ∈ R : χ(R, r) = 0}` lies in `I_Q`, and `ψ|_{R_0} = 0` by Theorem 3.1.
* If `χ|_R` were zero, then `R_0 = R`, contradicting (a).
* `χ|_R` is skew, because `A|_R = 0`. A nonzero skew form needs rank `≥ 2`.

(c) If `A|_M = 2ℓ⊗ℓ`, any three `Z`-vectors form a rank-one triple. `|Z| ≥ 3`, because a rank-one
pair has `α = 2`, which T-Thm 5.1(e) excludes.

(d) `|Z| = rk(A|_M) + rk R ≥ 2 + 2`. The bound on `V` is Corollary 3.2. ∎

**Theorem 10.4 (the patched program).** Work at the algebraic `s`, at any order (in particular at
SELECT's), with the first-found rule plus (Tri) and R1 checked after every step.
* (a) *Same answers.* Whenever the unpatched program halts, the patched one returns the same answer
  (Cor. 10.2 and §6).
* (b) *Halting.* The patched program halts unless the unpatched first-found run is infinite, never
  contains a rank-one triple, and is of one of these types:
  * (i) `Z = ∅`;
  * (ii) `|Z| ≥ 3` with `A|_M` indefinite;
  * (iii) `A|_M` semidefinite of rank `≥ 2` with radical of rank `≥ 2`. This forces `|Z| ≥ 4` and
    `dim V ≥ 2`.
* (c) R1 is needed only when `V ≠ 0` (Theorem 2.1). (Tri) can fire even when `V = 0`, for example on
  Markov blocks like T-Prop 2.3, and it is harmless there.

*Proof.* (a): see above. (b): Theorem 3.3 sorts infinite runs into types (a)–(d).
* `|Z| = 2` (type (b)) triggers R1 at all late times (§6).
* Type (c), semidefinite, with `A`-rank 1, triggers (Tri) (Lemma 10.3(c)). With `A`-rank `≥ 2` it is
  (iii).
* What is left is (i) or (ii), unless one of these runs happens to contain a rank-one triple. ∎

**Corollary 10.5.** If `dim V ≤ 1`, case (iii) is impossible. This covers `χ_c ∈ {f, f·f*}`, and odd
`n` with `χ_c = (x+1)·f` or `(x+1)·f·f*`. Then {Tri, R1} reduces non-halting exactly to (i) and (ii).
Mechanism D and its variants D′, D″ have `dim V = 1` and rank-one vanishing lattices, so they are
caught: by Lemma 10.3(c), (Tri) fires at the first step after `T`. For D itself it fires at step 0.

### 10.3 The smallest proved patch

| patch | answers unchanged | halting proved for | still open |
|---|---|---|---|
| none | — | `n ≤ 3`; Lorentzian signature (T-Prop 1.1, a checkable criterion); YES inputs at best-class orders (Case A) | everything else; D shows real failures |
| {Tri, R1} | yes, self-contained | every run except (i), (ii), (iii) of Thm 10.4; (iii) is impossible if `dim V ≤ 1` | (i) `Z = ∅` and (ii) indefinite `|Z| ≥ 3`, never containing a rank-one triple; (iii) when `dim V ≥ 2` |
| {Tri, R1, R3} | yes ([IS, CB93, Ri94] for R3) | every run except (i), (ii) | (i), (ii) |
| step cap (CAP agent) | if the cap is valid at best-class orders | all inputs | — |

So the minimal patch with **proved** content is:
* **{Tri, R1}** when `dim V ≤ 1`;
* **{Tri, R1, R3}** in general. R3 is checked only for subsets of at least four vectors whose `A`-form
  is semidefinite of rank `≥ 2`, which is cheap for small `n`.

Neither is proved to halt on every input. Unconditional halting with a detector-type patch is
equivalent to a negative answer to the following question.

**Question 1″.** At `s² = 2^{1/(n+1)}`, can a first-found run be infinite with `Z = ∅`, or with
`|Z| ≥ 3` and `A|_M` indefinite, without ever containing a rank-one triple? (When `V = 0` this is
Question 1′, minus the runs that (Tri) catches.)

What is known about (i) and (ii):
* (i): Lemma 4.4, Corollary 4.3, and the line-model Theorem 4.2. A first-found `Z = ∅` regime cannot
  live on a rank-one block.
* (ii): `ψ` vanishes on an irrational isotropic vector of `M_R`. That is an open condition, so no
  field-degree argument applies.
* Bounded-Gram subsequences are the one place where (ii) has algebraic content. If the `Z`-Gram matrix
  repeats, the transition `g` is an isometry of `(M, χ_M)`, and `ψ|_M` must lie in the contracting
  eigenspace of `g`. I could not turn this into a contradiction. The field of `g` is not controlled by
  `K = Q(ρ)`, so the degree argument of Theorem 2.1 does not extend.
