# Prover prompt: a worst-case step bound for adjacent descent with structural stopping rules

You are asked to prove an explicit **worst-case bound on the number of iterations** of a short
deterministic algorithm. The algorithm decides mutation-acyclicity of quivers. It is now known to halt on
every input. An explicit bound is also known (§4b), but it is of tower type: it comes from making the
qualitative halting proof effective step by step, and it is far larger even than the YES-only count of §5.
We want a much better bound.

This prompt is self-contained.
* **[proved]** means we have a proof, which you should check rather than trust.
* **[data]** means numerical evidence.

**The task.** Find an explicit function `T(n, M)`, where `M = max |U_ij|`, and prove that on **every**
input `U` of size `n` with `max |U_ij| ≤ M` the program of §1–§2 halts within `T(n, M)` iterations.
* "Every input" means YES inputs and NO inputs, every `n`, and every `U` on which the beacon of §1 is
  defined (`ρ` simple, real and strictly dominant, positive start heights). Other inputs stop at an
  assertion before the loop. In the nontrivial case `ρ > 1`. Both kinds of run need a bound:
  * a YES run ends when no admissible move is left (§1);
  * a NO run ends when a stopping rule fires (§2) or no admissible move is left.
* Bound the program **as given**. Do not add a step counter, an entry cap, or any other size threshold.
  For NO runs we want to know how fast the structural rules fire, and a threshold would hide exactly that.
* You may add a new **structural** stopping rule if your proof needs one, i.e. a test on the shape of the
  current state, like the rules of §2. It must cost polynomial time per step, and you must prove it sound
  by the principle of §3. **A rule counts as structural only if its definition uses nothing but the current
  state (and the run so far), `U` and `ψ`.** No constant derived from a size estimate may enter it: no entry
  cap, no Liouville or norm bound, and in particular no integer or rational covector obtained by rounding
  `ψ` at a precision chosen from such a bound. §4c explains why: such rules are the entry cap in disguise.
* **Target.** `T` must be explicit. Polynomial in `log M` is impossible: §5 has a family of YES inputs
  that needs about `M/2` steps. So the natural goal is a pseudo-polynomial bound such as
  `T(n, M) = f(n)·M^{g(n)}`, with `f` and `g` explicit. Smaller `g` is better.
* **The bar to beat.** For the program of §2 the only explicit bound is the tower-type bound of §4b. A new
  answer must beat it in growth class. §4b ends with the three places where it blows up; removing them is
  the way forward. A bound of `(nM)^{O(n⁸)}` for all runs is already known **if** the entry cap is kept as a
  stopping rule, or if a size-calibrated orientation rule is added (§4c). Those bounds say nothing about how
  fast the structural rules work, so they do not answer the question.
* If you cannot finish, report precisely how far your argument gets and exactly which step blocks it.

---

## 1. The algorithm

### Data

* The input is an integer **upper unitriangular** `n × n` matrix `U`, obtained from the quiver; think of
  it as an Euler form.
* `χ(x,y) = xᵀUy` and `A = U + Uᵀ`. So `A` is symmetric with diagonal 2, and `χ(x,x) = A(x,x)/2`.
* `c = −U⁻¹Uᵀ` is the Coxeter transformation. It equals `s_{e₁} ⋯ s_{eₙ}`, where
  `s_v(x) = x − A(x,v)v`, and it preserves `A`. Its characteristic polynomial `χ_c(t) = det(tU + Uᵀ)`
  is reciprocal.

### The beacon

* `ρ` is the eigenvalue of `c` of largest modulus. It is assumed simple, real and strictly dominant;
  the program asserts this.
* `λ₊` and `λ₋` are left eigenvectors (covectors) for `ρ` and `ρ⁻¹`. Each is normalized so that its
  first nonzero entry is 1, so the entries lie in `K = Q(ρ)`.
* The relative sign follows the **sign rule** `χ(x,x) > 0` for `x = U^{−T}(λ₊ + λ₋)ᵀ`.
* The beacon is `ψ = sλ₊ + λ₋/s` with **`s² = 2^{1/(n+1)}`**, which has degree `n + 1` over `Q`.
* The **height** of an integer vector `z` is `ψ(z)`.

### States, moves and the first-found rule

* A **state** is an ordered basis `(γ₁, …, γₙ)` of `Zⁿ` whose χ-Gram matrix `G_ab = χ(γ_a, γ_b)` is
  **upper unitriangular**. Every state vector is then a real root, `A(γ,γ) = 2`.
* The start is `γ_i = ±e_i`, with signs chosen so that all heights are positive. Heights stay positive.
* **Precedence:** `≺` is the transitive closure of the relation "`a < b` and `G_ab ≠ 0`". A pair
  `a < b` is wiggle-adjacent if there is no `r` with `a ≺ r ≺ b`.
* **Moves** at a wiggle-adjacent pair with `α := G_ab > 0`. Put `L = {r ∈ (a,b) : r ≺ b}` and let `R` be
  the rest of `(a,b)`. Reorder as `[0..a) + L + [a, b] + R + (b..n)`, and put the moved pair at positions
  `p = a + |L|` and `p + 1`. The two moves are:
  * `σ`: `γ_b ← ±(γ_b − αγ_a)`, placed before `γ_a`;
  * `σ⁻¹`: `γ_a ← ±(γ_a − αγ_b)`, placed after `γ_b`.
* A move is **admissible** iff `|ψ(γ_moved − αγ_pivot)| < ψ(γ_moved)`, i.e. the replaced height strictly
  decreases. The sign `±` makes the new height positive.
* **First-found:** scan pairs `(a,b)` in lexicographic order, try `σ` before `σ⁻¹`, and take the first
  admissible move.
* **Halting without a rule:** the run halts when no admissible move exists. The output is YES iff the
  final χ-Gram has all off-diagonal entries `≤ 0` ("obtuse") and a final certificate check passes.

Reference implementation of one move (Sage):

```python
def descend_adjacent(C, beacon, U):
    n = C.nrows(); G = C * U * C.T
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a,b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a,b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = C[moved] - al*C[pivot]
            if abs(r*beacon) < C[moved]*beacon:
                v = r if r*beacon > 0 else -r
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return (a, b), matrix(rows)
    return False      # halt
```

An **iteration** is one evaluation of the rules of §2 followed by one move. `T(n, M)` counts iterations.

---

## 2. The stopping rules

Before the loop: if `ρ < 0`, answer NO. At every state, with `h_i = ψ(γ_i)`, `G = (A(γ_i, γ_j))` and
`E = (χ(γ_i, γ_j))` (upper unitriangular), answer NO if any of these fires:

* **Pair.** `h_i² + h_j² − G_ij h_i h_j ≤ 0` for some `i < j`.
* **TS (triple signature).** Some principal `3 × 3` submatrix of `G` has at most one positive eigenvalue.
* **ICC (imaginary-cone consistency).** Collect `γ_i + γ_j` for pairs with `G_ij ≤ −2`, and `±(γ_i − γ_j)`,
  oriented to positive height, for pairs with `G_ij = 2`. Fire if two collected vectors `z, z'` have
  `A(z, z') > 0`.
* **J (Euler inverse).** For a subset `S`, taken in state order, let `E_S` be its χ-Gram (upper
  unitriangular) and `h_S` its height row. Fire if `J(S) = h_S E_S⁻¹ h_Sᵀ ≤ 0`. Tested on height-sorted
  prefixes of every size and on all triples.
* **Path shadow.** For each height-sorted prefix `S` of size `k ≥ 2`, taken in state order, put
  `P = E_S⁻¹` and `b = k − tr(P E_Sᵀ)`, which is an integer. Fire if `b < 0`. Otherwise put
  `m = ⌊√b⌋` and `w = m(1 + m)^{k−2}`, and fire if
  `Σ_{i<j} (w − P_ij) h_i h_j < 0`. Tested on height-sorted prefixes and on all triples.
* **Quotient.** For the same subsets, with `H = Σ_{i∈S} h_i²`, fire if
  `(k − 1)^{k−1} J(S)² > (k + b)^{k−1} H²`.
* **Flip.** At the selected move, before it is applied: if it is a flip `m' = αp − m` (`m` the moved
  vector, `p` the pivot) with `α ≥ 2`, put `u = 2m − αp`, and fire if some other state vector `k` has
  `A(p,k) ≤ −2` and `A(u, p + k) > 0`.

The Euler-inverse part of the program (in `shadow_fires`, after Pair, TS and ICC), and the flip rule:

```python
    E = C*U*C.T
    order = sorted(range(n), key=lambda i: (h[i], i))
    for S in [sorted(order[:k]) for k in range(2, n+1)] + [list(T) for T in Combinations(range(n), 3)]:
        k = len(S); hS = vector([h[i] for i in S])
        ES = E.matrix_from_rows_and_columns(S, S); P = ES.inverse()
        J = hS * P * hS
        if J <= 0: return True                                       # J
        b = ZZ(k - (P * ES.T).trace())
        if b < 0: return True
        m = isqrt(b); w = m*(1+m)^(k-2); H = hS * hS
        if sum((w - P[i,j])*hS[i]*hS[j] for i in range(k) for j in range(i+1, k)) < 0:
            return True                                              # path shadow
        if (k-1)^(k-1) * J^2 > (k+b)^(k-1) * H^2:
            return True                                              # quotient
    return False

def flip_fires(C, m, p, al, v, A):       # called with the selected move m -> v, pivot p, alpha = al
    if al < 2 or v != al*p - m: return False
    u = 2*m - al*p
    return any(p*A*k <= -2 and u*A*(p + k) > 0 for k in C.rows() if k != m and k != p)
```

Cost per iteration: polynomial (about `O(n⁵)` arithmetic operations, dominated by ICC), in exact
arithmetic over `Q(ρ, s)`. TS, ICC and `ρ < 0` are not needed for halting (§4) but are part of the
program, so they can only make runs shorter. Note `b = k + tr(c_S)` with `c_S = −E_S⁻¹E_Sᵀ`, the Coxeter transformation of
the subsystem, and `J(S)` is the χ-dual norm of `ψ` restricted to `span S`. Both depend only on the
lattice `span_Z S`, not on the basis [proved: congruence invariance].

---

## 3. Correctness [proved]

* Gram matrices stay upper unitriangular. Each particle's height is non-increasing, and the **total
  height strictly decreases**.
* `s_{γ₁} ⋯ s_{γₙ} = c` at every state.
* On mutation-acyclic inputs (in the relevant setting) the run ends obtuse; a run on a non-acyclic input
  never ends obtuse. So answers given on halting are correct.

**Obtuse shadow (soundness principle).** If a run ends obtuse, its final basis is the simples of
`mod kQ` for an acyclic quiver `Q`, and `ψ > 0` on all positive roots. For any earlier state and any
subset `S` of it, `S` is a complete exceptional sequence in a wide subcategory `≅ mod kQ_S` (Igusa–
Schiffler, Crawley-Boevey–Ringel), whose simples are positive roots with `ψ > 0`. So, for some
**nonnegative integral invertible** `C` and nonnegative integral strictly upper `N`:
`E_S = C(I − N)Cᵀ` and `h_S = C d`, where `d > 0` is the column of simple heights.

Every rule of §2 contradicts this, so none fires in a run that ends obtuse. The proof for the path
shadow, the newest rule, is short:
* `E_S⁻¹E_Sᵀ` is similar to `P₀(I − N)ᵀ`, where `P₀ = (I − N)⁻¹ = I + N + ⋯ + N^{k−1}`. So
  `b = tr(P₀Nᵀ) = Σ_{i<j}(P₀)_ij N_ij ≥ Σ N_ij²`, and every `N_ij ≤ m`.
* Every off-diagonal entry of `P₀` is a sum over increasing paths. A path of length `ℓ` has weight at
  most `m^ℓ`, and there are at most `C(k−2, ℓ−1)` of them, so `(P₀)_ij ≤ m(1 + m)^{k−2} = w`.
* `det C ≠ 0` gives a permutation `π` with `C_{i,π(i)} ≥ 1`, so `d_{π(i)} ≤ h_i`.
* Hence `J(S) = dᵀP₀d ≤ Σd_i² + wΣ_{i<j} d_i d_j ≤ Σh_i² + wΣ_{i<j} h_i h_j`. Since
  `J(S) = Σh_i² + Σ_{i<j} P_ij h_i h_j` in state order, the path-shadow sum is `≥ 0`.

In words: in a YES world the heights of any subsystem are bounded below in terms of its two invariants
`J(S)` and `b(S)`.

The quotient rule has the same skeleton with a spectral bound: `‖I − N‖_F² = k + Σ N_ij² ≤ k + b`; since
`det(I − N) = 1`, AM–GM on the `k − 1` largest singular values gives `‖P₀‖₂² ≤ ((k + b)/(k − 1))^{k−1}`;
and `J = dᵀP₀d ≤ ‖P₀‖₂ Σd_i² ≤ ‖P₀‖₂ H`.

The flip rule: `u` and `p + k` have nonpositive square and positive height, and each lies in the span of
a state pair whose shadow simple Gram is `[[2, −b'], [−b', 2]]` with `b' ≥ 2`, inside the positive cone
between the two null rays. The null rays are limits of positive real roots, and a Weyl word negates only
finitely many positive roots, so every Weyl translate of `u` and of `p + k` has nonnegative simple
coordinates. Reflecting one of them at simples with positive pairing lowers its coordinate sum until all
its simple pairings are `≤ 0`, which gives `A(u, p + k) ≤ 0`.

---

## 4. Why every run halts [proved], and where a rate is missing

The proof is qualitative. Each place where a quantitative version is missing is marked **(rate?)**.

**Limits.** Heights are non-increasing and positive, so each particle (a vector followed through the
moves) has a limit height `L_i ≥ 0`. Let `Z = {i : L_i = 0}`. Suppose the run is infinite.

**Case `Z ≠ ∅`.**
* An admissible move has `α h_pivot < 2h_moved` with `α ≥ 1`. So eventually a `Z`-particle is moved only
  with a `Z`-pivot, and the lattice `M = span_Z{γ_i : i ∈ Z}` is constant from some step on.
  **(rate?)** When does `M` stabilize?
* Eventually `Z` is the height-sorted prefix of size `|Z|`, since its heights tend to 0 and the others
  stay above `min_{i∉Z} L_i > 0`. **(rate?)**
* From then on `J(Z)` and `b(Z)` are constant. If `J(Z) ≤ 0`, rule J fires; if `b(Z) < 0`, the path
  shadow fires. Otherwise `J(Z) > 0`, and the path shadow fires as soon as
  `Σ_{i∈Z} h_i² + w Σ h_i h_j < J(Z)`, and the quotient rule as soon as
  `Σ_{i∈Z} h_i² < ((k−1)/(k+b))^{(k−1)/2} J(Z)`. Both happen because the `Z`-heights tend to 0.
  **(rate?)** How fast do the `Z`-heights decay? Nothing bounds this today.

**Case `Z = ∅`.** All heights stay in a compact interval of positive reals.
* Pair silence gives `A(i,j) < h_i/h_j + h_j/h_i` for positive pairings, so every positive pairing is at
  most some `K`.
* Eventually every move is an exact flip `γ'_i = αγ_p − γ_i` with `αL_p = 2L_i`. A subtraction without a
  sign flip would lose at least the minimum pivot height, and only finitely many (mover, pivot, `α`)
  triples occur. Pair silence in the limit leaves only `α = 1` with `L_p = 2L_i` and `α = 2` with
  `L_p = L_i`. **(rate?)**
* ICC silence then bounds the negative pairings from below, by a descending induction over the levels of
  the limit heights. So the full Gram is bounded. The flip rule does the same job: at a flip with
  `α ≥ 2`, either `A(p,k) ≥ −1` and `A(m',k) ≥ −2C`, or flip silence gives `A(u,k) ≤ 0` (as
  `A(u,p) = 0`), so `A(m',k) ≥ A(m,k)`; for `α = 1`, `A(m',k) ≥ A(p,k) − C` with `L_p = 2L_m`, a strictly
  higher level.
* **A bounded full Gram is impossible.** States with equal labelled Gram matrix differ by a map that
  preserves `χ`, hence commutes with `c`, hence scales the eigencovectors as `λ₊ ↦ aλ₊`, `λ₋ ↦ a⁻¹λ₋`
  (reciprocal, because `λ₊` and `λ₋` pair nondegenerately under `U⁻¹`). So at a fixed Gram the height row
  is `a v + a⁻¹ u` for fixed rows `u, v`. Since the total height `βa + δ/a` converges, `a` has only
  finitely many possible limits at each Gram. Each step multiplies `a` by one of finitely many fixed
  factors (one per source Gram and signed move). So `log|a|` approaches a finite set with increments in a
  finite set, hence is eventually finite-valued: only finitely many height rows occur, contradicting
  strict descent. **(rate?)** This is a proof by contradiction with no count.

---

## 4b. A known explicit bound, of tower type [read; from a previous prover round]

This bound makes every **(rate?)** of §4 effective. It covers YES and NO runs of the program as given and
uses only Pair, J, `b < 0`, Quotient and Flip, as inequalities at moving states. Write `H` for the largest
start height, and `F(X) = X(1 + 2n²MX²)`: if the basis entries are at most `X`, after one move they are at
most `F(X)` (the move coefficient is a Gram entry, at most `2n²MX²`).

**Step 1: all heights at least `l` (compact case), bound `B(X, l)`.**
* Pair silence bounds every positive pairing, hence every move coefficient, by `K = ⌈2H/l⌉`.
* **Bins.** Give each particle the bin `⌊h/(l/4)⌋`. Bins only go down, so there are at most
  `1 + n⌊4H/l⌋` stretches with constant bins. Inside a stretch a move loses less than `l/4`, so it is a
  flip `m' = αp − m` (a subtraction without a sign flip loses `αh_p ≥ l`).
* **Gram bound.** At a flip with `α ≥ 2`, either `A(p,k) ≥ −1` and `A(m',k) ≥ −2K`, or Flip silence
  gives `A(m',k) ≥ A(m,k)`. For `α = 1`, `h_p − h_m > 3l/4`, so the pivot is in a strictly higher bin and
  `A(m',k) ≥ A(p,k) − K`. Induction on the bin sum of a pair bounds every Gram entry inside a stretch; a
  stretch boundary multiplies the bound by at most `1 + K`. So all Gram entries are at most an explicit
  `D` (iterated over the stretches).
* **Block estimate.** Among `q + 1` consecutive states, `q = n!(2D + 1)^{n(n−1)/2}`, two have the same
  ordered Euler Gram and particle order. The integral change of basis `P` has `PEPᵀ = E` and entries at
  most `(1 + K)^q`. It commutes with `c_E`, so it acts on the two beacon lines by reciprocal scalars `a`,
  `a⁻¹`, and the height column `h` lies in that plane. `a = 1` would repeat the heights, so `P − I` is
  injective there. Hence `‖h − Ph‖ ≥ η‖h‖ ≥ ηl`, where `η > 0` is the least singular value of `P − I` on
  the plane, minimized over the finitely many admissible `(E, P)`. An integer version: remove the factors
  `X − 1` from the characteristic polynomial of `P` to get `q̃`; then `q̃(P)h = 0`, `|q̃(1)| ≥ 1`, and
  `‖h‖ ≤ ‖r(P)‖·‖(P − I)h‖` with `r = (q̃ − q̃(1))/(X − 1)`. Since the particle orders agree, `h − Ph ≥ 0`
  coordinatewise, so **every block of `q + 1` states loses at least `ηl` of total height**. So
  `B(X, l) = (q + 1)(1 + ⌊nH/(ηl)⌋)`.

**Step 2: recursion on order statistics, bound `R_j(X, l)`.** Sort heights decreasingly,
`h_[1] ≥ ⋯ ≥ h_[n]`; each order statistic is non-increasing. `R_j(X, l)` bounds a segment with
`h_[j] ≥ l` that starts with entries at most `X`; `R_n = B`.
* Split at the first state with `h_[j+1] < l/3`. The first part has at most `a = R_{j+1}(X, l/3)` moves;
  the second part starts with entries at most `Y = F^a(X)`.
* In the second part the `k = n − j` particles below `l/3` are fixed and form a height-sorted prefix, and
  all others are at least `l`. A small particle cannot use a large pivot (`αh_p < 2h_m`), so **the small
  lattice is constant**, and `J`, `b` of the small set keep their entry values.
* **Height floor.** Quotient silence gives `k·max_small h² ≥ J((k − 1)/(k + b))^{(k−1)/2}`. Enumerating
  every possible entry basis with entries in `[−Y, Y]` gives an explicit floor `t_k(Y) > 0` for the
  largest small height. So `h_[j+1] ≥ min(l, t_k(Y))` throughout the second part, and
  `R_j(X, l) = a + R_{j+1}(Y, min(l, t_k(Y)))`.
* The full set gives `h_[1] ≥ t_n(1)` from the start, so `T_U = R_1(1, t_n(1))`, and `T(n, M)` is the
  maximum over the finitely many inputs in the box.

**Why it is so large.** Three blow-ups compound through the recursion:
1. **Coordinate propagation.** `F` is cubic, so `F^a(X)` is doubly exponential in `a`, and `a` is itself a
   previous bound.
2. **Pigeonhole over Gram matrices.** A block has `q = n!(2D + 1)^{n(n−1)/2}` states, the return map has
   entries up to `(1 + K)^q`, and `η` is a minimum over all such maps.
3. **Floors from box enumeration.** `t_k(Y)` is a minimum of `J` over all bases with entries up to `Y`,
   which in general is as small as a Liouville bound in `Y`.

A better bound has to avoid at least one of these structurally: for example a per-move or per-few-moves
height loss instead of a pigeonhole return, a lower bound on `J(S)` that does not depend on coordinate
size, or a Gram bound without additive bins.

---

## 4c. Size-calibrated rules reproduce the entry cap [read; from a previous prover round]

A previous round added one rule and proved `T(n, M) = (nM)^{O(n⁸)}` for all runs. The argument is correct,
and it contains two tools worth knowing, but the rule is excluded by the definition of "structural" in the task statement.

* **Integer potential.** Let `r` be an integer covector. At a move `m → v` with pivot `p`, `r(m) − r(v)` is
  an integer. If a rule forces `r > 0` on every particle and on `m − v` at every executed move, then
  `I = Σ_i r(γ_i)` is a positive integer that drops by at least 1 per move, so there are at most
  `Σ_i |r(e_i)|` moves. (Equivalently, `r(m)² − r(m − αp)² = α·r(p)·r(2m − αp)` for any covector.)
* **Calibration.** Take `r = round(Qθ)`, where `θ` is `ψ` rescaled to algebraic-integer entries in
  `Q(ρ, s²)` (degree `D ≤ n(n+1)`, conjugates at most `W`). Soundness needs `r` to have the sign of `ψ` on
  every wall normal met in a YES run. With the YES entry bound `E` of §5 and the norm (Liouville) bound
  `|θ(z)| ≥ (nEW)^{1−D}`, the precision `Q ≈ E·(nEW)^D` suffices. Then `T ≈ n·Q·W = (nM)^{O(n⁸)}`.
* **Why it is excluded.** The rule fires on a NO run only once `ψ` can no longer be told apart from its
  rounding, i.e. once heights are tiny compared with vector size at the Liouville scale: the regime where
  the entry cap fires. Its bound is the same class as the capped program's `(2E + 1)^{n²}` (states never
  repeat). It measures the YES-side margin, not the structural rules.
* **A lemma from the same round** (independent calibration of `E`): in the terminal simple basis of a YES
  run the simple heights are `d_j = t₁v_{1j} + t₂v_{2j}`, where `v₁, v₂` are eigenrows of the terminal
  Coxeter matrix with algebraic-integer entries of bounded conjugates. If two "small" simples had
  independent columns `(v_{1j}, v_{2j})`, every height would be small, contradicting the floor
  `max_j d_j ≥ 1/L` from `J` of the full set. So the small simple heights form a **single group with ratios
  at least `W^{−n}`**, and a floor for that group follows from `J` of its span. This gives a YES entry bound
  with exponents polynomial in `n` by a route independent of §5 (with a worse exponent).

---

## 5. What is known quantitatively

* **Lower bound (YES runs) [data, and proved in our writeup].**
  `U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]]`, for even `k`, is mutation-acyclic and needs `k/2 + 1`
  steps under first-found, greedy and the shortest possible move sequence alike. So `T(3, M) ≥ M/2`
  roughly, and no bound polynomial in `log M` exists.
* **YES runs in practice [data].** 200 random mutation-acyclic inputs (ranks 3–5, 1–8 random mutations):
  at most 12 steps, median 2. 117 inputs with 10–25 mutations and entries up to `4·10¹²`: at most 20
  steps, median 6. Step counts track the mutation distance more than the size of the entries.
* **NO runs in practice [data].** Six certified infinite runs at the actual beacon (ranks 5–10) are all
  stopped within 13 steps, and 129 stored loop suspects within 25. Rule by rule, on three of them: the flip
  rule fires at steps 4, 6 and 8 (ranks 5, 6, 8); on the rank-8 loop J fires at step 10 and the path shadow
  alone at step 61. In all known loops the heights of the vanishing particles decay geometrically.
* **The YES-only count (cap type).** Every vector of a YES run has entries at most
  `E = (n(1 + M))^{⌈n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4⌉}`. This comes from a Liouville lower bound on `|ψ(β)|`
  for integer `β`. Since total height strictly decreases, no state repeats, so a YES run takes at most
  `(2E + 1)^{n²}` steps. This says nothing about NO runs of the program as given, and it is absurdly
  large. With the cap kept as a stopping rule the same count bounds all runs; for the program of §2
  without it, the only explicit bound is the tower-type bound of §4b, which is far larger still.
* **Liouville.** For an integer vector `β` with `ψ(β) ≠ 0`, `|ψ(β)| ≥ c(n, M)·‖β‖^{−(D−1)}`, where `D` is
  the degree of `Q(ρ, s)` over `Q`. This is explicit but weak.

---

## 6. Pitfalls and dead ends

* **The total height alone gives nothing.** A sign-flip move `γ' = αγ_p − γ_m` lowers the total height by
  `2h_m − αh_p`, which can be arbitrarily small. There is no minimum decrease per step.
* **Counting states with bounded entries** only reproduces the cap-type bound of §5.
* **Making the qualitative proof of §4 effective step by step** gives the tower-type bound of §4b. Its three
  blow-ups (coordinate propagation through `F`, pigeonhole over Gram matrices, floors from box
  enumeration) are listed there. Refining constants inside the same scheme will not reach
  `f(n)·M^{g(n)}`; at least one of the three needs a different argument.
* **The Schmidt subspace theorem is ineffective.** It gives no explicit constants, so it cannot give an
  explicit `T`. Some of our earlier, now-superseded impossibility proofs used it. Baker–Wüstholz is
  effective, if a lower bound for linear forms in logarithms helps.
* **Potentials of the form `log ψ + c·(hyperbolic distance)`** force `ψ ≲ ‖z‖^{−c}` along a run with
  `c < 1`, but near generic boundary directions of an indefinite block (signature `(2,2)`) roots with
  `ψ ≈ ‖z‖^{−1}` are plentiful. So such a potential does not by itself give a rate.
* **Changing the parameter `s`** cannot help with blind directions: every member `sλ₊ + λ₋/s` of the
  pencil vanishes on the rational subspace `V = ker h(c) ∩ Qⁿ`, where `h = χ_c / lcm(f, f*)` and `f` is the
  minimal polynomial of `ρ`. `V ≠ 0` always in odd rank. Any bound must hold when `V ≠ 0`.

---

## 7. What to report

* The explicit `T(n, M)`, or separate explicit bounds for YES runs and NO runs.
* A complete proof, stating clearly which parts are complete and which rely on unproved claims, with
  exact statements of any cited theorems.
* For any new rule: its exact definition, its soundness proof from §3, and its cost per step.
* If the argument is incomplete: exactly how far it gets, and which step blocks it.
