# The dyadic descent `_Frame(U, weights, error).reduce()`: specification and proofs

Agent DYAD1, 2026-12-14. Source: `src-zip/writeup/dyadic-descent.tex` (pages 1–2, last paragraph of
page 3, page 4) and `src-zip/mutation_acyclic_dyadic.py` (`_Frame`, `dyadic_descent`). Lean:
`lean/QuiverMutation/DyadicDescent/` (definitions in `Spec.lean`).

Contents. §1 specification. §2 integer facts valid on every input. §3 soundness on every input.
§4 termination with an explicit fuel bound on every input. §5 completeness on valid frames (strict gap,
route lemma, sweeps, two-sweep lemma, guards, endpoint). §6 comparison with the note (gaps and fixes).
§7 Lean interface.

Notation. `n` labels `0..n-1`; `[n] = {0,…,n-1}`. `bl(m)` is Python's `int.bit_length` of `|m|`
(`bl(m) = ⌊log₂|m|⌋ + 1` for `m ≠ 0`, `bl(0) = 0`; Lean `Nat.size m.natAbs`). `S = U + Uᵀ`.

---------------------------------------------------------------------------------------------------

## 1. Specification (exactly as in the Python)

**Input.** An integer `n×n` matrix `U`, an integer row `w = weights ∈ ℤⁿ`, an integer `err = error ≥ 0`
(the program uses `err ∈ {0,1}`). `dyadic_descent` additionally checks that `U` is upper unitriangular;
`_Frame` itself does not. All statements below that need it say so.

**State.** Labels are permanent; only slots move.
* `order : [n] → [n]`, a bijection: slot `a` holds label `order[a]` (`pos(ℓ)` = slot of label `ℓ`);
* `h : [n] → ℤ` heights, `e : [n] → ℤ` error bounds (`err` in the Python), `G : [n]×[n] → ℤ` contacts.

**`__init__`.** `order = id`, `h_i = |w_i|`, `e_i = err`. If `min_i h_i ≤ err` (with `min ∅ = 1`) raise
`MorePrecision`. With `σ_i = +1` if `w_i > 0` else `-1`: `G_ij = σ_i σ_j S_ij`.

**Priority.** `π(ℓ) = (bl(h_ℓ), ℓ)` ordered lexicographically (a total order on labels; Lean encodes it as
the natural number `bl(h_ℓ)·n + ℓ`).

**`shorter(i, j)`** (`i ≠ j`). Let `(x, y)` be `(i, j)` sorted by `h` (stable: on a tie `x = i`),
`a = h_x, b = h_y, e = e_x, f = e_y, c = G_xy`.
1. If `b − a ≤ e + f`: if `e ≠ 0` and row `G_x· = G_y·` (as whole rows) raise `Obstruction`, else raise
   `MorePrecision`.
2. If `a² + b² ≤ c·a·b`: if `(a+e)² + (b+f)² ≤ c(a−e)(b−f)` raise `Obstruction`, else `MorePrecision`.
3. Return `(x, y)` (`x` is the *shorter*, `y` the *taller* label).

**`cross(i, j)`** (`G_ij > 0`). `(x, y) = shorter(i, j)`, `a, b, c, e, f` as above.
* *Division* if `c = 2` and `b < 2a`: `k = ⌊a/(b−a)⌋`, `(p, q, r, s) = (k+1, −k, −k−2, k+1)`, `contact = −2`.
* *Ordinary* otherwise: `η = +1` if `b > c·a` else `−1`; `(p, q, r, s) = (1, 0, −ηc, η)`, `contact = −ηc`.

Update (all right-hand sides use the old values):
`e_x ← |p|e + |q|f`, `e_y ← |r|e + |s|f`; `h_x ← pa + qb`, `h_y ← ra + sb`; if `h_x ≤ e_x` or
`h_y ≤ e_y` raise `MorePrecision`; for every `z ∉ {x, y}`: `G_xz = G_zx ← pG_xz + qG_yz`,
`G_yz = G_zy ← rG_xz + sG_yz`; `G_xy = G_yx ← contact`. Diagonal entries are never touched. Return the
*bit-loss flag* `bl(h_x') < bl(a) ∨ bl(h_y') < bl(b)`.

(The new vector of label `x` is `p·v_x + q·v_y`, of label `y` it is `r·v_x + s·v_y`; see §3.)

**`sweep(x, y)`.** `(t, g) = shorter(x, y)` (`t` the *traveller*, `g` the *goal* label);
`pos = pos(t)`, `goal = pos(g)`, `step = ±1` toward `goal`. While `pos ≠ goal`: `z = order[pos+step]`,
`c = G_tz`; if `c < 0` raise `Obstruction`; exchange the slots of `t` and `z`; if `c > 0` and
`cross(t, z)` returns `True`, return `True` (*interrupted sweep*); `pos += step`. Return `False`
(*completed sweep*). The loop runs exactly `|goal − pos(t)| ≤ n − 1` times unless it stops early.

**`next_pair()`.** Scan labels `y` in increasing priority; `earlier` = labels scanned before `y`.
`partners(y) = {x ∈ earlier : G_xy > 0}`. At the first `y` with nonempty partners return `(x, y)` where
`x` minimizes `|pos(x) − pos(y)|` (ties: the first in `earlier`, i.e. the lowest priority). If there is no
such `y` return `None`. Equivalently: `y` is the least-priority label having a *positive partner of lower
priority*; `x` is the nearest such partner. `None` iff `G_ij ≤ 0` for all `i ≠ j`.

**`reduce()`.** `completed = ∅`. While `(x, y) = next_pair()` is not `None`: if `sweep(x, y)` is `True`,
clear `completed`; else if `(x, y) ∈ completed` raise `Obstruction`; else add `(x, y)`. At the end return
`V` with `V_ab = G_{order[a], order[b]}` for `a < b`, `V_aa = 1`, `V_ab = 0` for `a > b`.

**Outcomes.** `ok V`, `MorePrecision`, `Obstruction` (and, for the Lean fuel version only, `outOfFuel`,
proved impossible with the fuel of §4).

**Sweeps, intervals, blocks.** A *sweep* is one call `sweep(next_pair())`. An *interval* is a maximal run
of consecutive sweeps whose only interrupted sweep, if any, is the last one (`completed` is cleared exactly
at interval ends).

---------------------------------------------------------------------------------------------------

## 2. Integer facts (every input)

Throughout, `cross` is reached only after `shorter` returned, so `0 ≤ e < a`, `0 ≤ f < b` (heights stay
`> e` by the checks in `__init__`/`cross`), `a < b` (from `b − a > e + f ≥ 0`), `c ≥ 1`, and the
**integer gap** `a² + b² > c·a·b` holds.

**Lemma 2.1 (crossing table).** Let `cross` return without exception, with new heights `a', b'` of
`x, y`.
1. Division (`c = 2, b < 2a`): `a' = a mod (b−a) < a`, `b' = (b−a) − a' ≤ b − a < b/2`. In particular
   `bl(b') < bl(b)`: **a division always loses a bit**.
2. Ordinary with `η = −1`: then `c ≥ 3`, `b > 2a`, `a' = a`, `b' = ca − b < a/2 < b/4`; **loses a bit**.
3. Ordinary with `η = +1`: `a' = a`, `b' = b − ca < b`. If no bit is lost then `bl(a) < bl(b)`.
4. Hence every crossing has `a' ≤ a`, `b' < b`; heights never increase; and **a crossing without bit
   loss is an ordinary `η = +1` step with `bl(h_x) < bl(h_y)`, that changes only label `y`** (`p,q = 1,0`,
   `e_x` unchanged) and leaves every bit length unchanged.

*Proof.* (1) `b < 2a` gives `b − a < a`, so `k = ⌊a/(b−a)⌋ ≥ 1` and `a' = a − k(b−a) = a mod (b−a)`,
`a' < b − a < a`; `b' = r·a + s·b = (k+1)b − (k+2)a = (b−a) − a'`; `2(b−a) < b`. A positive `b' < b/2`
has `bl(b') < bl(b)`. (2) `η = −1` means `b ≤ ca`. `c = 1` is impossible (`a < b`). `c = 2`: not a
division, so `b ≥ 2a`, hence `b = 2a` and `b' = 0 ≤ f`, so `cross` raised `MorePrecision`. So `c ≥ 3`;
if `b ≤ 2a` then `a² + b² − cab ≤ a² + b² − 3ab = (b−a)² − ab ≤ a² − ab < 0`, contradicting the gap;
so `b > 2a`. From the gap, `b'·b = cab − b² < a²`, so `b' < a²/b < a/2`. (3) `b > ca` so
`0 < b' = b − ca ≤ b − a`. Let `2^k ≤ b < 2^{k+1}`. No bit loss means `b' ≥ 2^k`, so
`ca = b − b' < 2^k`, `a < 2^k`, `bl(a) ≤ k < bl(b)`. (4) collects (1)–(3); in case 3 without bit loss
`bl(b') = bl(b)` because `b' ≤ b`. ∎

**Lemma 2.2 (completed sweeps).** If `sweep(x, y)` returns `False`, every crossing in it was a
no-bit-loss crossing, so all bit lengths (hence all priorities) are unchanged.
*Proof.* Lemma 2.1(4) for each crossing; slot exchanges do not touch heights. ∎
(That the traveller of a completed sweep is `x` is shown on valid frames, Lemma 5.3(4).)

---------------------------------------------------------------------------------------------------

## 3. Soundness on every input

Fix `U` **upper unitriangular** (`U_ii = 1`, `U_ij = 0` for `i > j`), `χ(u, v) = uᵀUv`, `S = U + Uᵀ`.

**Ghost vectors.** Attach to each label `ℓ` a vector `T_ℓ ∈ ℤⁿ` (input coordinates): initially
`T_ℓ = σ_ℓ e_ℓ`; `cross` replaces `(T_x, T_y)` by `(pT_x + qT_y, rT_x + sT_y)`. Let `P` be the matrix with
columns `T_{order[0]}, …, T_{order[n−1]}` (slot order).

**Invariant I (every input, every reachable state).**
* (I1) `G_ij = T_iᵀ S T_j` for all `i, j` (including the diagonal);
* (I2) `h_i = w·T_i`;
* (I3) `Pᵀ U P` is upper unitriangular;
* (I4) `det P = ±1`;
* (I5) with `X_k ∈ ℤⁿ` defined by `P X_k = e_k` (coordinates of the input basis vector `e_k` in the slot
  basis), each `X_k` is a real root of the symmetric matrix `Pᵀ S P`.

*Initial state.* `P = D = diag(σ)`, `Dᵀ U D` is upper unitriangular, `G = DSD = Pᵀ S P`, `h_i = |w_i| =
w·σ_i e_i`, `X_k = σ_k e_k` is `±` a simple vector of `DSD`, a real root (real roots are closed under
negation: `s_k e_k = −e_k`).

*Slot exchange at contact 0* (positions `a, a+1`, vectors `α = P e_a`, `β = P e_{a+1}`): by (I3)
`χ(β, α) = 0` and `G = χ(α, β) + χ(β, α) = χ(α, β)`, so contact `0` gives `χ(α, β) = 0`; after the
exchange the Gram matrix is the old one with the two rows and columns swapped, still upper
unitriangular. (I5): the new coordinates are the old ones with two entries swapped, i.e. the image
under the isometry permuting two simple vectors.

*Crossing.* The slots `a, a+1` hold `T_t, T_z` (exchanged first, so the crossing acts on the pair now at
`a, a+1` in the order `(z, t)` if `t` moved right, `(t, z)` if it moved left — in either case the pair of
vectors that was at `(a, a+1)` before the exchange is `(α, β)` with `χ(β, α) = 0`, `χ(α, β) = c > 0`).
Write `u = T_x, v = T_y` for the shorter and taller (whichever of `α, β` they are).
* Ordinary: `u' = u`, `v' = η(v − cu)`. If `u = α` (left): new slot pair `(v', u)`; `χ(u, v') =
  η(c − c) = 0`, `χ(v', v') = 1` (expand: `1 − c·c − 0 + c²`), `χ(v', u) = η(0 − c) = −ηc`. If `u = β`
  (right): new pair `(u, v')`; `χ(v', u) = η(0 − 0)·… = η(χ(α,β) − cχ(β,β)) = 0`, `χ(u, v') = η(0 − c) =
  −ηc`. In both cases the new left–right pair is triangular with upper entry `−ηc` (= `contact`).
* Division (`c = 2`): `u' = (k+1)u − kv`, `v' = (k+1)v − (k+2)u`. A direct expansion (done in Lean by
  `ring`) gives, for `u` left (`χ(u,v) = 2`, `χ(v,u) = 0`): new slot pair `(v', u')` with
  `χ(u', v') = (k+1)[−(k+2) + 2(k+1) − k] = 0`, `χ(v', u') = −2`, `χ(u',u') = χ(v',v') = 1`; for `u` right
  the symmetric computation gives new pair `(u', v')` with `χ(v', u') = 0`, `χ(u', v') = −2`.
* Rows against a third slot `b`: the new vectors are combinations of `α, β`; if `b < a` then
  `χ(·, P e_b)` vanishes on both, if `b > a+1` then `χ(P e_b, ·)` vanishes on both. So (I3) holds.
  (I1): the Python row update is exactly bilinearity; the diagonal stays `2 = 2χ(T,T)`; the new contact
  is `G_{x'y'} = χ(left, right) + χ(right, left) = contact`. (I2) by linearity. (I4): the change of basis
  is the `2×2` block `[[p, r], [q, s]]` (and a transposition of slots), `det = ps − qr = η` (ordinary),
  `(k+1)² − k(k+2) = 1` (division).
* (I5): the old slot vectors in the new basis are real roots of the new symmetric matrix `S'`:
  ordinary: `v = η s_{u}(v')` (`s_u(v') = v' − S(u, v')u = v' + ηc u`), and `u = u'`; division:
  `u = (k+1)u' + kv'`, `v = (k+2)u' + (k+1)v'`; with `S(u', v') = −2` the vectors `x_m = (m+1)u' + mv'`,
  `y_m = mu' + (m+1)v'` satisfy `x_0 = u'`, `y_0 = v'`, `x_{m+1} = s_{u'}(y_m)`, `y_{m+1} = s_{v'}(x_m)`
  (because `S(u', y_m) = 2m − 2(m+1) = −2`, `S(v', x_m) = −2`), so all are real roots, and `u = x_k`,
  `v = x_{k+1}`. Now apply the **transport lemma**: *if `N` is an isometry `Nᵀ S' N = S_old` and `N`
  maps every simple vector to a real root of `S'`, then `N` maps real roots of `S_old` to real roots of
  `S'`* (induction on the real root: `N s_i(r) = s_{Ne_i}(N r)` and real roots are closed under
  reflection in a real root, `s_ρ = w s_j w⁻¹` for `ρ = w e_j`). Here `N = M⁻¹` is the coordinate
  change, `X'_k = N X_k`.

**Theorem 3.1 (soundness, every input).** Let `U` be upper unitriangular. If `reduce()` returns `V`,
then `V` is upper unitriangular, `V_ab ≤ 0` for `a < b` (obtuse), and with `L = P⁻¹` (columns `X_k`):
`L ∈ GL_n(ℤ)`, `Lᵀ V L = U`, and every column `L e_k` is a real root of `V + Vᵀ`. Equivalently, with the
skew-symmetric `Q = quiverOfGram V` (`Q_ab = V_ba − V_ab`), which is upper labelled with
`companion Q = V` and `cartan Q = V + Vᵀ`: **`IsFrame U Q L`** in the sense of `Frames/Defs.lean`.

*Proof.* At return `next_pair()` is `None`, so `G_ij ≤ 0` for `i ≠ j`. By (I1) and (I3) `V = PᵀUP` (the
strict upper triangle of `PᵀUP` equals that of `PᵀSP = (G_{order[a],order[b]})` since the lower
triangle of `PᵀUP` is zero). Then `LᵀVL = (PL)ᵀU(PL) = U` because `PL = I`, and `Pᵀ S P = V + Vᵀ`, so
(I5) is the real-root claim. ∎

Remark. `D` cancels: the signs `σ` only orient the basis; `L e_k = X_k` already accounts for them.

---------------------------------------------------------------------------------------------------

## 4. Termination with an explicit fuel bound (every input)

Let `H = max_i |w_i|`, `Z = bl(H)`, `K = n(n−1)/2`.

**Lemma 4.1.** In every reachable state: `h_i > e_i ≥ 0` (so `h_i ≥ 1`, `bl(h_i) ≥ 1`), `h_i ≤ |w_i|`
(heights never increase, Lemma 2.1(4)), and `completed` is a duplicate-free set of pairs `(x, y)` with
`π(x) < π(y)` for the **current** priorities.
*Proof.* Heights: Lemma 2.1. `completed`: a pair is added only after a completed sweep, whose pair has
`π(x) < π(y)` (from `next_pair`) and which leaves all priorities unchanged (Lemma 2.2, first sentence);
it is added only if absent; on a bit loss the set is cleared. ∎

**Theorem 4.2 (fuel).** `reduce()` performs at most `(1 + n(Z−1))(K + 1) ≤ (1 + nZ)(K+1)` sweeps, each
with at most `n − 1` loop iterations, hence at most that many plus one calls of `next_pair`.
*Proof.* Potential `Φ = (Σ_i bl(h_i) − n)(K+1) + (K − |completed|) ≥ 0` (by Lemma 4.1, `|completed| ≤
#{(x,y) : π(x) < π(y)} = K` as `π` is injective). An interrupted sweep strictly lowers `Σ bl(h_i)`
(the flag is raised only on a strict drop, and no height increases) and resets `|completed|` to 0:
`Φ` drops by at least `(K+1) − K = 1`. A completed sweep either raises `Obstruction` (the run ends) or
adds a new pair: `Φ` drops by 1. Initially `Φ ≤ (nZ − n)(K+1) + K`. So the number of sweeps is at most
`Φ_0 + 1 ≤ (n(Z−1) + 1)(K+1)`. ∎

Lean: `reduceFuel fuel` counts loop iterations of `reduce` (one `next_pair` each); with
`fuel = (1 + n·Z)·(K+1) + 1` it never runs out (`reduceFuel_ne_none`).

---------------------------------------------------------------------------------------------------

## 5. Completeness on valid frames

### 5.1 Setting (the hypotheses, all part of the problem setting)
* `B0` skew-symmetric and upper labelled (an acyclic quiver with vertices in topological order);
  `A = companion B0` (its Euler matrix), `C = cartan B0 = A + Aᵀ`. Real roots of `C` are sign-coherent
  (library: `ST.realRoot_nonneg_or_nonpos`).
* `L0 ∈ ℤ^{n×n}` with **`IsFrame U B0 L0`**: `L0ᵀ A L0 = U` and every `L0 e_i` is a real root of `C`.
  (So the input basis is a frame of real roots; `det L0 = ±1`.) Write `ι(v) = L0 v` (coordinates in the
  simple system of `B0`); `χ_U(u, v) = χ_A(ιu, ιv)`.
* A real covector `ψ` with `ψ_k > 0` for every simple root `e_k` (the *true heights*; the scale `S` of
  the note is absorbed into `ψ`). Write `ψ(v) := ψ·ι(v)`. Then `ψ(r) ≠ 0` for every real root, and
  `r` is positive iff `ψ(r) > 0`.
* Integer weights with `|w_i − ψ(e_i)| ≤ err` for all `i` (`err ≥ 0` an integer).
* Only when `err ≠ 0`: `ψ` vanishes on the radical of `C` (`Cx = 0 ⇒ ψ·x = 0`). This holds for the
  beacon of page 4 (its eigenrows for `ρ^{±1} ≠ 1` vanish on the `Φ`-fixed radical); see §6 (G2) for why
  it is needed.

### 5.2 The valid-frame invariant
**Invariant V** (in addition to Invariant I): every ghost vector `ι(T_ℓ)` is a **positive real root** of
`C`, and `|h_ℓ − ψ(T_ℓ)| ≤ e_ℓ`.

*Initially*: `ι(σ_ℓ e_ℓ) = ±` a real root; `|w_ℓ| > err ≥ |w_ℓ − ψ(e_ℓ)|` forces
`sgn w_ℓ = sgn ψ(e_ℓ)`, so `ψ(T_ℓ) = |ψ(e_ℓ)| > 0` and `|h_ℓ − ψ(T_ℓ)| = |w_ℓ − ψ(e_ℓ)| ≤ err`.
*Crossing*: new vectors are real roots (§3: `η s_u(v)`, and `x_k, y_{k+1}`-type vectors), the integer
heights and the true heights obey the same linear recurrence, so `|h' − ψ(T')| ≤ |p|e + |q|f = e'`;
the check `h' > e'` gives `ψ(T') > 0`, i.e. positive. ∎

Consequences used below: (i) for any two labels, `h_x < h_y` and `h_y − h_x > e_x + e_y` imply
`ψ(T_x) < ψ(T_y)` (certified comparison) — so **the shorter label of `shorter` is the shorter one for
the true heights**; (ii) by (I3) the slot sequence `(ι T_{order[0]}, …)` is a complete exceptional
sequence of positive real roots in the sense of `AdjDescent/ClassLevel.lean`.

### 5.3 Strict gap
**Lemma 5.1 (strict gap (1)).** Let `u ≠ v` be positive real roots of `C`, linearly independent, with
`c = C(u, v) > 0`, `a = ψ(u)`, `b = ψ(v)`. Then `a² + b² − c·a·b > 0`. In particular `a ≠ b`.
*Proof.* `c = 1`: `a² + b² − ab = (a − b/2)² + 3b²/4 > 0`. `c ≥ 2`: put `f_0 = v`, `f_1 = u`,
`f_{j+1} = c f_j − f_{j−1}` (`j ∈ ℤ`). By induction `C(f_j, f_{j+1}) = c`, `C(f_j, f_j) = 2`, and
`f_{j+1} = −s_{f_j}(f_{j−1})`, so all `f_j` are real roots. Heights `h_j = ψ(f_j)` satisfy the same
recurrence and `Q = h_j² + h_{j+1}² − c h_j h_{j+1}` is independent of `j`. Suppose `Q ≤ 0`. Then
`h_{j+1}h_{j−1} = h_j² − Q > 0` for all `j`, so from `h_0, h_1 > 0` all `h_j > 0` (both directions):
every `f_j` is a positive root. Write `f_j = α_j v + β_j u`; for `c ≥ 2` the integers `β_j` (`j ≥ 1`) are
strictly increasing (`β_{j+1} − β_j ≥ β_j − β_{j−1} ≥ … = 1`), so the `f_j` (`j ≥ 1`) are pairwise
distinct (independence). The reflection `s_v` is linear with `s_v(f_0) = −f_0`, `s_v(f_1) = u − cv =
−f_{−1}`, and both `j ↦ s_v(f_j)` and `j ↦ −f_{−j}` satisfy the recurrence, so `s_v(f_j) = −f_{−j}` is a
negative root for every `j ≥ 1`: the inversion set of `s_v ∈ W` is infinite, contradicting
`invW_finite` (`NoStuck.lean`). `a ≠ b`: for `c = 1` `v − u = s_u(v)` is a real root, so
`ψ(v − u) ≠ 0`; for `c ≥ 2`, `a = b` gives `a²(2 − c) ≤ 0`. ∎

### 5.4 The route lemma
**Lemma 5.2 (route lemma).** Let `(γ_1, …, γ_n)` be positive real roots of `C` with upper
unitriangular Euler Gram matrix `(χ_A(γ_a, γ_b))`. Let `i < j` with `c = χ_A(γ_i, γ_j) > 0` and
`i < k < j`.
* If `ψ(γ_i) < ψ(γ_j)` then `χ_A(γ_i, γ_k) ≥ 0`.
* If `ψ(γ_j) < ψ(γ_i)` then `χ_A(γ_k, γ_j) ≥ 0`.
Since `χ_A(γ_k, γ_i) = χ_A(γ_j, γ_k) = 0`, both say: the **contact** (`C`-pairing) of the shorter endpoint
with every intervening root is `≥ 0`.

*Proof (uses only Lean-formalized results).* Fix any field `k` (e.g. `ℚ`).
1. (`exists_excSeq_of_gram`, AdjDescent/ClassLevel; this is Igusa–Schiffler, formalized) there is an
   exceptional sequence of `kB0`-modules `E_1, …, E_n` with `dim E_a = γ_a`.
2. (`pos_iff_homDim_ne_zero`) `c > 0` gives a nonzero `f : E_i → E_j`; `Ext¹(E_j, E_i) = 0`.
3. (`mono_or_epi`, ST/Ext1 = Happel–Ringel) `f` is injective at every vertex or surjective at every
   vertex. Injective gives `γ_i ≤ γ_j` coordinatewise, hence `ψ(γ_i) ≤ ψ(γ_j)` (`ψ_k > 0`); surjective
   gives `ψ(γ_j) ≤ ψ(γ_i)`.
4. Case `ψ(γ_i) < ψ(γ_j)`: `f` is not surjective everywhere (else `ψ(γ_j) ≤ ψ(γ_i)`), so injective.
   (`extDim1_le_of_injective`, ST/LES: hereditary right exactness) `dim Ext¹(E_i, E_k) ≤
   dim Ext¹(E_j, E_k) = 0` (`k < j` in the exceptional sequence). Euler's formula (`euler`):
   `χ_A(γ_i, γ_k) = dim Hom(E_i, E_k) − dim Ext¹(E_i, E_k) ≥ 0`.
5. Case `ψ(γ_j) < ψ(γ_i)`: `f` is surjective; (`extDim1_le_of_surjective`) `dim Ext¹(E_k, E_j) ≤
   dim Ext¹(E_k, E_i) = 0` (`i < k`), so `χ_A(γ_k, γ_j) = dim Hom(E_k, E_j) ≥ 0`. ∎

This is the argument of the note; every ingredient (Igusa–Schiffler realization, Hom/Ext sign of `χ`,
Happel–Ringel, right exactness of `Ext¹`) is already a Lean theorem in the library, built from scratch
over a field (ST/, AdjDescent/). No new representation theory is needed. (See §6 (G7).)

### 5.5 Anatomy of a sweep on a valid frame
Fix a sweep with `(x, y) = next_pair()`, traveller `t`, goal `g` (`{t, g} = {x, y}`). Let
`Low = {z : π(z) < π(y)}`, `High = {z : π(z) > π(y)}`. *Intervening* labels are those whose slots lie
strictly between `pos(t)` and `pos(g)` at the start.

**Lemma 5.3.** On a valid frame:
1. (`next_pair` minimality) `Low` is pairwise obtuse: `G_ab ≤ 0` for `a ≠ b` in `Low`.
2. Every intervening `z ∈ Low` has `G_tz = 0`. (If `t = x`: route lemma gives `≥ 0`, item 1 gives
   `≤ 0`. If `t = y`: route lemma gives `≥ 0`; `G_yz > 0` would make `z` a lower-priority partner of `y`
   strictly closer than `x`.)
3. The traveller's vector, and the vectors of all not-yet-met labels, are unchanged until the sweep
   ends; at each meeting `G_tz` equals its value at the start of the sweep, which is `≥ 0` (route lemma).
   Hence **the sweep never raises `Obstruction` for a negative contact**. (Induction along the loop: a
   crossing with `z ∈ Low` cannot happen by item 2; a crossing with `z ∈ High` (so `π(z) > π(y) ≥
   π(t)`, `bl(h_z) ≥ bl(h_t)`) either loses a bit (sweep ends) or, by Lemma 2.1(4), has pivot of strictly
   smaller bit length, which must be `t`, so only `z` changes.)
4. If the sweep completes: the traveller is `x` (`bl(h_x) < bl(h_y)` at the final no-loss crossing,
   Lemma 2.1(4)), only labels in `High ∪ {y}` change vectors, `y` changes last to `T_y − c T_x`, and
   afterwards `G_xy = −c < 0`. The slot order changes exactly by moving `x` from its slot to the slot
   just past `y` (all other labels keep their relative order). All priorities are unchanged
   (Lemma 2.2). The new state is again a valid frame.

### 5.6 The two-sweep lemma (the guard never fires)
**Lemma 5.4 (monotone `y`).** Within an interval, after a completed sweep with pair `(x, y)`, every later
`next_pair()` in the interval returns `(x', y')` with `π(y') ≥ π(y)`, and `Low(y)` stays pairwise obtuse
with unchanged vectors as long as the chosen label is `y`.
*Proof.* Lemma 5.3(4): `Low(y)` keeps its vectors, so stays pairwise obtuse (5.3(1)). A label `z` with
`π(z) < π(y)` has all its lower-priority labels in `Low(y)`, so no positive lower partner. ∎

**Lemma 5.5 (two-sweep lemma).** On a valid frame, within an interval no pair completes two sweeps;
hence `reduce` never raises the repeated-pair `Obstruction`.

*Proof.* We maintain, along the interval, with `y*` the chosen label of the last completed sweep (any
label of minimal priority if none), the invariant
* (M) every pair in `completed` has second component of priority `≤ π(y*)`, and `Low(y*)` is pairwise
  obtuse;
* (J) for every `(x0, y*) ∈ completed`, writing `btw(z)` for "`pos(z)` strictly between `pos(y*)` and
  `pos(x0)`":
  * (J1) `G_{x0 y*} < 0`, or some `x' ∈ Low(y*)` with `btw(x')` has `G_{x0 x'} < 0`;
  * (J2) every `x' ∈ Low(y*)` with `btw(x')` and `G_{x0 x'} < 0` has `(x', y*) ∈ completed`.

*The guard never fires.* Suppose the next pair is `(x0, y)` and its sweep completes. By (M) and Lemma 5.4
`π(y) ≥ π(y*)`; if `π(y) > π(y*)` the pair is not in `completed`. If `y = y*` and `(x0, y*) ∈
completed`: the sweep is completed so the traveller is `x0` (5.3(4)); `G_{x0 y*} > 0` (it was chosen), so
by (J1) some `x' ∈ Low(y*)` lies strictly between the traveller `x0` and the goal `y*` with
`G_{x0 x'} < 0`, contradicting Lemma 5.3(2).

*Preservation under a completed sweep `(x1, y)` with `(x1, y) ∉ completed`.*
New `y` vs old `y*`: `π(y) ≥ π(y*)`. If `π(y) > π(y*)` the new (J) concerns only the new pair
`(x1, y)`: right after the sweep `x1` is adjacent to `y` (nothing between) and `G_{x1 y} = −c < 0`;
(M) holds by 5.3(1),(4). If `y = y*`: the new pair satisfies (J) as just said. For an old pair
`(x0, y*)`:
* vectors of `Low(y*)` are unchanged; `G_{x0 y*}` changes to `G_{x0 y*} − c·G_{x0 x1}`;
  `G_{x0 x1} ≤ 0` (both in `Low`).
* If `G_{x0 x1} = 0` nothing in (J1), (J2) changes: the relative slot order of labels other than `x1`
  is unchanged, and `x1` is irrelevant to (J) for `x0` (its contact with `x0` is 0).
* If `G_{x0 x1} < 0`: before the sweep, `x1` was not strictly between `y*` and `x0` (by (J2) it would be in
  `completed`), and `x0` was not strictly between `x1` and `y*` (it would be an intervening `Low` label of
  the sweep with traveller `x1` with nonzero contact, contradicting 5.3(2)). So `x1` was on the other side
  of `y*` from `x0`. After the sweep, `x1` sits adjacent to `y*` on `x0`'s side: strictly between `y*` and
  `x0`. So (J1) holds with `x' = x1`, and (J2) holds since `(x1, y*)` is now in `completed`; for other
  `x'` the betweenness is unchanged.
(M) is preserved: the new pair's second component is `y`, `π(y) ≥ π(y*)`; `Low(y)` is pairwise obtuse by
5.3(1),(4). At an interval end `completed = ∅` and the invariant holds trivially. ∎

**Lemma 5.6 (no exceptions on valid frames).** Every call of `shorter` on a valid frame returns or raises
`MorePrecision`: the `Obstruction` branches need (a) equal rows with `e ≠ 0`, impossible because equal
rows put `T_x − T_y` in the radical of `C`... precisely: `G_x· = G_y·` gives `C(ι(T_x − T_y), ι T_z) = 0`
for all `z`, the `ιT_z` form a basis, so `ι(T_x − T_y) ∈ rad C`, so `ψ(T_x) = ψ(T_y)` (hypothesis for
`err ≠ 0`), while `G_xx = G_yx` forces `c = 2` and Lemma 5.1 gives `ψ(T_x) ≠ ψ(T_y)`; or (b) a certified
gap violation `(a+e)² + (b+f)² ≤ c(a−e)(b−f)`, which with `A = ψ(T_x) ∈ [a−e, a+e]`,
`B = ψ(T_y) ∈ [b−f, b+f]`, all positive, gives `A² + B² ≤ cAB`, contradicting Lemma 5.1. The sweep's
negative-contact `Obstruction` never fires (5.3(3)); the repeated pair never fires (5.5).

**Theorem 5.7 (completeness).** In the setting 5.1, `reduce()` never raises `Obstruction`. If
`err = 0` it also never raises `MorePrecision`, so it returns some `V`.
*Proof.* Lemmas 5.3, 5.5, 5.6, and termination (§4). For `err = 0`: `h = ψ(T)` exactly. `__init__`:
`w_i = ψ(e_i) ≠ 0` (real root). `shorter`: `b − a ≤ 0` means `a = b`, impossible by Lemma 5.1;
the gap holds by Lemma 5.1. `cross`: the new heights are true heights of real roots (§5.2), nonzero, and
positive by Lemma 2.1 (`b − ca > 0` in case 3; division heights `a mod (b−a)` is a height of the real root
`u − kδ`, so nonzero, so positive; `ca − b > 0` in case 2 since `b = ca` would make `v − cu` a real root of
height 0). ∎

### 5.7 The endpoint is a permutation of the simple system
**Theorem 5.8.** If `reduce()` returns `V` (at any `err`; positivity of the final vectors is certified by
`h > e`), then the final vectors `ι T_{order[a]}` are
the simple roots `e_{π(a)}` for a permutation `π`, and `V = Pᵀ U P` equals `A` reindexed:
`V_ab = A_{π(a)π(b)}`; hence `quiverOfGram V = relabel π B0` (connected iff `B0` is).
*Proof.* Let `R = L0 P` (columns `ι T_{order[a]}`, positive real roots, `R ≥ 0` entrywise, `det R = ±1`).
`V = Rᵀ A R`, so `A⁻¹ = R V⁻¹ Rᵀ`. `V = I − N` with `N ≥ 0` strictly upper triangular (obtuse), so
`V⁻¹ = Σ_{m<n} N^m ≥ 0` with unit diagonal; the same for `A = I − N_A` (`B0` upper labelled). Then
`1 = (A⁻¹)_ii = Σ_{k,l} R_ik (V⁻¹)_kl R_il ≥ Σ_k R_ik²`. So each row of `R` has at most one nonzero
entry, equal to `1`; `R` is invertible, so it is a permutation matrix. ∎

---------------------------------------------------------------------------------------------------

## 6. Comparison with the note: gaps and fixes

* **(G1) Two-sweep lemma (page 2, last paragraph before the panel).** The note's argument ("Suppose `x` is
  the first partner to pass `y` twice. Any earlier-priority root nonorthogonal to `x` stays on the same side
  of `x` …") is a sketch: it does not say why, at the second meeting, no nonorthogonal `Low` label sits
  between `y` and `x`. Fixed by the explicit invariant (M)+(J) of Lemma 5.5, whose clause (J2) ("every
  nonorthogonal `Low` label between `y*` and `x0` has itself completed with `y*`") carries exactly the
  "first repetition" information; the guard then never fires by Lemma 5.3(2). Checked exactly by
  `descent_check.py` (assertions `(M)`, `(J1)`, `(J2)` on every state).
* **(G2) Equal-rows `Obstruction` (page 4 / `shorter`).** It is sound to raise only if the true heights
  vanish on the radical of `C`; for an arbitrary positive `ψ` and a degenerate `C` it can fire on a valid
  frame. The note's beacon satisfies it (eigenrows of `ρ^{±1} ≠ 1` vanish on the `Φ`-fixed radical), so
  the completeness theorem carries the hypothesis `Chamber.rad` (`φ` kills `ker(U+Uᵀ)`), needed only when
  `err ≠ 0` (for `err = 0` the branch is dead: `e = 0`).
* **(G3) Traveller fixed (page 2).** The note says "only [higher-priority intermediates] can change before
  an interruption. Thus the traveller stays fixed". Made precise in Lemma 5.3(3): a crossing of the
  traveller with a `High` label either loses a bit (the sweep ends) or, by Lemma 2.1(3), has a pivot of
  strictly smaller bit length, which must be the traveller; crossings with `Low` labels do not happen by
  5.3(2) (both cases `t = x`, `t = y`).
* **(G4) Heights never increase on every input.** The sweep bound needs that an `η = −1` flip does not
  increase the taller height; this uses the integer gap checked in `shorter` (Lemma 2.1(2)). The note's
  bound is correct on every input with this remark.
* **(G5) Connectivity at every precision.** The page-3 permutation argument (Theorem 5.8) only needs the
  final vectors to be positive real roots, which holds at every `err` because `h > e` certifies positivity.
  So `ok V ⇒ V` is a relabelling of `companion Q0` also in the early trials (needed by DYAD2: Python returns
  `False` on a disconnected endpoint at any precision).
* **(G6) Route lemma.** The note's proof (Igusa–Schiffler + Happel–Ringel + right exactness of `Ext¹`) is
  correct and complete. Every ingredient is already a Lean theorem proved from scratch in the library over
  a field (`exists_excSeq_of_gram`, `pos_iff_homDim_ne_zero`, `euler`, `mono_or_epi`,
  `extDim1_le_of_injective/surjective`), so no unformalized representation theory is used. A proof by
  root combinatorics alone (without modules) is not given; see the Phase-1 report.
* **(G7) Edge cases.** `min(h, default=1) <= error` makes `n = 0, error ≥ 1` raise `MorePrecision`
  (transcribed). The regression family `U = [[1,−k−2,k],[0,1,−2],[0,0,1]]`, heights `(1, k+3, −k−1)` is the
  note's family only for even `k` (for odd `k` the descent returns `None`; the test uses `k = 2^1024`).

---------------------------------------------------------------------------------------------------

## 7. Lean interface (`lean/QuiverMutation/DyadicDescent/Spec.lean`)

Namespace `QuiverMutation.DyadicDescent`. Definitions (computable, transcribing §1): `Outcome` (`ok V`,
`more`, `obstruct`), `Exc`, `bitLen`, `FState`, `initD`, `shorterD`, `crossCoeffs`, `crossG`, `crossD`,
`nbSlot`, `sweepLoop`, `sweepD`, `prio`, `slotDist`, `partners`, `nextPairD`, `reduceLoop` (fuel; `none` =
out of fuel), `outV`, `fuelD w = (1 + Σᵢ bitLen wᵢ)(n(n−1)/2 + 1) + 1`, `reduceD U w err`, and the structure
`Chamber U φ` (DYAD2's form: `Q0` skew, upper labelled, connected; `L0ᵀ (companion Q0) L0 = U`; columns of
`L0` real roots of `cartan Q0`; `φ(L0⁻¹ e_v) > 0`; `φ` kills `ker(U + Uᵀ)`).

Statements (Props in `Spec.lean`, theorems in the proof files, axioms checked in `CheckAxioms.lean`):
* `TerminatesStmt` / `reduceD_terminates`: `initD U w err = ok st → reduceLoop (fuelD w) st [] ≠ none`.
* `SoundStmt` / `reduceD_sound`: `IsUnitri U → reduceD U w err = .ok V → IsUnitri V ∧ (∀ i j, i < j →
  V i j ≤ 0) ∧ ∃ L, Lᵀ * V * L = U ∧ ∀ k, IsRealRoot (V + Vᵀ) (L *ᵥ simple k)`.
* `CompleteStmt` / `reduceD_complete`: `Chamber U φ → (∀ k, |w k − φ k| ≤ err) → reduceD U w err ≠
  .obstruct ∧ (err = 0 → reduceD U w err ≠ .more) ∧ ∀ V, reduceD U w err = .ok V → IsConnected (Vᵀ − V)`.

`EvalTest.lean` evaluates `reduceD` on the regression tests of `test_mutation_acyclic_dyadic.py` and the
note's example (same outputs as Python).

**Agreed interface changes (2026-12-14, with DYAD2/main).** `Chamber` has no radical field; instead
`CompleteStmt` assumes `err ≠ 0 → ∀ x, (U + Uᵀ) *ᵥ x = 0 → ev φ x = 0` (needed only for the equal-rows branch,
§6 (G2)). `CompleteStmt` also assumes `IsUnitri U` (without it the input basis need not be an exceptional
sequence in slot order).

**Status: all proved, axioms `[propext, Classical.choice, Quot.sound]`** (`CheckAxioms.lean`):
`reduceD_sound` (Sound.lean), `reduceD_terminates` (Fuel.lean), `reduceD_complete` (Complete.lean).

| paper | Lean |
|---|---|
| Lemma 2.1 (crossing table) | `Int.lean`: `cross_table`, `cross_noloss`; `ValidStep.lean`: `cross_nonneg` |
| §3 Invariant I, Theorem 3.1 | `Ghost.lean` (`pair_update_unitri`, `realRoot_transport`, `pair_roots`, `string_roots`), `GhostInv.lean` (`GInv`, `ginv_init`), `GhostStep.lean` (`crossG_ghost`, `ginv_swap0`, `ginv_cross_core`), `Sound.lean` (`reduceD_sound`) |
| Lemma 4.1, Theorem 4.2 | `Fuel.lean`: `HInv`, `cross_mono`, `sweepLoop_mono`, `card_prio_lt`, `reduceLoop_ne_none`, `reduceD_terminates` |
| Lemma 5.1 (strict gap) | `Gap.lean`: `strict_gap` (dihedral sequences, `invW_finite`) |
| Lemma 5.2 (route lemma) | `Route.lean`: `route_lemma`; slot form `SweepPrep.lean`: `route_contact` |
| Invariant V | `Valid.lean` (`VInv`, `vinv_init`, `kron_string`), `ValidStep.lean` (`vinv_cross_core`, `VInv.gap`, `VInv.heights_ne`, `VInv.rows_ne`, `shorterD_valid`, `crossCore_valid0`) |
| Lemma 5.3 | `SweepPrep.lean` (`nextPairD_low`, `nextPairD_nearest`), `SweepValid.lean` (`LoopInv`), `SweepLoop.lean` (`interv`, `loop_valid`), `SweepDone.lean` (`Completed`, `sweepD_valid`) |
| Lemmas 5.4–5.5 (two-sweep) | `TwoSweep.lean`: `TwoInv` ((M1),(M2),(Mlow),(J1),(J2)), `guard_valid`, `twoinv_step` |
| Theorems 5.7, 5.8 | `Complete.lean`: `reduceLoop_valid`, `endpoint_perm`, `reduceD_complete` |
