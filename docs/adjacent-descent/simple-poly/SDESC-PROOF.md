# SDESC: a simple root descent with a polynomial update bound (complete proof)

Agent SDESC, 2026-12-12. Self-contained proof of termination, correctness, an explicit polynomial update bound and
polynomial bit sizes for one simple full-root descent rule. It is the [one-way partner rule](ONE-WAY-DESCENT.md) with
three repairs (§0.2). The counting follows [Gram descent](GRAM-DESCENT.md); every step is re-proved here, and the
classification of affine diagrams is never used. Exact-arithmetic checks: [`sdesc_check.py`](sdesc_check.py) (§12).

## 0. Statement

### 0.1 Setting

`U` is an integral upper unitriangular `n × n` matrix (`n ≥ 2`), `h₀ ∈ ℤⁿ` a height row with `H₀ = max_j |h₀,j| ≥ 1`,
and `Z = ⌊log₂ H₀⌋ + 1` (the bit length of `H₀`). The rule keeps the **current Euler matrix** `E` and the **current
height row** `h`; a column operation `M` (an integer matrix with `det M = ±1`) acts by `E ← MᵀEM`, `h ← hM`.
Columns of `E` are labelled `1..n`; `e_j` is the `j`-th unit column *in current coordinates*. Write
`A = E + Eᵀ`, `(u, v) = uᵀAv`, `h(v) = h·v`. Implicitly the current columns are the vectors `b_j = M_tot e_j` of
`ℤⁿ` (input coordinates, form `A₀ = U + Uᵀ`), where `M_tot` is the product of all column operations; then
`E = M_totᵀ U M_tot`, `A_{jl} = (b_j, b_l)` and `h_j = h₀(b_j)`.

Constants: `K = 2(n+1)³ + 1` (eligibility) and `CAP = 2(n+1)³` (search length).

### 0.2 The rule (SDESC)

**Start.** If some `h_j = 0`, reject. Negate every column of negative height (`M` = diagonal of signs).

**Loop.**

1. **Pair.** Among unordered pairs of distinct labels `{u, v}` with `A_{uv} > 0` call `x` the one of smaller height
   (smaller label on equal heights) and `y` the other. Choose the pair minimizing `(h_y, −A_{xy}, y, x)`
   lexicographically. If there is none, **return** `(E, h)`. Put `H = h_y`, `R = A_{xy}`, `i = x`.
2. **Eligible labels.** `V = { j : 2h_j ≤ H and A_{yj} ≥ −K·R }`.
3. **Partner search** (temporary data only). It *succeeds* only if `i ∈ V` and some `j ∈ V∖{i}` has `A_{ij} < 0`.
   Then let `j₀` be the least such label, `z := e_{j₀}`, and repeat at most `CAP` times: if
   `min_{j∈V} (z, e_j) ≠ −1` stop; otherwise let `j` be the least label `≠ i` with `(z, e_j) = −1`, or `j = i` if
   there is none, and set `z := z + e_j`. After the loop the search succeeds iff
   `(z, e_i) = −2` **and** `(e_i + z, e_j) ≤ 0` for all `j ∈ V` (*radical check*).
4. **Shift size.** On success put `δ = e_i + z`, `g = h(δ)`, `L = −(e_y, δ)`, `k = ⌊(H − 2h_i)/(2g)⌋`, and if `L > 0`
   replace `k` by `min(k, ⌊R/(2L)⌋)`. On failure `k = 0`.
5. **Update.**
   * *Pair division* (`k = 0` and `R = 2`): `t := H − h_x`; if `t = 0` reject; `j := ⌊h_x/t⌋`; if `h_x − jt = 0`
     reject; replace columns `x, y` by `(1+j)e_x − j e_y` and `−(j+2)e_x + (j+1)e_y`.
   * *Reflection* (otherwise): `β := (k+1)e_i + kz` (so `β = e_i` if `k = 0`), `a := (e_y, β)`,
     `H' := H − a·h(β)`. If `H' = 0` reject. If `H' > 0` replace column `y` by `e_y − aβ`. If `H' < 0`: if
     `2|H'| > H` reject (*flip guard*), else replace column `y` by `−(e_y − aβ)`.
   Apply the column operation to `(E, h)` and repeat.

A step with `k ≥ 1` is a **shift**; a reflection with `k = 0` (including pair division with `j = 0`, which is the
reflection `e_y ↦ e_y − 2e_x`) is **ordinary**. Each step is a function of `(E, h)` only.

**Changes against ONE-WAY.** (a) The *radical check* in step 3 (accept `z` only if `δ = x + z` pairs nonpositively
with all eligible labels). It makes `δ` the null vector of an affine block (Lemma 3.6), so the count is the Gram
descent count and the crossing estimates of PARTNER and the uniform coefficient bound 231 of ONE-WAY are not needed.
(b) The search is capped at `CAP` additions; on affine components it never reaches the cap (Lemma 3.5).
(c) The eligibility constant is `K = 2(n+1)³ + 1` instead of `6n`: `6n` needs marks `≤ 6` of affine diagrams (the
classification); `K` bounds `‖d‖₁` for every affine block on `≤ n` nodes without it (Lemma 3.5).

### 0.3 Theorem

For every input `(U, h₀)`:

1. **(Termination and bound)** The loop performs at most
   `N(n, H₀) = 4nZ + 5n²Z·(4n²+1)·(3nZ(2 + 61nK³) + 1) ≤ 126000 · n⁶ (n+1)⁹ · Z²`
   successful updates and then returns or rejects.
2. **(Output)** A returned `(E, h)` has `h > 0`, `A = E + Eᵀ` with diagonal `2` and nonpositive off-diagonal
   entries, and `E = M_totᵀ U M_tot` with `M_tot ∈ GL_n(ℤ)`. The columns `b_j` of `M_tot` and the unit vectors
   generate the same reflection group, each `b_j` is a real root of `(e_1, …, e_n)` and each `e_j` is a real root of
   `(b_1, …, b_n)` (§2).
3. **(Valid inputs)** If `(U, h₀)` is *valid* (Definition 2.3: the unit vectors are a generating real-root frame
   of a root system with simple system `Π` on which `h₀` is positive), the rule never rejects and returns `Π` up to
   order: `{b_j} = Π`.
4. **(Bit sizes)** With `s = max(1, max |U_{jl}|)`, every entry of every `E` has absolute value
   `≤ s·(25H₀²)^N`, i.e. bit length `≤ log₂ s + N(2Z + 5)`; heights stay in `[1, H₀]`; all temporary integers of a
   step are polynomial in these (§10). One update costs `O(n⁴)` integer operations.

So rejection is correct (only invalid inputs are rejected), and the number of updates is `O(n¹⁵ Z²)`. With the
classification of affine diagrams (marks `≤ 6`) and `K = 2n + 30` the same proof gives `O(n⁸ Z²)` (§11).

## 1. Basic invariants

**Lemma 1.1 (unimodular updates).** Each update is a column operation with `det = ±1`; `E` keeps unit diagonal.
*Proof.* Pair division: `det [[1+j, −(j+2)], [−j, j+1]] = (1+j)² − j(j+2) = 1`. Reflection: `y ∉ V` (as
`2h_y > H`) and `i ≠ y`, so `β_y = 0`; the operation is the identity except column `y`, whose `y`-entry is `±1`.
Norms: `z` is built from `e_{j₀}` by additions `z ↦ z + e_j` at `(z, e_j) = −1`, i.e. by simple reflections
`s_j z = z − (z, e_j)e_j`, so `(z, z) = 2`; with `(e_i, z) = −2` Lemma 2.1 gives `(β, β) = 2`, hence
`(e_y − aβ, e_y − aβ) = 2 − 2a² + 2a² = 2`. Pair division preserves norms by Lemma 2.1. `E_{jj} = A_{jj}/2 = 1`. ∎

**Lemma 1.2 (heights).** After every successful update all heights are positive integers, no slot's height increases
and the target's height decreases strictly.
*Proof.* Reflection: only slot `y` changes, to `|H − a·h(β)|` with `a·h(β) > 0`; positive by the zero test; `< H`
unflipped, `≤ H/2` flipped. (Here `a ≥ 1`: `a = R` if `k = 0`, and `2a ≥ R` by the choice of `k`; `h(β) ≥ 1`.)
Pair division: the new heights are `h_x − jt ∈ (0, h_x]` and `(j+1)t − h_x ∈ (0, t]`, `t = H − h_x < H`. ∎

**Lemma 1.3 (lower columns are obtuse).** At each loop iteration any two distinct columns of height `< H` pair `≤ 0`
(a positive pair among them would have a smaller taller height). In particular `V` is pairwise obtuse.

## 2. Root systems; correctness on valid inputs

For a family `Γ = (γ_1, …, γ_n)` of norm-2 vectors of `ℤⁿ` (form `A₀`) let `s_γ(v) = v − (v, γ)γ`,
`W(Γ) = ⟨s_{γ_j}⟩` and `Φ(Γ) = W(Γ)·{γ_j}` (its real roots; `Φ(Γ) = −Φ(Γ)` since `s_γγ = −γ`).

**Lemma 2.1 (strings).** Let `(f₀, f₀) = (f₁, f₁) = 2`, `(f₀, f₁) = α ≥ 2` and `f_{m+1} = αf_m − f_{m−1}` (`m ∈ ℤ`).
Then `(f_m, f_m) = 2`, `(f_m, f_{m+1}) = α`, `f_{m+1} = −s_{f_m}(f_{m−1})` and `s_{f_j}(f_{j+m}) = −f_{j−m}`. Hence all
`f_m` lie in `⟨s_{f₀}, s_{f₁}⟩·{f₀, f₁}` and `⟨s_{f_m}, s_{f_{m+1}}⟩ = ⟨s_{f₀}, s_{f₁}⟩`.
*Proof.* Induction: `(f_{m+1}, f_{m+1}) = 2α² − 2α·α + 2 = 2`, `(f_{m+1}, f_m) = 2α − α = α`, and
`s_{f_m}(f_{m−1}) = f_{m−1} − αf_m = −f_{m+1}`. Both sides of `s_{f_j}(f_{j+m}) = −f_{j−m}` satisfy the same
recursion in `m` and agree at `m = 0, 1`. ∎

For `α = 2`, `f_m = f₀ + m(f₁ − f₀)`. *Shift:* `f₀ = −z`, `f₁ = e_i` give `β = (k+1)e_i + kz = f_{k+1}`.
*Pair division:* `f₀ = e_y`, `f₁ = e_x` give the new columns `f_{j+1}` and `−f_{j+2}`.

**Lemma 2.2 (moves preserve the root system both ways).** If `Γ'` is the frame after an update of `Γ`, then
`W(Γ') = W(Γ)`, `Γ' ⊂ Φ(Γ)` and `Γ ⊂ Φ(Γ')`.
*Proof.* Reflection: `z ∈ W(Γ_V)·b_{j₀}` (simple reflections at labels of `V`), so by Lemma 2.1 `β ∈ Φ(Γ_{V∪i})` and
`s_β ∈ W(Γ_{≠y})` (`s_{wγ} = ws_γw⁻¹`). Then `b'_y = ±s_β b_y`, `s_{b'_y} = s_β s_{b_y} s_β`, and conversely
`b_y = ±s_β b'_y` with `s_β ∈ W(Γ'_{≠y}) = W(Γ_{≠y})`. Pair division: Lemma 2.1 for the pair `(b_y, b_x)`. ∎

By induction the output frame `Γ_fin = (b_j)` and the input frame `(e_j)` (input coordinates) generate the same
reflection group and each is contained in the real roots of the other; this is item 2 of the theorem.

**Definition 2.3 (valid input).** `(U, h₀)` is *valid* if there is a `ℤ`-basis `Π = (π_1, …, π_n)` of `ℤⁿ` with
`(π_a, π_a) = 2`, `(π_a, π_b) ≤ 0` for `a ≠ b`, `h₀(π_a) > 0` for all `a`, `W(Π) = W(e_1, …, e_n)` and every `e_j`
in `Φ(Π)`. (This is a generating real-root frame of the root system with Cartan matrix `ΠᵀA₀Π`.)

We use two standard facts for `Φ = Φ(Π)` (Kac, *Infinite-dimensional Lie algebras*, §§1.3, 3.7, 5.1; in Lean:
`Kac`/`Weyl` real roots, `PosSys`, `posSys_inv_finite`): **(F1)** every real root is a nonnegative or nonpositive
integer combination of `Π`; **(F2)** for `w ∈ W` the set `{γ ∈ Φ⁺ : wγ ∈ −Φ⁺}` is finite. By (F1) and
`h₀(π_a) ≥ 1`, real roots have nonzero height and `h₀(γ) > 0 ⟺ γ ∈ Φ⁺`.

**Lemma 2.4 (pair discriminant).** For distinct `u, v ∈ Φ⁺`,
`D(u, v) = h₀(u)² + h₀(v)² − (u, v)h₀(u)h₀(v) > 0`.
*Proof.* If `α = (u, v) ≤ 1`, `D ≥ h(u)² + h(v)² − h(u)h(v) > 0`. Let `α ≥ 2`, `f₀ = v`, `f₁ = u` as in Lemma 2.1
(real roots), `p_m = h₀(f_m)`. Then `p_{m+1} = αp_m − p_{m−1}` and `p_m² + p_{m+1}² − αp_mp_{m+1} = D` for all `m`.
Suppose `D ≤ 0`. If `p_m, p_{m+1} > 0` then `p_{m+2}p_m = αp_mp_{m+1} − p_m² ≥ p_{m+1}² > 0`, so `p_{m+2} > 0`; the
same backwards. Hence all `f_m ∈ Φ⁺`. Writing `f_m = a_m u + b_m v`, `a_{m+1} − a_m ≥ a_m − a_{m−1} ≥ 1` for `m ≥ 1`
(`u, v` are independent, being distinct positive norm-2 vectors), so the `f_m` (`m ≥ 1`) are distinct, and
`s_v(f_m) = −f_{−m} ∈ −Φ⁺`, contradicting (F2) for `w = s_v`. ∎ (Lean: `UserImpl.pair_pos_of_obtuse`.)

**Lemma 2.5 (no rejection on valid inputs).** On a valid input every current column is a positive real root
(Lemma 2.2, positive heights), and no rejection occurs.
*Proof.* Zero heights are impossible for real roots. Pair division: `(b_x, b_y) = 2`; `t = 0` would give `D = 0`;
`h_x − jt = h₀(f_{j+1})` is the height of a real root. Flip guard: `b_y` and `β` are distinct positive real roots
(`β` is a nonnegative combination of other columns), `a ≥ 1`, `b = h(β)`. If `H' < 0` then `ab > H` and Lemma 2.4
gives `ab − H < b²/H`. If `b ≤ H/2` this is `< H/4`. If `b > H/2` then `k = 0` (a shift has `2h(β) ≤ H`), `β = e_x`,
`a = R`, and `R < H/b + b/H < 5/2`; `R = 2` is a pair division and `R = 1` gives `H' = H − b ≥ 0`. ∎

**Lemma 2.6 (output on valid inputs).** The returned frame is `Π` up to order.
*Proof.* Its columns are positive real roots, pairwise obtuse, a `ℤ`-basis, and generate `W(Π)`. By Deodhar–Dyer
(Dyer, J. Algebra 135 (1990), Thm 4.4; Lean: `dyer_simple_system`, proved from Kac's theorem) they form `Π`. ∎

Termination (§9) and Lemmas 2.5–2.6 give item 3. Items 1, 2, 4 hold for *every* input; nothing below uses validity.

## 3. Affine blocks and the partner search

A *block* is a set `J` of pairwise obtuse columns; `G_J` (its Gram matrix) is a symmetric integer matrix with diagonal
`2` and nonpositive off-diagonal entries. `J` is *connected* if its graph (edges where `G ≠ 0`) is; *PD*, *PSD* as
usual; *affine* if connected, PSD and singular; *indefinite* if not PSD. Write `m_{jl} = −G_{jl} ≥ 0`.

**Lemma 3.1 (sum of squares).** If `d > 0` on `J` and `G_J d = 0`, then for all `z`,
`zᵀG_Jz = Σ_{j<l} m_{jl}d_jd_l (z_j/d_j − z_l/d_l)²`. Hence `G_J` is PSD, and if `J` is connected its kernel is `ℚd`.
*Proof.* Expand, using `2d_j = Σ_l m_{jl}d_l`. ∎

**Lemma 3.2 (positive null vector).** If `J` is affine, `ker G_J = ℚd` for a unique primitive `d ∈ ℤ^J`, `d > 0`.
*Proof.* Take a nonzero integral kernel vector `v`. Since `m_{jl} ≥ 0`, `|v|ᵀG|v| ≤ vᵀGv = 0`, so `G|v| = 0` (PSD).
At a zero coordinate `j` of `|v|`, `0 = (G|v|)_j = −Σ_l m_{jl}|v_l|` forces the neighbours to vanish; by connectivity
`|v| > 0`. Two independent kernel vectors would have a nonzero combination with a zero coordinate. ∎

**Lemma 3.3 (no affine proper part of a PSD block).** If `J` is affine and `u ∉ J` is adjacent to `J`, then
`J ∪ {u}` is indefinite: `w = 2d + e_u` has `(w, w) = 4(d, e_u) + 2 ≤ −2`. Hence an affine `K` inside a connected
PSD block `C` equals `C`.

**Lemma 3.4 (what a successful search gives).** Let the search succeed and `δ = e_i + z`. Then `δ ≥ 0` is integral,
`K := supp δ` is connected and contains `i`, `(δ, δ) = 0`, `(δ, e_j) = 0` for `j ∈ K`, and `(δ, e_j) ≤ 0` for every
column `j` of height `< H`. Consequently `K` is affine with null vector `δ_K` (Lemmas 3.1–3.2).
*Proof.* Each added `e_j` has `(z, e_j) = −1 ≠ 0`, so `j ∈ supp z` or is adjacent to it; `j₀` is adjacent to `i`.
`(δ, δ) = 2 − 4 + 2 = 0`. For `j ∈ V` the radical check gives `(δ, e_j) ≤ 0`; for other `j` of height `< H`,
`j ∉ K ⊆ V` and `(δ, e_j) = Σ_c δ_c A_{cj} ≤ 0` (Lemma 1.3). Then `0 = (δ, δ) = Σ_{j∈K} δ_j(δ, e_j)` with all terms
`≤ 0`, so all vanish. ∎

*Shifts on indefinite components.* `K = supp δ` can be a proper subset of the component `C` of `i` in `V`, and `C`
can then be indefinite: e.g. `K` a triangle `Ã₂` and `C = K` plus a pendant vertex `u` with `(δ, e_u) = −1 ≤ 0`, so
the radical check passes (this occurs in the checks of §12: 63 and 12 shifts in two runs). Nothing below assumes `C`
affine at a shift: (S4) uses only Lemma 3.4, and §6 marks a chunk containing a step with indefinite `C` as kind I
(priority), whose estimate uses only `p ≥ −KR` on `C`. Only kind-II marks need `C` affine, and there `C` is PSD by the
choice of the kind.

**Lemma 3.5 (search on an affine component).** Let `C` be the connected component of `i` in the graph on `V`, and
suppose `C` is affine with primitive null vector `d`. Then the search succeeds and returns `z = d − e_i`, after
exactly `‖d‖₁ − 2` additions, and `‖d‖₁ ≤ 2(|C|+1)³ + 1 ≤ K`; in particular the cap is never reached.
*Proof.* `|C| ≥ 2` (one node is PD), so `j₀` exists and lies in `C`; all `z` stay supported in `C`, and for
`j ∈ V∖C`, `(z, e_j) = 0`. We show, without the cap, the invariant `0 ≤ z ≤ d − e_i`. It holds for `z = e_{j₀}`.
Put `w = d − z ≥ e_i`. As `d` is in the radical of `G_C`, `(w, w) = (z, z) = 2` and
`2 = −Σ_{j∈C} w_j(z, e_j)`, so some pairing is negative; by Cauchy–Schwarz for the PSD form, all `(z, e_j) ≥ −2`.
If `(z, e_j) = −2`, then `(z + e_j, z + e_j) = 0`, so `z + e_j = cd` with `c` rational, hence integral (primitive `d`),
positive; comparing the `i`-coordinates (`z_i ≤ d_i − 1`) forces `j = i` and `c = 1`: `z = d − e_i`, the loop stops
and `(z, e_i) = (d, e_i) − 2 = −2`, while `(e_i + z, e_j) = (d, e_j) = 0` on `C` and `= 0` on `V∖C`: success.
Otherwise the minimum is `−1`. A minimizer `j ≠ i` has `(w, e_j) = 1`, and `(w, e_j) ≤ 2w_j` (obtuse, `w ≥ 0`) gives
`w_j ≥ 1`, so `z + e_j ≤ d − e_i`. If `i` is the only minimizer, all other summands are `≥ 0`, so `w_i ≥ 2` and again
`z + e_i ≤ d − e_i`. The coordinate sum grows by one per addition from `1` to `‖d‖₁ − 1`.
Bound on `‖d‖₁`: the `‖d‖₁ − 1` visited vectors are norm-2 integral vectors with `0 ≤ z ≤ d − e_i` and distinct
coordinate sums. If two differ by `λd` with `λ ∈ ℚ`, then `λ ∈ ℤ` (primitivity) and `|λ|d_i ≤ d_i − 1`, so `λ = 0`.
So they are pairwise incongruent modulo `ℚd`, and there are at most `2(|C|+1)³` such vectors (the cubic count:
Lean `Affine.card_classes_le`). Hence `‖d‖₁ − 2 < 2(n+1)³ = CAP` and `‖d‖₁ ≤ K`. ∎

## 4. Large steps, runs and stretches

Let `bin(h) = ⌊log₂ h⁴⌋` for `h ≥ 1`. A successful step is **small** if it changes no slot's bin, else **large**.

**Lemma 4.1.** (a) There are at most `Σ_j bin(h_j^start) ≤ n(4⌊log₂H₀⌋ + 3) ≤ 4nZ` large steps.
(b) A small step is an unflipped reflection of the target with `a·h(β) < H/4`; all columns it uses (`x` and
`supp z`) have bin `< bin(H)`.
*Proof.* (a) Bins of slots never increase (Lemma 1.2); a large step lowers one, and `bin ≥ 0`. (b) A flip gives new
height `≤ H/2`, so bin drops by `≥ 4`; a pair division with `j ≥ 1` has `t ≤ h_x`, so `t ≤ H/2` and the new `y`-slot
height `≤ t` drops its bin. An unchanged bin gives `H'⁴ > H⁴/2`, so `H' > 0.84H`. Columns of height `< H/4` or
`≤ H/2` have `h⁴ ≤ H⁴/16 < 2^{bin(H)}`. ∎

A **run** is a maximal block of consecutive small steps; a **stretch** is a maximal block of consecutive steps of
a run with the same target.

**Lemma 4.2.** In a run, (a) the bins of the targets do not decrease; (b) a column that stops being the target is
never the target again. Hence a run has at most `n` stretches and there are at most `n(4nZ + 1) ≤ 5n²Z` stretches.
*Proof.* (a) After a small step on `y` every positive pair either existed before (taller height `≥ H`) or contains
`y` (taller height `≥ h'_y`, same bin). (b) A step choosing two columns of equal height always rejects (`R = 1`:
zero height; `R = 2`: `t = 0`; `R ≥ 3`: `x ∉ V`, ordinary, `H' = (1−R)H`, flipped height `(R−1)H > H/2`). Suppose the
target `y` of step `τ` is followed by a different target. If after step `τ` some column `c` of height `< h_y` paired
positively with `y`, then all positive pairs of taller height `≤ h_y` would contain `y` with taller height exactly
`h_y`, and the (successful) next step would target `y`. So `y` pairs `≤ 0` with all lower columns. A later small step
targeting `y` uses a pivot of bin `< bin(y)`; by (a) the columns of bin `< bin(y)` and `y` itself are unchanged in
between, a contradiction. The count follows from (a) of Lemma 4.1 and #runs `≤ #large + 1`. ∎

## 5. The fixed-column form of a stretch

Fix a stretch with target `y`; `S = {c ≠ y : bin(h_c) < bin(h_y)}`. Within the stretch:

* **(S1)** `S` and the columns in it are unchanged; they have height `< H`, so `S` is a block (Lemma 1.3) with Gram
  matrix `G` (a symmetric GCM). Write `p = ((e_y, e_c))_{c∈S}` (current pairings).
* **(S2)** `i ∈ S`, `V ⊆ S` (Lemma 4.1(b)), and `R = p_i = max_S p` (all `(c, y)`, `c ∈ S`, are candidate pairs of
  the minimal taller height). Let `C` be the component of `i` in `V`.
* **(S3)** The step replaces `e_y` by `e_y − Σ_c t_c e_c` with `t = aβ ≥ 0` supported in `S`, so `p' = p − Gt`;
  the height falls by `h·t > 0`; `1 ≤ R` and `R ≤ 2a < H/2`, so `R ≤ H₀` and the **scale** `⌊log₂ R⌋ ∈ [0, Z−1]`.
* **(S4)** Ordinary: `t = Re_i`, `a = R`. Shift: `t = a e_i + akδ` with `L > 0`, `R/2 ≤ a ≤ 3R/4` and
  `a(R − a) ≥ R²/8`. Moreover `Gδ ≤ 0` on `S` and `(Gδ)_i = 0` (Lemma 3.4), so in all cases
  `p' = p − aGe_i + u` with `u ≥ 0`, `u_i = 0`.

*Proof of (S4).* `h(β_{k+1}) = h(β_k) + g ≤ 2h(β_k)` for `k ≥ 1`, and `h(β_k) ≤ a·h(β_k) < H/4`, so `k + 1` passes
the height limit; the pairing limit fails at `k + 1`: `2(R − (k+1)L) < R`. This needs `L > 0`, and gives
`a = R − kL < R/2 + L`; also `a ≤ R − L`; the smaller of two numbers with sum `3R/2` is `≤ 3R/4`. `2a ≥ R` holds by
the choice of `k`. `(δ, e_i) = 2 − 2 = 0`. ∎

## 6. Chunks and marks

Cut each stretch into consecutive **chunks** of `4n² + 1` steps (and a shorter tail). In every full chunk choose a
**mark** `σ` with a set `J ⊆ S`:

* **Kind I.** If some step of the chunk has `C` indefinite: `σ` = the first such, `J = C_σ`.
* **Kind II.** Otherwise, if some step shifts: `σ` = the first shift, `J = C_σ`. Here `C_σ` is PSD and contains the
  affine `supp δ_σ` (Lemma 3.4), so `J = supp δ_σ` is affine (Lemma 3.3) and `δ_σ = d_J` (Lemma 3.5).
* **Kind III.** Otherwise every step is ordinary with PSD `C`. The set `F` of fired pivots is **not PD**
  (Lemma 6.1); let `J` be a non-PD component of `F` and `σ` a step of the chunk with pivot in `J` and largest `R`.

**Lemma 6.1.** If `F ⊆ S` is PD, a sequence of ordinary steps with pivots in `F` has length `≤ 4|F|² ≤ 4n²`.
*Proof.* On `F` the pairings evolve by the numbers game `p_F ↦ p_F − p_i G_Fe_i` at `p_i > 0`. For a PD symmetric
GCM the count `N(p) = #{v ∈ Φ⁺_F : pᵀv > 0}` drops by exactly one per such firing (`s_i` permutes `Φ⁺_F ∖ {e_i}` and
negates `e_i`), and `|Φ⁺_F| ≤ 4|F|²` (Lean: `LinN.card_S_le`, `LinN.play_length_sq`). ∎

The **key** of a mark is `(kind, i_σ, ⌊log₂ R_σ⌋)`; with `n` pivots and `Z` scales there are at most `3nZ` keys.
Marks lie in distinct chunks. §8 bounds the marks of one key by `M_key`; then a stretch has at most `3nZ·M_key` full
chunks, i.e. at most `(4n²+1)(3nZ·M_key + 1)` steps.

## 7. Interval estimates

Fix a key `(κ, i, s)` with marks `σ_1 < … < σ_m` (`m ≥ 2`) in one stretch; `r = 2^s`, so `r ≤ R_{σ_l} < 2r`. Let
`J = J_{σ_1}`. The interval `I` runs from `s₀ = σ_1` (kinds I, II) or from the end of the chunk of `σ_1` (kind III) up
to, not including, `σ_m`. Let `p₀`, `p_*` be the pairings at `s₀` and at `σ_m`, `R_* = R_{σ_m}`, `H_*` the target
height at `σ_m`. For the steps `τ ∈ I` define on `J`

`T = Σ_{τ∈I, i_τ∈J} a_τ e_{i_τ} ≥ 0`, `P = Σ_{τ∈I, i_τ∈J} a_τ(R_τ − a_τ) ≥ 0`, `F = TᵀG_JT`, `q = p_{*,J} + G_JT`.

**Endpoint facts.** (E0) `q ≥ p_{0,J}`: by (S4), on `J` every step adds `−a_τG_{J,i_τ} + u_{τ,J}`, which is `≥ 0` when
`i_τ ∉ J` and `−a_τG_Je_{i_τ} + (≥ 0)` when `i_τ ∈ J`. (E1) `p_* ≤ R_* < 2r` on `S` (S2). (E2) Kinds I, II:
`J = C_{σ_1} ⊆ V`, so `p₀ ≥ −KR_{σ_1} > −2Kr` on `J`. (E3) Kind III: each `j ∈ J` fired in the chunk; its last
firing left `p_j = −R_j > −2r` and later firings in the chunk at other labels only raise `p_j`; so `p₀ > −2r` on `J`.
(E4) Every `σ_l` in `I` (all `l < m` for kinds I, II; `2 ≤ l < m` for kind III) has pivot `i ∈ J` and contributes
`a ≥ r/2` to `T_i` (`a = R ≥ r` for kind III), and for kind II `a(R − a) ≥ r²/8` to `P` (S4).

**Lemma 7.1 (path estimate).** Let `J` be connected and indefinite, `T ≥ 0` on `J` and `G_JT ≥ −b𝟙` (`b ≥ 0`). Then
`max_J T ≤ P_n b` with `P_n = 2310n + n²`.
*Proof.* The pattern lemma (Lean `UGPattern.pattern_lemma`) gives `∅ ≠ K' ⊆ J`, `|K'| ≤ 10`, integers `1 ≤ v ≤ 231` on
`K'` with `Σ_{k∈K'} v_kG_{kl} ≤ −1` for `l ∈ K'`. Then `−2310b ≤ Σ_{k∈K'} v_k(G_JT)_k = Σ_{l∈J} T_l Σ_k v_kG_{kl} ≤
−Σ_{l∈K'} T_l`, so some `u ∈ K'` has `T_u ≤ 2310b`. Along a simple path `u = π_0, …, π_μ` in `J`
(`μ ≤ |J| − 1`), `(G_JT)_{π_ν} ≥ −b` gives `T_{π_{ν+1}} ≤ 2T_{π_ν} − T_{π_{ν−1}} + b` (with `T_{π_{−1}} := 0`), so the
differences grow by at most `b` per edge and `T_{π_μ} ≤ (μ+1)T_u + bμ(μ+1)/2 ≤ P_n b`. ∎

**Lemma 7.2 (quadratic inequality).** `F + 2P ≤ 2qᵀT`.
*Proof.* Process `I` in order with partial sums `T'` and partial gains: before a step `τ` with pivot `j ∈ J`,
`p_{τ,J} = q' − G_JT'` with `q' ≤ q` (E0's increments are nonnegative). As `p_{τ,j} = R_τ`,
`F(T' + a e_j) − F(T') = 2a(G_JT')_j + 2a² = 2a(q'_j − R_τ) + 2a² ≤ 2aq_j − 2a(R_τ − a)`. Sum. ∎

**Lemma 7.3 (affine blocks).** Let `J` be affine with primitive null vector `d`, `D = ‖d‖₁`, `c = min_j T_j/d_j`,
`L_* = −dᵀp_{*,J}`, `Q = Σ_j d_j[q_j]_+`. Then (a) `F/2 + 2P + 2cL_* ≤ 2nQ²`, (b) `T_i ≤ cd_i + d_i√(nF)`.
*Proof.* `z = T − cd ≥ 0` has a zero coordinate and `F = zᵀG_Jz`. By Lemma 3.1 along a path from that zero,
`z_l/d_l ≤ √((|J|−1)F)` (each edge has `m d d ≥ 1`; Cauchy–Schwarz), giving (b). `dᵀq = dᵀp_* = −L_*` since
`dᵀG_J = 0`, so by Lemma 7.2 `F + 2P ≤ −2cL_* + 2qᵀz ≤ −2cL_* + 2Q√(nF) ≤ −2cL_* + F/2 + 2nQ²`. ∎

## 8. Marks per key

Let `g = h(Σ_{j∈J} d_jb_j)` (`J` affine). Over `I` the target loses `< 0.19H_*` (start and end in one bin:
`H_start < 2^{1/4}H_*`), and at least `h_J·T ≥ cg` (each step's subtraction dominates its pivot part). Hence:

* **(G)** if `g ≥ H_*/4` then `c < 1`.
* **(L)** if `g < H_*/4` then `L_* > R_*/2` *unless* `C_{σ_m} = J` and `σ_m` is a shift with `δ = d`, in which case
  `L_* > 0` (S4). Proof: if `L_* ≤ R_*/2`, then for `j ∈ J`, `d_jp_{*,j} = −L_* − Σ_{l≠j} d_lp_{*,l} ≥ −(D − ½)R_*`, so
  `p_{*,j} ≥ −KR_*` (Lemma 3.5: `D ≤ K`), and `2h_j ≤ 2g < H_*`: `J ⊆ V` at `σ_m`, so `J ⊆ C_{σ_m}`. In kinds II and III
  `C_{σ_m}` is PSD, so `C_{σ_m} = J` (Lemma 3.3), the search returns `d − e_i` (Lemma 3.5) and `k ≥ 1` passes both
  limits (`2(h_i + g) < H_*` as `h_i < H_*/4`; `2(R_* − L_*) ≥ R_*`): `σ_m` is a shift with `δ = d`.

Bounds on the endpoint data for affine `J`: with `N₀ = Σ_j d_j[−p_{0,j}]_+`, (E3) gives `N₀ ≤ 2rD` (kind III); for
kind II, `σ_1` is a shift with `δ = d` and `L₀ = −dᵀp₀ ≤ R_{σ_1}/2 < r` (from `k ≥ 1`), so
`N₀ = Σ_j d_j[p_{0,j}]_+ + L₀ ≤ 2rD + r`. By (E0), (E1): `Q ≤ dᵀq + N₀ = dᵀp_* + N₀ ≤ 5rD`, and
`−2rD < L_* ≤ N₀ ≤ 3rD`.

**Kind I** (`J` indefinite). `G_JT = q − p_* ≥ p₀ − p_* > −(2K+2)r` (E0–E2). Lemma 7.1: `T_i ≤ P_n(2K+2)r`; by (E4)
`(m−1)r/2 ≤ T_i`, so `m ≤ 1 + 4P_n(K+1)`.

**Kind III, `J` indefinite.** As above with `b = 4r` (E3): `(m−2)r ≤ T_i ≤ 4P_nr`, `m ≤ 2 + 4P_n`.

**Kind II** (`J` affine). Lemma 7.3(a): if `g ≥ H_*/4`, (G) and `|L_*| ≤ 3rD` give `F/2 + 2P ≤ 50nD²r² + 6rD`; if
`g < H_*/4`, (L) gives `L_* > 0` and `F/2 + 2P ≤ 50nD²r²`. So `P ≤ 28nD²r²` and, by (E4), `(m−1)r²/8 ≤ P`:
`m ≤ 1 + 224nD²`.

**Kind III, `J` affine.** As for kind II, `F ≤ 112nD²r²`. If `g ≥ H_*/4`, `c < 1`. If `g < H_*/4`, `σ_m` is ordinary,
so (L) gives `L_* > R_*/2 ≥ r/2` and `c < 2nQ²/r ≤ 50nD²r`. By Lemma 7.3(b),
`T_i ≤ 50nD³r + D√(112)nDr ≤ 61nD³r`, and `(m−2)r ≤ T_i`: `m ≤ 2 + 61nD³`.

Since `D ≤ K` (Lemma 3.5), `K ≥ 17` and `K ≥ 2n³`, all four are `≤ M_key := 2 + 61nK³`.

## 9. The update bound

By Lemmas 4.1–4.2 and §§6–8, with `Z = ⌊log₂H₀⌋ + 1`:

`N ≤ 4nZ + 5n²Z · (4n²+1)(3nZ·(2 + 61nK³) + 1) ≤ 4651 n⁶K³Z² ≤ 125577 n⁶(n+1)⁹Z²`,

using `4n² + 1 ≤ 5n²`, `3nZ(2 + 61nK³) + 1 ≤ 186n²K³Z` and `K ≤ 3(n+1)³`. The argument applies to every finite
prefix of a run of the loop, so it proves termination; every iteration either returns, rejects, or performs a
successful update.

## 10. Bit sizes and arithmetic cost

Let `|E|` be the largest absolute entry. A reflection changes only row and column `y`:
`E'_{yc} = ±(E_{yc} − aΣ_{c'}β_{c'}E_{c'c})`, `E'_{yy} = 1`, and on accepted steps `a‖β‖₁ ≤ a·h(β) ≤ 3H/2` (flip
guard; heights `≥ 1`), so `|E'| ≤ (1 + 3H₀/2)|E|`. A pair division uses columns with `ℓ₁`-norms `≤ 2j + 3 ≤ 2H₀ + 3`,
so `|E'| ≤ (2H₀+3)²|E|`. Hence after `N` updates `|E| ≤ s(25H₀²)^N`. Heights stay in `[1, H₀]`. Within a step: `z` has
coordinate sum `≤ CAP + 1`, `|(z, e_j)| ≤ 2(CAP+1)|E|`, `k ≤ H₀`, `|a|, |L| ≤ 2(H₀+1)(CAP+2)|E|`. All are polynomial in
`n`, `log s` and `Z`, including in a final rejected step. Operations per update: pair choice `O(n²)`, eligibility
`O(n)`, search `≤ CAP` additions of `O(n)` each (maintain `Az`), radical check and `k` `O(n)`, update `O(n²)`:
`O(n⁴)` integer operations.

## 11. Remarks, comparison with the notes, and what was repaired

* **Classification.** If one uses the classification of affine Dynkin diagrams (marks `≤ 6`, `‖d‖₁ ≤ 2|J| + 30`),
  takes `K = CAP = 2n + 30`, and keeps `d_i ≤ 6` in Lemma 7.3(b), §8 gives `M_key = O(n³)` and the bound `O(n⁸Z²)` of
  the notes. Without the classification (as here, and as in a Lean proof reusing `card_classes_le`,
  `pattern_lemma`, `play_length_sq`), the exponent is 15.
* **GRAM** (kernel test). Its count is the argument of §§4–9; I found it correct modulo (i) marks `≤ 6` and the
  “graph fact” (classification, only sketched in STATELESS), (ii) the precise run/stretch argument (Lemma 4.2; the
  equal-height case must be shown to reject). SDESC needs no kernel computation.
* **PARTNER / ONE-WAY** (unvalidated partners). A partner `z` with `(x, z) = −2` need not make `x + z` radical (the
  notes' examples), so the step is not of the form `p' = p − aGe_i + u, u ≥ 0`; PARTNER repairs the count by crossing
  estimates that need a uniform coefficient bound (6 with a cap; 231 by ONE-WAY's tripod argument). I checked the
  crossing estimate and found no error, but it is the most delicate part, and the radical check (one extra pass over
  `V`) removes it. With the check, ONE-WAY's affine invariant (Lemma 3.5) is exactly what is needed.
* **LAZY** (cache, `O(n⁷Z²)`): stateful and longer; not used. Not checked.
* **No false statements** were found in the six notes; the gaps are the classification dependence, the unproved
  uniform bound needed only for the uncapped search, and the bit-size remark "multipliers `≤ 2H₀` by the
  discriminant", which on arbitrary inputs must come from the flip guard (`a·h(β) ≤ 3H/2`), as in §10.
* **Out of scope here:** the integer beacon `h₀` and the decider (LOCAL §6). The theorem is about the descent only.

## 12. Numerical checks

`sdesc_check.py` implements §0.2 in exact integer arithmetic and, on every run, checks: Lemma 4.1(a) and 4.2 (large
steps, runs, stretches), (S1)–(S4) at every stretch step (including `p' = p − Gt`, `t ≥ 0`, shifts with `L > 0`,
`R/2 ≤ a ≤ 3R/4`, `Gδ ≤ 0` on `S`), Lemma 6.1 on every ordinary chunk, the per-kind mark bounds of §8, the interval
quantities of §7–8 for all shift groups with equal pivot, scale and affine component (with chunks of size one:
(E0), Lemma 7.2, Lemma 7.3(a), `Q ≤ 5rD`, `L_* > 0`, `P ≤ 28nD²r²`), the global bound, that outputs are obtuse with
`E = M_totᵀVM_tot`, and that valid inputs are never rejected and return the simple system. Families, ranks 3–8:
random signed Hurwitz frames of acyclic models (finite, affine and wild blocks), long affine strings (`Ã_m` cycles,
Kronecker, `D̃₄`; `q` up to `2¹⁴⁰`, so `H₀` up to about `2²⁸⁰`) followed by Hurwitz moves, and random unitriangular
inputs with random heights (arbitrary trials). Results are recorded in the SDESC journal.

Runs `sdesc_check.py 60 11` and `60 12` (2160 runs, 58833 updates, 49683 shifts, 75 shifts with indefinite `C`,
11557 kind-II intervals): all checks pass. Observed counts are far below the proven bound: on the long affine
strings (`H₀` up to `2²⁸⁸`) the largest ratio updates/`Z` is `0.4, 0.9, 1.4, 3.2, 5.8, 5.8` for `n = 3..8` (e.g.
`1660` updates at `n = 7`, `Z = 288`, against `N(7, H₀) ≈ 3.9·10²²`; overall max updates/`N` is `1.3·10⁻¹³`). The
proven bound is a worst-case bound with crude constants (the classification-free `K = 2(n+1)³ + 1` alone contributes
`K³ ≈ 8n⁹`); the data look like `O(nZ)` updates.
