# M11: the descent lemma (research spike, paper only)

Author: M11 agent, 2026-11-19. Journal: `M11-journal.md`. Scripts: `m11/` (see §6).
Conventions are those of `BLUEPRINT.md` §1, §2.4 and §4.2 throughout.

## 1. Verdict

* **The blueprint's descent lemma is proved**, in a stronger form and with an explicit choice of
  the mutation (Theorem 1 below). Let `V` be a noncrossing family whose classes are real roots and
  which is not signed-simple. Let `k` be a term of minimal total dimension among the terms that have
  a nonzero `Hom` to, or from, a term of the opposite sign. Then `ncMut V k` makes **every** class
  weakly smaller in absolute value, coordinate by coordinate, and at least one strictly smaller.
  In particular `size (ncMut V k) < size V`, so `NCConnected` follows by induction on `size`.
* The proof uses only material already planned for M1–M6:
  * Euler form (M1);
  * right exactness of `Ext¹` (M2);
  * Happel–Ringel "mono or epi" and [ST, L 4.1] (M3);
  * the mutation specs `lmutD_spec` / `rmutD_spec` (M4);
  * noncrossing mutation and its class formula (M6);
  * linear independence of the classes (M5);
  * plus a short root-combinatorics lemma (the *chain lemma*, §3.3). It needs only
    `realRoot_nonneg_or_nonpos` / `reflSimple_nonneg_of_ne`, which are already in `ST/Prelim.lean`.
* It needs the extra hypothesis "all classes of `V` are real roots". That is harmless: the family
  that M9 builds has classes `v`, which are real roots by condition (1), and `ncMut` preserves the
  property because classes change by reflections.
* It does **not** use [ST, Thm 1.4] "if", [ST, Cor 6.2], Kac/Schofield, Hubery, BRT2, perpendicular
  categories or uniqueness of mutation (P 4.13). Fallback F1–F5 is no longer needed.
* Variants (consequences, also checked numerically). For every `λ ∈ ℝⁿ` with all `λ_i > 0`,
  `f_λ(V) = Σ_a |⟨λ, c_a⟩|` strictly decreases at the same `k`; `λ = (1,…,1)` gives `size`. The
  vector of row sums `Σ_a |c_a|` decreases componentwise. Neither statement is needed for the plan.
* Not proved and not needed: that the classes of an arbitrary noncrossing family are real roots
  (that would be Kac/Schofield).

## 2. Setting and notation

* `Q` is the acyclic quiver of `B0`: upper labelled, `b⁰_ij` arrows `i → j` for `i < j`. `k` is any
  field, and `rep(Q)` is the concrete category of §4.2.
* For modules: `hom(X,Y) = homDim X Y` and `ext(X,Y) = extDim1 X Y`. Exceptional means `hom(X,X) = 1`
  and `ext(X,X) = 0`.
* `χ(x,y) = xᵀ U y = bil (companion B0) x y`, with `U = companion B0`. M1's `euler` says
  `hom(X,Y) − ext(X,Y) = χ(dim X, dim Y)`. The symmetric form is
  `(x,y) = χ(x,y) + χ(y,x) = bil (cartan B0) x y`. For a vector `v` with `(v,v) = 2`,
  `s_v w = reflMat (cartan B0) v *ᵥ w = w − (v,w) v`.
* Vectors are compared coordinatewise (`x ≤ y`). `|x|` is the vector of absolute values and
  `‖x‖ = Σ_i |x_i|`. For dimension vectors, `‖x‖` is the total dimension.

**Noncrossing families.** `V : Fin n → SRep`, `IsNoncrossing V` (§4.2). Each term is `V_a = (X_a, 0)`
(*positive*) or `V_a = (X_a, −1)` (*negative*). We write `d_a = dimv X_a ≥ 0` and
`c_a = cls V_a = ±d_a`. Unwinding `IsNoncrossing` with `SRep.ext` gives, for distinct terms:

* (NC1) `hom(X, X') = 0` for two positive terms `X, X'`;
* (NC2) `hom(N, N') = 0` for two negative terms `N[−1], N'[−1]`;
* (NC3) `hom(N, X) = 0` and `ext(N, X) = 0` for every negative `N[−1]` and positive `X`;
* (EX) the underlying modules, in some order `τ`, form an exceptional sequence (`IsExcSeq`; shifts
  play no role there);
* (LI) the classes `c_1, …, c_n` are linearly independent. In the order `τ` the Gram matrix
  `(χ(d_τa, d_τb))` is upper unitriangular (M5 `gram_unitri`), so `det(colMat d) = ±1` (Appendix A
  argument). In particular two distinct terms never have equal or opposite classes, and
  `2c_j + h c_k ≠ 0` for `j ≠ k` and any integer `h`.

**Mutation sets.** `J(k) = passSet V k` (M6), computed with `SRep.ext`:

| `V_k` | same-sign `j ∈ J(k)` iff | opposite-sign `j ∈ J(k)` iff |
|---|---|---|
| `(X, 0)` | `V_j = (Y,0)`, `ext(X, Y) ≠ 0` | `V_j = (N,−1)`, `hom(X, N) ≠ 0` |
| `(N, −1)` | `V_j = (M,−1)`, `ext(M, N) ≠ 0` | `V_j = (X,0)`, `hom(X, N) ≠ 0` |

So the opposite-sign part of `J` is symmetric. Call `(X, N)` a **Hom-pair** if `X` is a positive
term, `N[−1]` a negative term and `hom(X, N) ≠ 0`. Let

`H = { k : J(k) contains a term of the opposite sign } = { terms occurring in some Hom-pair }`.

**Hom-pair facts (Lemma 0).** Let `(X, N)` be a Hom-pair, `h = hom(X, N) ≥ 1`, `x = dim X`,
`n = dim N`. Then:

* `ext(X, N) = 0`, by [ST, L 4.1] (M3 `hom_eq_zero_or_ext_eq_zero`). Its hypothesis
  `hom(N,X) = ext(N,X) = 0` is (NC3).
* Hence `χ(x, n) = h`, `χ(n, x) = 0` and `(x, n) = h`.
* `x ≠ n` by (LI).

**Classes after mutation (M4, M6).**

* For positive `V_k = (X,0)` and `j = (N,−1) ∈ J(k)`: `(ncMut V k)_j = lmutD V_k V_j`, with class
  `s_x(−n) = hx − n`.
* For negative `V_k = (N,−1)` and `j = (X,0) ∈ J(k)`: `(ncMut V k)_j = rmutD V_j V_k`, with class
  `s_{−n}(x) = x − hn`.
* In both cases `(ncMut V k)_k = (X_k, other shift)`, whose class is `−c_k`. Terms
  `j ∉ J(k) ∪ {k}` are unchanged.

**HR.** M3 `mono_or_epi`: if `hom(A,A) = hom(B,B) = 1` and `ext(B, A) = 0`, every nonzero
`f : A → B` is injective at every vertex or surjective at every vertex. Then `dim A ≤ dim B` or
`dim B ≤ dim A` respectively.

**Right exactness (M2).** Take `0 → A → B → C → 0`. Then `ext(A, Y) ≤ ext(B, Y)` and
`ext(M, C) ≤ ext(M, B)`. These are `IsTri.ext_right` / `IsTri.ext_left` at degree 1, since degree-2
terms vanish.

## 3. The proof

### 3.1 Statement

**Theorem 1 (descent).** Let `V` be noncrossing with `IsRealRoot (cartan B0) c_a` for all `a`, and
not signed-simple. Then `H ≠ ∅`. Let `k ∈ H` have `‖d_k‖` minimal among the elements of `H`. Then:

1. every `j ∈ J(k)` has the sign opposite to `V_k`;
2. `|cls (ncMut V k)_j| ≤ |c_j|` for every `j`, with `≠` for every `j ∈ J(k)`, and `J(k) ≠ ∅`.

Hence `size (ncMut V k) < size V`, where `size V = Σ_a ‖c_a‖` is the blueprint's `size`.

**Corollary 2 (connectivity).** Every noncrossing `V` with real-root classes satisfies
`∃ is, IsSignedSimple (is.foldl ncMut V)`.

*Proof of Corollary 2.* Strong induction on `size V ∈ ℕ`.
* If `V` is signed-simple, take `is = []`.
* Otherwise take `k` from Theorem 1. Then `V' = ncMut V k` is noncrossing (M6). Its classes are
  real roots. Mutation replaces `c_j` by `s_{c_k} c_j` for `j ∈ J(k)` (M4), negates `c_k`, and leaves
  every other class unchanged. Real roots are closed under `s_β` for a real root `β`
  (`IsRealRoot.reflMat_isW`, `IsW.isRealRoot`) and under negation (`IsRealRoot.neg`). Also
  `size V' < size V`.
* Take `is = k :: is'`, where `is'` comes from the induction hypothesis. ∎

Theorem 1 follows from Lemmas 2, 5 and 6 below (§3.6).

### 3.2 Lemma 2 (a minimal element of `H` has no same-sign partner)

**Lemma 2.** If `k ∈ H` minimizes `‖d_k‖` over `H`, then `J(k)` has no index of the same sign as
`V_k`.

*Proof.* Case `V_k = (X,0)`.
* Suppose `V_j = (Y,0)` with `ext(X,Y) ≠ 0`. Since `k ∈ H`, there is a Hom-pair `(X, N)`. Pick
  `0 ≠ f : X → N`. HR applies (`ext(N, X) = 0` by NC3).
* If `f` is mono, apply right exactness to `0 → X → N → coker f → 0`: `ext(X,Y) ≤ ext(N,Y)`. So
  `ext(N, Y) ≠ 0`, contradicting (NC3).
* So `f` is epi and `n ≤ x`. Here `n ≠ x` (Lemma 0), so `‖n‖ < ‖x‖`. But `N[−1]` is in `H`, which
  contradicts the minimality of `k`.

Case `V_k = (N,−1)`.
* Suppose `V_j = (M,−1)` with `ext(M,N) ≠ 0`. Take a Hom-pair `(X, N)` and `0 ≠ g : X → N`.
* If `g` is epi, right exactness on `0 → ker g → X → N → 0` gives `ext(M,N) ≤ ext(M,X)`. So
  `ext(M, X) ≠ 0`, contradicting (NC3).
* So `g` is mono, `x ≤ n` and `x ≠ n`. The term `X` is in `H` and smaller, a contradiction. ∎

(Only HR, right exactness and the noncrossing conditions are used.)

### 3.3 Lemma 3 (chain lemma, root combinatorics only)

Write `S = cartan B0`, `e_i = simple i`, `ht(y) = Σ_i y_i`.

**Lemma 3.** Let `h ≥ 3` be an integer and `y : ℤ → ℤⁿ` a sequence such that:
* `y_{m+1} + y_{m−1} = h y_m` for all `m`;
* `y_0`, `y_1` are real roots with `(y_0, y_1) = h`;
* `y_m ≥ 0` for all `m`.

Then we have a contradiction: no such sequence exists.

*Proof.*

*(a) Every `y_m` is a real root, and `(y_m, y_{m+1}) = h` for all `m`.*
* Upwards: suppose `(y_{m−1}, y_m) = h` and both are real roots. Then
  `s_{y_m}(y_{m−1}) = y_{m−1} − h y_m = −y_{m+1}`, so `y_{m+1}` is a real root. Moreover
  `(y_m, y_{m+1}) = h·(y_m,y_m) − (y_m,y_{m−1}) = 2h − h = h`, using `(y_m, y_m) = 2`
  (`IsRealRoot.bil_self`).
* Downwards in the same way, with `y_{m−1} = −s_{y_m}(y_{m+1})`.

*(b) No `y_m` is a simple root.*
* Suppose `y_m = e_i`. Then `y_{m+1} + y_{m−1} = h e_i` with both summands `≥ 0`, so both are
  supported on `{i}`.
* A real root `c e_i` satisfies `2c² = 2`. Being `≥ 0`, it is `e_i`. So `y_{m+1} = e_i = y_m`.
* Then `(y_m, y_{m+1}) = 2 ≠ h`, contradicting (a).

*(c) Descent on `ht(y_0)`.* We use strong induction on `ht(y_0)`. This is a positive integer:
`y_0 ≥ 0` and `y_0 ≠ 0`.
* Since `2 = (y_0, y_0) = Σ_i (y_0)_i (e_i, y_0)` and every `(y_0)_i ≥ 0`, there is an `i` with
  `(e_i, y_0) ≥ 1`.
* Put `z_m = s_{e_i} y_m`. Then `z` satisfies the recurrence (linearity), `z_0` and `z_1` are real
  roots, and `(z_0, z_1) = h` (`s_{e_i}` is an isometry).
* Each `z_m ≥ 0`. Indeed `y_m ≥ 0` is a real root and `y_m ≠ e_i` by (b), so `reflSimple_nonneg_of_ne`
  applies.
* `ht(z_0) = ht(y_0) − (e_i, y_0) < ht(y_0)`, which contradicts the induction hypothesis. ∎

**Lemma 4 (no local minimum).** Let `x, n` be real roots with `x, n ≥ 0`, `x ≠ n` and
`(x, n) = h ≥ 1`. Then it is impossible that both `x ≤ n` and `x ≤ hx − n`.

*Proof.* Assume both.
* `h = 1`: then `x ≤ x − n` forces `n ≤ 0`. With `n ≥ 0` that gives `n = 0`, but real roots are
  nonzero.
* `h = 2`: `n − x ≥ 0` and `(2x − n) − x = x − n ≥ 0`, so `n = x`, which is excluded.
* `h ≥ 3`: define `y_0 = x`, `y_1 = n` and extend both ways by `y_{m+1} = h y_m − y_{m−1}`. Then
  `y_{−1} = hx − n`.
  * For `m ≥ 0`: `y_{m+1} − y_m = (h−2) y_m + (y_m − y_{m−1}) ≥ 0`, by induction from
    `y_1 − y_0 = n − x ≥ 0` and `y_0 ≥ 0`. So `y_m ≥ y_0 ≥ 0`.
  * Symmetrically for `m ≤ 0`, starting from `y_{−1} − y_0 = hx − n − x ≥ 0`.
  * So all `y_m ≥ 0`, which contradicts Lemma 3. ∎

### 3.4 Lemma 5 (the minimal element of `H` shrinks every partner)

**Lemma 5.** Let `V` have real-root classes. Let `k ∈ H` minimize `‖d_k‖` over `H`, and let
`j ∈ J(k)` have the sign opposite to `V_k`. Then `|cls (ncMut V k)_j| ≤ |c_j|`.

*Proof.* **Case `V_k = (X,0)`, `V_j = (N,−1)`, `h = hom(X,N)`.**

1. *`x ≤ n`.* Take `0 ≠ f : X → N`. It is mono or epi by HR. If it were epi, then `n ≤ x` with
   `n ≠ x`, so `‖n‖ < ‖x‖`. But `j ∈ H`, which contradicts minimality. So `f` is mono and
   `x ≤ n`.
2. Let `L = (ncMut V k)_j = lmutD V_k V_j`, with `cls L = hx − n`. A class is `±dimv`, hence
   sign-coherent.
   * If `hx − n ≤ 0`: then `|cls L| = n − hx ≤ n = |c_j|`. Done.
   * Otherwise `cls L ≥ 0`, and it is nonzero by (LI). So the shift of `L` is even and
     `K := L.X` has `dim K = hx − n =: κ`.
   * `lmutD_spec` gives `IsExc K` and `∀ r, V_k.ext L r = 0`. In particular `ext(X, K) = 0`.
3. `χ(κ, x) = h χ(x,x) − χ(n,x) = h > 0` (Lemma 0), so `hom(K, X) ≥ h` by `euler`. Take
   `0 ≠ g : K → X`; HR applies since `ext(X, K) = 0`.
   * If `g` is mono: `κ ≤ x ≤ n`, so `|cls L| = κ ≤ n`. Done.
   * If `g` is epi: `x ≤ κ = hx − n`, and also `x ≤ n` by step 1. Here `x = c_k` and `n = −c_j`
     are real roots, `≥ 0`, distinct, with `(x,n) = h`. This contradicts Lemma 4.

**Case `V_k = (N,−1)`, `V_j = (X,0)`, `h = hom(X,N)`.** This is the dual argument.

1. *`n ≤ x`.* A mono `X ↪ N` would make `X ∈ H` strictly smaller. So the map is epi.
2. Let `R = (ncMut V k)_j = rmutD V_j V_k`, with `cls R = x − hn`.
   * If `x − hn ≥ 0`: `|cls R| = x − hn ≤ x`. Done.
   * Otherwise the shift of `R` is odd and `C := R.X` has `dim C = hn − x =: γ`.
   * `rmutD_spec` gives `IsExc C` and `∀ r, R.ext V_k r = 0`, in particular `ext(C, N) = 0`.
3. `χ(n, γ) = h − χ(n,x) = h > 0`, so there is a nonzero `g : N → C`. HR applies since
   `ext(C,N) = 0`.
   * If `g` is epi: `γ ≤ n ≤ x`. Done.
   * If `g` is mono: `n ≤ γ = hn − x` and `n ≤ x`. This contradicts Lemma 4 applied to the pair
     `(n, x)`. ∎

### 3.5 Lemma 6 (no Hom-pairs means signed-simple)

**Lemma 6 (linear algebra).** Let `U ∈ ℤ^{n×n}` be upper unitriangular. Let `D ∈ ℤ^{n×n}` have
nonnegative entries, and suppose `G = Dᵀ U D` is upper unitriangular with `G_ab ≤ 0` for `a < b`.
Then every column of `D` is a standard unit vector.

*Proof.* Induction on `n`; the case `n = 0` is trivial. Let `v = n − 1` and write `d_b` for the
columns of `D`.

1. *Setup.* `det G = det U = 1`, so `det D = ±1`. Put `α = D⁻¹ e_v ∈ ℚⁿ`.
2. *`α ≥ 0`.* The last row of `U` is `e_vᵀ`, so `αᵀG = e_vᵀ U D = ((d_b)_v)_b ≥ 0`. Since `G` is
   unitriangular, `α_b = (d_b)_v − Σ_{a<b} α_a G_ab`, and induction on `b` gives `α_b ≥ 0`
   (each `G_ab ≤ 0`).
3. *Some column is `e_v`.* From `e_v = Σ_b α_b d_b`, every `d_b` with `α_b > 0` vanishes outside
   `v`, and some `α_{b₀} > 0`. So `d_{b₀} = c e_v` with `c ≥ 1`, and `1 = G_{b₀b₀} = c²`, so
   `d_{b₀} = e_v`.
4. *The other columns vanish at `v`.* For `b ≠ b₀`, `G_{b₀ b} = e_vᵀ U d_b = (d_b)_v ≥ 0`.
   * If `b₀ < b`, then `G_{b₀b} ≤ 0`.
   * If `b < b₀`, then `G_{b₀b} = 0`.

   So `(d_b)_v = 0` in both cases.
5. *Induction step.* Delete row and column `v` of `U`, row `v` and column `b₀` of `D`, and row and
   column `b₀` of `G`. The identity `G' = D'ᵀ U' D'` still holds, because the remaining `d_b`
   vanish at `v`. All hypotheses are preserved, so the induction applies. ∎

*Application.* Suppose `H = ∅`. Order the terms by `τ` from (EX) and let `D = colMat (d ∘ τ)`.
* `G_ab = χ(d_τa, d_τb)`.
* For `a > b` it is `0`, by (EX).
* For `a < b` it is `−ext ≤ 0`, because all `hom` between distinct terms vanish: (NC1)–(NC3) plus
  `H = ∅`.
* The diagonal entries are `1`.

By Lemma 6 every `d_a` is some `e_i`, so `c_a = ±e_i`. That is, `V` is signed-simple. In Lean it may
be easier to induct on an initial segment `{v < r}` of vertices inside a fixed `Fin n`. This works
because `v = r − 1` has no arrows into the segment: arrows only go upwards. Then no reindexing of
`B0` is needed.

### 3.6 Proof of Theorem 1

* `V` is not signed-simple, so `H ≠ ∅` by Lemma 6. Choose `k ∈ H` of minimal total dimension.
  Then `J(k) ≠ ∅`.
* Part 1 is Lemma 2. Given part 1, Lemma 5 covers every `j ∈ J(k)`.
* For `j = k` the class only changes sign. For `j ∉ J(k) ∪ {k}` the class is unchanged.
* *Strictness.* For `j ∈ J(k)`, the new class is `c_j + h c_k` with `h ≥ 1`. Equal absolute values
  of two sign-coherent vectors would force `c_j + h c_k = ±c_j`, which is impossible by (LI).
* So `size` drops strictly. ∎

### 3.7 A worked example

Take rank 4 with
`B0 = [[0,2,0,1],[−2,0,0,1],[0,0,0,1],[−1,−1,−1,0]]` (vertices 0..3) and the seed with
`C = [[3,−2,0,0],[2,−1,0,0],[0,0,1,0],[0,0,0,−1]]`.

* The terms are `X = (3,2,0,0)` (positive), `N[−1]` with `N = (2,1,0,0)`, `S_2` (positive) and
  `S_3[−1]`. The only Hom-pair is `(X, N)`, with `h = 2`, so `H = {X, N}`.
* The minimal element is `N` (dimension 3 against 5).
* Mutating at `N` replaces `X` by `R = cocone(X → N²)`. Here `X ↪ N²` is mono with cokernel `S_0`,
  so `R = S_0[−1]`, with class `(−1,0,0,0)` and `|cls R| ≤ |c_X|`.
* This is a "mono at a negative term" case. The obvious Euclid-style rule (mono at positive terms,
  epi at negative terms) would miss it; the minimality rule handles it.

## 4. Why earlier attempts failed, and what the numerics say

* Averaging fails, as the blueprint observed, because usually only one or two neighbours descend.
* Position rules fail (last positive, first negative, …): the right index depends on sizes.
* "Minimal size among all `k` with `J(k) ≠ ∅`" also fails (10.7k of 15.9k seeds). The minimum must be
  taken over `H`, the terms that have an opposite-sign partner.

Numerics (exact integers; seeds are c-vector families, which by [ST] "only if" are noncrossing):

| check | seeds | failures |
|---|---|---|
| rule of Thm 1 (min over `H` is termwise descending), random walks: ranks ≤ 8, weights ≤ 7, depth ≤ 80 (`verify_rand.py`, three runs) | 81,078 | 0 |
| same, exhaustive BFS to depth 7 on 12 quivers of rank 3–5, weights ≤ 4 (`verify_bfs.py`) | 55,958 | 0 |
| intermediate claims of Lemmas 0, 2, 5, 6 (comparability, `n ≤ x` under `Ext`, no local minimum, `H ≠ ∅`) (`verify1.py`) | 60,091 | 0 |
| chain lemma on random positive real-root pairs with `(x,n) ≥ 3` (`chain_test.py`) | 138,800 pairs | 0 |
| `f_λ` descent for random `λ > 0` (`test_lambda.py`) | 23,794 | 0 |
| componentwise / termwise descent (`test_vec.py`, `test_term.py`) | ~73k | 0 |

These are evidence that no step was mis-stated. The justification is the proof in §3.

## 5. Consequences for the plan

**Recommended route.** Descent (M12) instead of the fallback. F1–F5, Hubery's Thm 19, BRT2 Thm 6.9,
`μ_rev` and P 4.13 all drop out. The project total stays at the blueprint's descent estimate,
**≈ 13–20k lines**, and is no longer conditional on M11.

**M12 split** (both parts are pure consequences of planned interfaces):

* **M12a `ST/Chain.lean`** (root combinatorics; ≈ 300–500 lines). It depends only on `ST/Prelim`
  and can be done any time, even before M2:
  ```lean
  theorem no_nonneg_chain (hskew : IsSkew B0) {h : ℤ} (hh : 3 ≤ h) (y : ℤ → Vec n)
      (hrec : ∀ m, y (m + 1) + y (m - 1) = h • y m)
      (h0 : IsRealRoot (cartan B0) (y 0)) (h1 : IsRealRoot (cartan B0) (y 1))
      (hp : bil (cartan B0) (y 0) (y 1) = h) (hpos : ∀ m, Nonneg (y m)) : False
  theorem no_local_min (hskew : IsSkew B0) {x v : Vec n} {h : ℤ} (hh : 1 ≤ h)
      (hx : IsRealRoot (cartan B0) x) (hv : IsRealRoot (cartan B0) v)
      (hxn : Nonneg x) (hvn : Nonneg v) (hne : x ≠ v) (hp : bil (cartan B0) x v = h) :
      ¬ ((∀ i, x i ≤ v i) ∧ ∀ i, x i ≤ h * x i - v i)
  ```
  Inside `no_nonneg_chain`, prove by `Int.induction_on` that all `y m` are real roots with
  consecutive pairing `h`. Then do strong induction on `(height (y 0)).toNat`, using
  `reflSimple_nonneg_of_ne` and `IsRealRoot.bil_self`.
* **M12b `ST/Descent.lean`** (≈ 1.0–1.8k lines).
  * Lemma 6 as a standalone matrix lemma (≈ 250–450 lines; it could also sit in `Prelim`).
  * Hom-pair facts (Lemma 0).
  * Lemmas 2 and 5 (case splits on shifts; ≈ 500–900 lines).
  * `descentIndex` (an argmin over `H` via `Finset.exists_min_image`).
  * The main statements:
  ```lean
  theorem ncMut_descent (hskew) (hup) {V : Fin n → SRep k B0} (hV : IsNoncrossing V)
      (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) (hns : ¬ IsSignedSimple V) :
      ∃ i, size (ncMut V i) < size V
  theorem ncConnected (hskew : IsSkew B0) (hup : UpperLabelled B0) : NCConnected B0
  ```

**M12 total ≈ 1.3–2.3k lines, 1–2 sessions**, inside the blueprint's 1–2.5k guess.

**Interface items to make sure earlier milestones export.** All are on the planned route; some are
small additions.

* M2:
  * cokernel SES of a vertexwise-injective morphism and kernel SES of a vertexwise-surjective one;
  * `ext(A,Y) ≤ ext(B,Y)` for `A ↪ B` and `ext(M,C) ≤ ext(M,B)` for `B ↠ C` (from `IsTri.ext_*` at
    degree 1).
* M3:
  * `mono_or_epi` and `hom_eq_zero_or_ext_eq_zero`, as planned;
  * helpers `homDim ≠ 0 → ∃ f ≠ 0`, and "vertexwise injective (surjective) ⇒ `dimv ≤` (`≥`)".
* M4: `lmutD_spec` / `rmutD_spec` exactly as planned (exceptional + `∀ r` vanishing + class
  formula).
* M5:
  * linear independence of the classes of a noncrossing family. It follows from `gram_unitri`, the
    Gram lemma's determinant argument and `det_of_isUnitri`.
  * Export at least: classes pairwise non-parallel, and `c_j + h c_k ≠ ±c_j` for `h ≠ 0`.
* M6:
  * `IsNoncrossing.ncMut`, `cls_ncMut`;
  * simp facts `(ncMut V k) k = (V k).X` with the other shift, and `(ncMut V k) j = V j` off
    `passSet ∪ {k}`;
  * the table in §2 identifying `passSet` with `hom`/`ext` conditions.

**Changes to other milestones.**

* **M10:** add the real-root hypothesis to `NCConnected`:
  `∀ V, IsNoncrossing V → (∀ a, IsRealRoot (cartan B0) (V a).cls) → ∃ is, IsSignedSimple (is.foldl ncMut V)`.
  `speyerThomas_if_of_connected` supplies it from condition (1) via M9 (`(V a).cls = v a`). Also
  export "`ncMut` preserves real-root classes" (from `cls_ncMut`; M7 already tracks it for seeds).
* **M9:** unchanged.
* **M11:** done (this file).
* **F1–F5:** not needed. P 4.13 is not needed.
* **Order:** M12a can be scheduled at once (independent). M12b needs M2–M6 and M10's definitions.

**Risks remaining on this route.**

* All the rep theory in §3 runs through statements that M2–M6 already plan. If M4/M6 end up with
  different signatures, Lemmas 2 and 5 adapt mechanically.
* The heaviest part is the shift bookkeeping in Lemma 5. It reads the shift parity of `lmutD` /
  `rmutD` off the sign of the class, which avoids opening the M4 construction.

## 6. Scripts (`docs/st-formalization/m11/`)

Run them from that directory with `python3 <script> …` (pure Python, no numpy). `seeds.py` holds seed
mutation and random walks. `nc.py` reconstructs `hom`/`ext` between the terms of a seed's family from
the classes, using `χ` and [ST, L 4.1], and asserts that this matches `B = Cᵀ B0 C`.

* `verify_rand.py SEED TRIALS MAXRANK DEPTH WEIGHTS` (e.g. `31 3000 8 60 0,0,1,1,2,3,5,7`)
* `verify_bfs.py SEED QUIVERS MAXRANK DEPTH` (e.g. `7 12 5 7`)
* `verify1.py SEED TRIALS MAXRANK DEPTH`
* `chain_test.py SEED`
* `test_lambda.py`, `test_vec.py`, `test_term.py`: the variant descents of §1.
