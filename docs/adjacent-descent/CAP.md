# Caps that make `is_mutation_acyclic_adj.sage` halt without changing its answers

2026-11-21. Not refereed. Journal: `cap-journal.md`. Scripts: `cap/sizes.py` (all sizes),
`cap/entry_growth.py` (entry growth in the loops D and E), `cap/closed_form_check.py` (closed-form cap),
`cap/frame_check.py` (exact check of Steps 1–3 on examples); logs in `cap/logs/`. Notation as in `writeup/acyclicity.tex`, `PROOF.md` and `TERMINATION.md` (cited as
T§…). "Lemma `goods`" means the result with `\label{lem:goods}` in `writeup/acyclicity.tex`, and so on.

## 0. Summary

The user's program can run forever (T§9.3 counterexample D, T§10 counterexample E at SELECT's order).
Two patches are studied. Both depend only on `n` and `β = max|b_ij|`.

* **Patch (A), entry cap (preferred).** Return `False` as soon as some vector of the current state has an
  entry larger than `E(n,β)` in absolute value.
* **Patch (B), step cap.** Return `False` after `N(n,β)` descent steps.

With `A = 1+β`, `Θ = nA^n`, `X₁ = (n−1)!(2Θ)^{n−1}`, `d = n(n+1)` and `h_*` the constant of Lemma
`heights` (taken as in Lemma `caps`, §2):

```
R₁ = (1+√(2Θ))ⁿ · 2Θ X₁^{n/2+1} / h_*            (frame coordinates, Step 4)
Ḡ  = √(2Θ) · A^{n−1} · R₁                       (entries of the simple roots, Step 3)
R̄  = 3X₁² · (3n Ḡ X₁²)^{d−1}                    (H₀/h_min, Step 5)
E  = R̄ · Ḡ                                      (entry cap)
N  = n · binom(⌊R̄⌋+n, n)                        (step cap, any rule)
N_gr = n(R₁ − 1)                                (step cap, greedy rule)
N_A  = n((2E+1)ⁿ − 1)                           (a priori steps of the entry-capped program, any input)
```

Results (precise statements in §3):

| | statement | status |
|---|---|---|
| Thm 1 | patch (A) halts on **every** input, after at most `N_A` steps | proved here, elementary |
| Thm 2 | at an order with a frame (e.g. SELECT's class of a mutation-acyclic wild `B`), the user's `ψ` is generic and **every** run (any rule) has entries `≤ E` and fewer than `N` steps; the greedy rule takes at most `N_gr` steps | proved here from cited writeup lemmas |
| Cor 3 | on mutation-acyclic inputs at the best class, patches (A) and (B) change nothing | proved here |
| Thm 4 | if the program answers `True` at **any** order `σ`, then `σ` is a seed order, `σ ∈ Λ(B)`, `σ` has a frame, and the caps never fired | proved here (the journal's last idea holds) |
| Cor 5 | for connected `B`, at any order: wherever the original program halts, patches (A) and (B) give the same answer | proved here |
| Lemma 9 | `E ≤ Ē := (nA)^{⌈c(n)⌉}`, `c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4` (used in the one-line diff) | proved here, re-checked numerically |

One assumption about Sage is used: `eigenvectors_left` returns echelon-normalized eigenvectors (first
nonzero entry 1). This is assumption (S) of §1; it is also assumed in T§0 and in
`TERMINATION-PROOF.md` §8, and it was not re-checked here.

Sizes (log₁₀, from `cap/sizes.py`): for `(n,β) = (5,3)` (loop D), `E ≈ 10^14049`, `N ≈ 10^68081`,
`N_gr ≈ 10^429`; for `(6,2)` (loop E), `E ≈ 10^30964`, `N ≈ 10^181626`, `N_gr ≈ 10^689`.

In the certified infinite runs D and E the largest entry grows geometrically on average, by 0.014–0.071
decimal digits per step (§7). So the entry cap fires after roughly `2.5·10⁵`–`10⁶` steps. The step cap
`N` would need `10^68081` steps. This is why (A) is preferred, although `E` itself is astronomically
large.

## 1. Setting

**The program** (`user-impl/is_mutation_acyclic_adj.sage`, not edited). Input: an upper unitriangular
integer matrix `U = U(B,σ)`, the companion of a quiver `B` at an order `σ`. Write `c = −U⁻¹Uᵀ`,
`χ(x,y) = xᵀUy`, `⟨x,y⟩ = χ(x,y)+χ(y,x)`, `s_v(x) = x − ⟨v,x⟩v`, `W_U = ⟨s_{e_1},…,s_{e_n}⟩` and
`Δ_U = W_U·{e_1,…,e_n}`.

1. `beacon_vector` computes left eigenvectors `v₊, v₋` of `c` for the eigenvalues of largest and smallest
   modulus, `ρ` and `ρ⁻¹`. It asserts that `ρ` is strictly dominant (among distinct eigenvalues) and that
   `v₊` is real. It flips `v₋` so that the **sign rule** `χ(x,x) > 0`, `x = U^{−T}(v₊+v₋)ᵀ`, holds. Write
   `λ_± = v_±`.
2. The beacon is `ψ = sλ₊ + s⁻¹λ₋` with `s = 2^{1/(2(n+1))}`, so `s² = 2^{1/(n+1)}` has degree `n+1`.
3. Start: `Γ = (±e_1,…,±e_n)` with heights `ψ(γ_a) ≥ 0`.
4. `descend_adjacent` scans the pairs `a < b` in lexicographic order. It skips a pair unless
   `α = G_ab > 0` (`G = Gram matrix χ(γ_a,γ_b)`) and the pair is wiggle-adjacent. It tries the move that
   replaces `γ_b` by `γ_b − αγ_a`, then the one that replaces `γ_a` by `γ_a − αγ_b`, and takes the first
   one whose new height has absolute value smaller than the replaced height. The new vector is negated if
   its height is negative, and the pair is re-placed after wiggles (T§0). This is the **first-found**
   rule.
5. When no move exists, the answer is `ok = (G_ab ≤ 0 for all a < b) and certify(U, Γ, mmax) is not
   None`, where `certify` searches `m ∈ [−mmax, mmax]` (`mmax` from `certify_window`, Lemma `gset`).

**Inputs of interest.** `B` connected, `n ≥ 3`, mutation-acyclic, given at the best class: `σ` lies in the
class `O⁺` that SELECT picks (Theorem `select`; `O⁺ ⊂ Λ(B)`). In the finite-type case (Dynkin or affine)
the Coxeter matrix at an order of `Λ(B)` is conjugate to `Φ` (as in the proof of Corollary `perronNO`),
so every eigenvalue has modulus 1 and `beacon_vector` does not return (its first assertion fails, or
`Vs[-2]` does not exist). We therefore consider the wild case, where `ρ > 1` is simple and strictly
dominant by (H5).

**Assumption (S) (Sage normalization).** `eigenvectors_left` returns, for a simple eigenvalue, the
eigenvector whose first nonzero entry is 1. Then `λ₊ = a/a_{k₀}` and `λ₋ = ε·b/b_{k₁}` with `ε = ±1`, where
`a` is any nonzero row of `adj(c − ρI)`, `b` is any nonzero row of `adj(c − ρ⁻¹I)`, and `k₀`, `k₁` are the
first indices with `a_{k₀} ≠ 0`, `b_{k₁} ≠ 0`. All left eigenvectors for `ρ` are proportional, so `k₀`
does not depend on the row. (S) is used in Step 6 and in the genericity argument (it gives `λ_± ∈ Q(ρ)ⁿ`).

**Facts about runs** (`PROOF.md` "Invariants", T§0). They hold for every rule, every `s` and every input.
* (F1) The Gram matrix stays upper unitriangular. So the vectors of a state form a `Z`-basis, and none is
  zero.
* (F2) Every vector lies in `Δ_U`. A move is `γ ↦ ±s_{γ'}γ`, the move of Theorem `soundness`.
* (F3) A step changes exactly one vector (the moved one) and only permutes the others. The new height
  satisfies `0 ≤ ψ(new) < ψ(old)`. Following a vector through the steps gives `n` **particles**, and the
  height of each particle strictly decreases at each of its moves.
* (F4) The total height strictly decreases at each step.

**Definition (frame).** A *frame* for `σ` is a `Z`-linear map `L: Zⁿ → Zⁿ = K₀(mod kQ)`, where `Q` is a
connected wild acyclic quiver with Euler form `χ₀` and Coxeter matrix `Φ`, such that:
* `χ₀(Lx, Ly) = χ(x, y)`;
* `L c L⁻¹ = Φ`;
* every `Le_a` is a real root of `Q`;
* the reflections `s_{Le_a}` generate the Weyl group `W` of `Q`.

These are exactly the properties that the writeup uses (remark after Lemma `swap`; proof of Theorem
`selectdecide`: "the caps of Lemma `caps` use the transport only through the frame"). Consequences:
* `L` is unimodular: `det U = det U₀ = 1` forces `det L = ±1`.
* `L s_v L⁻¹ = s_{Lv}`, so `L W_U L⁻¹ = W` and `L(Δ_U) ⊂ Δ_Q`.
* `c ∼ Φ`, so `f_σ = Cox(Q)`. By Lemma `trace`, `Σ_{i<j} b_ij(Q)² ≤ n + tr c ≤ n + Θ ≤ 2Θ`, using
  `|tr c| ≤ Θ` from Lemma `sizes`(a). Hence `(Q,σ) ∈ 𝒬(B)` is a candidate, and **every weight of `Q`, and
  of every quiver obtained from `Q` by reflections at sinks and sources, is at most `√(2Θ)`** (Lemma
  `sizes`(c)).

**Where frames come from.**
* (i) A seed order and its transport map (Proposition `seedorder`).
* (ii) Every `λ ∈ Λ(B)`, if `B` is connected and mutation equivalent to a wild acyclic quiver (Proposition
  `anyclass`). In particular SELECT's class `O⁺`.
* (iii) The coordinates of the final basis of a run that ends obtuse, when its quiver `Q_Γ` is connected
  and wild (§5).

## 2. The constants

All logarithms are natural unless written `log₁₀`.

```
β = max|b_ij| ≥ 1,  A = 1+β,  Θ = nA^n (≥ 24),  X₁ = (n−1)!(2Θ)^{n−1},  d = n(n+1)
δ_* = (Θ+1)^{−n} / (2(2n+1))                                    (Lemma lower(a))
ξ_* = (n² A^{n−1} X₁²)^{1−n}                                     (Lemma lower(c))
A_Q* = 2√Θ,  Θ_Q* = n(A_Q*)^n,  X₂ = (n−1)!(2Θ_Q*)^{n−1},
X₃ = n A_Q* X₂,  X₄ = n² A_Q* X₂²,  ν_* = X₃^{−2(n−1)} / X₄      (Lemma lower(d), with A_Q ↦ 2√Θ as in Lemma caps)
h_* = δ_* √(ξ_* ν_*)                                              (Lemma heights)
κ₁ = 1 + √(2Θ),   H_p = 2Θ X₁^{n/2+1}
R₁ = κ₁ⁿ H_p / h_*,   Ḡ = √(2Θ) A^{n−1} R₁,   R̄ = 3X₁² (3nḠX₁²)^{d−1}
E = R̄ Ḡ,   N = n·binom(⌊R̄⌋+n, n),   N_gr = n(R₁−1),   N_A = n((2E+1)ⁿ−1)
c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4,   Ē = (nA)^{⌈c(n)⌉}  (≥ E by Lemma 9)
```

All theorems below hold verbatim for any cap `E' ≥ E` (resp. `N' ≥ N`), in particular for `Ē`.

## 3. Statements

**Theorem 1 (patch (A) halts).** Let `E' ≥ 1`. On every input for which `beacon_vector` returns, the
program patched with entry cap `E'` halts after at most `n((2E'+1)ⁿ − 1)` descent steps. With `E' = E`
this is `N_A`.

**Theorem 2 (bounds at an order with a frame).** Let `σ` have a frame, and let `ψ` be the user's beacon
(assumption (S), `s = 2^{1/(2(n+1))}`). Then:
* (a) `ψ(β) ≠ 0` for every `β ∈ L⁻¹(Δ_Q) ⊇ Δ_U` (genericity);
* (b) every vector of every run (any rule) is `Σ_v k_v g_v` with `k ∈ Nⁿ` and `Σ_v k_v ≤ R̄`, where the
  `g_v` are the simple roots of the chamber of `ψ`, pulled back by `L`, and `|g_v|_∞ ≤ Ḡ`. Hence every
  entry has absolute value at most `E`;
* (c) every run (any rule) has at most `n(binom(⌊R̄⌋+n, n) − 2) < N` steps;
* (d) a run of the **greedy** rule (a move of maximal height decrease among all admissible wiggle-adjacent
  moves) has at most `N_gr = n(R₁ − 1)` steps. This bound uses no lower bound for heights at the user's
  `s` (no Step 5).

**Corollary 3 (best class: no answer changes).** Let `B` be connected, `n ≥ 3`, and mutation equivalent
to a wild acyclic quiver, and let `σ ∈ O⁺` (more generally `σ ∈ Λ(B)`). Then the unpatched run halts. It
never meets an entry larger than `E` and takes fewer than `N` steps. So the programs patched by (A) or by
(B) perform exactly the same steps and return exactly the same answer as the unpatched program. At
`σ ∈ O⁺` that answer is `True` (Remark 3.1).

**Theorem 4 (a `True` answer at any order).** Let `B` be connected, `n ≥ 3`, and suppose the unpatched
program returns `True` on `U = U(B,σ)` for some order `σ`. Let `Γ` be the final state, `Q_Γ` its acyclic
quiver, and `m`, `g` the exponent and sign found by `certify`. Then:
* (a) `σ` is a seed order of a seed `t` of the cluster pattern of `Q_Γ` with `B^t ≅ B`, in the sense of
  properties (a)–(c) of Proposition `seedorder`. Its transport map is `e_a ↦ r_a = g θ(c^m e_a)`, where
  `θ` takes `Γ`-coordinates;
* (b) `σ ∈ Λ(B)`;
* (c) `σ` has a frame. Hence, by Theorem 2, every vector of that run has entries `≤ E`, and the run took
  fewer than `N` steps.

**Corollary 5.** Let `B` be connected and `n ≥ 3`, and let `σ` be any order. If the unpatched program
halts on `U(B,σ)`, then the program patched by (A) with any cap `E' ≥ E`, or by (B) with any cap
`N' ≥ N`, returns the same answer. With Theorem 1, patch (A) turns the program into one that halts on
every input and agrees with the original wherever the original halts. Moreover, `True` is returned only at
orders in `Λ(B)`.

**Theorem 6 (patch (B)).** The program patched by (B) halts after at most `N` steps on every input
(trivially). Corollaries 3 and 5 hold for it with the cap `N`. The program with the greedy rule and step
cap `N_gr` satisfies the same statements, by Theorem 2(d).

**Remark 3.1 (the answer at `O⁺` is `True`).** This is not needed for "no answer changes", but it shows
what the unchanged answer is. Cited facts, with the window logic checked here:
1. At `σ ∈ O⁺ ⊂ Λ(B)` with `ψ` generic (Theorem 2(a)), every run ends obtuse (`PROOF.md`, Theorem; Lean
   `adj_descent_correct_lambda`, any rule). So the first half of `ok` holds.
2. Lemma `gset` applies with `θ = s²`, because `ψ = s⁻¹(s²λ₊ + λ₋)` is positive on `Γ`.
3. All `λ_±(e_k)` are nonzero, by Lemma `transport`(a) and Lemma `perron`(e). So `certify_window`
   returns the least `M` with `s²ρ^{2M} > max_k r_k` and `s²ρ^{−2M} < min_k r_k`, where
   `r_k = |λ₋(e_k)/λ₊(e_k)|` (the code's `lam_plus` is the eigenvalue `ρ`). At
   `m = M`, the sign of `s²ρ^{2M}λ₊(e_k) + λ₋(e_k)` is the sign of `λ₊(e_k)` for every `k`. So the
   pattern is `± sgn λ₊`, which passes `StOk` at `O⁺` (the `λ₊` test, Theorem `select`).
4. So `certify` succeeds with some `|m| ≤ M`.

## 4. Proofs

Fix `σ` with a frame `L` to `Q` (except in Step 1 and Theorem 1, which hold for any input). Let
`a, b` and `s̃` be as in Step 6. For `t > 0` put `ψ^wr_t = t·a + t⁻¹·b` (the writeup's normalization).
By Lemma `transport`(b), applied to `(a,b)` (its proof uses only the frame properties and the sign
rule, not the `∞`-normalization of `Spectral`),
`ψ^wr_t ∘ L⁻¹ = η(t) φ_{u(t)}` with `η(t) ≠ 0` and `u(t) = u(1)/t²`. By Step 6(c),
`ψ = C·ψ^wr_{s̃}`, so `ψ ∘ L⁻¹ = C η(s̃) φ_u` with `u = u(s̃)`. Write `ε₀ = sgn(Cη(s̃))`.

### Step 0. Genericity (Theorem 2(a))

Let `β ∈ L⁻¹(Δ_Q)`. This vector is integral, since `L` is unimodular. Suppose `ψ(β) = 0`.
* The entries of `λ_±` lie in `Q(ρ)` by (S), so `λ_±(β) ∈ Q(ρ)`.
* If `λ₊(β) ≠ 0`, then `s² = −λ₋(β)/λ₊(β) ∈ Q(ρ)`. But `x^{n+1} − 2` is Eisenstein, so `[Q(s²):Q] = n+1`.
  This does not divide `[Q(ρ):Q] ≤ n`. So `λ₊(β) = 0` (this is T-Lemma 2.4(c)).
* By Lemma `transport`(a), `λ₊(β) = κ₊ ℓ⁺(Lβ) = −κ₊ p(Lβ)` with `κ₊ ≠ 0`. Lemma `perron`(e) says that
  `p` does not vanish on real roots.

This is a contradiction. In particular `φ_u` is generic, so `Inv(φ_u)` is finite (Lemma `axis`(b)).
Lemma `tits` then gives the simple system `Π_φ` of `P_{φ_u}`, every element of which is a nonnegative
integer combination of `Π_φ`. Put
`P = ε₀ P_{φ_u}`, `Π = ε₀ Π_φ = {π_1,…,π_n}` and `g_v = L⁻¹π_v ∈ Zⁿ`. Then `ψ(g_v) > 0`, and
`h_min := min_v ψ(g_v)`.

### Step 1. Particles and the window `W`

**Lemma 1.1 (any input, any rule).** The successive vectors of one particle are pairwise distinct
nonzero integer vectors. So if all vectors of a run lie in a finite set `S ⊂ Zⁿ∖{0}`, the run has at most
`n(|S| − 1)` steps.

*Proof.* By (F3) the heights of a particle strictly decrease, so its vectors are pairwise distinct; they
are nonzero by (F1). A particle with `k` distinct vectors moved `k−1` times, and each step moves exactly
one particle. ∎

**Lemma 1.2 (window).** Let `ψ` be generic on `Δ_U`, `H₀ = max_a |ψ(e_a)|` and
`W = {β ∈ Δ_U : 0 < ψ(β) ≤ H₀}`. Every vector of every run lies in `W`.

*Proof.* The start vectors `±e_a` lie in `W`. A new vector lies in `Δ_U` (F2), and its height is in
`[0, ψ(old)) ⊂ [0, H₀]`. It is nonzero by genericity. ∎

### Step 2. Counting via `R = H₀/h_min`

**Lemma 2.** At an order with a frame, every `β ∈ W` is `β = Σ_v k_v g_v` with `k ∈ Nⁿ∖{0}` and
`Σ_v k_v ≤ R := H₀/h_min`. Hence `|W| ≤ binom(⌊R⌋+n, n) − 1`.

*Proof.* `ψ(β) > 0` gives `Lβ ∈ P`, so `Lβ = Σ k_v π_v` with `k_v ∈ N` (Step 0), and `β = Σ k_v g_v`.
Then `H₀ ≥ ψ(β) = Σ k_v ψ(g_v) ≥ (Σ k_v) h_min`. The map `β ↦ k` is injective, and the number of
`k ∈ Nⁿ` with `Σ k_v ≤ ⌊R⌋` is `binom(⌊R⌋+n, n)`. ∎

### Step 3. Entries via the frame matrix (`κ_G = √(2Θ)`)

Let `M ∈ Z^{n×n}` be the **frame matrix**: column `a` holds the `Π`-coordinates of `Le_a`. Each column is a
real root in these coordinates, hence sign-coherent. Put
`R_fr = max_a Σ_v |M_va| = max_a ht_Π(±Le_a)`. Let `V = (χ₀(π_v, π_w))_{v,w}`.

**Lemma 3.** `G := max_v |g_v|_∞ ≤ √(2Θ) A^{n−1} R_fr`. Hence every `β ∈ W` has
`|β|_∞ ≤ R·√(2Θ)A^{n−1}R_fr`.

*Proof.*
1. `L` is an isometry, so `U = MᵀVM`. Then `M⁻¹ = U⁻¹MᵀV`, and `M g_v = e_v` gives `g_v = M⁻¹e_v`.
2. For every `a, v`: `|(M⁻¹)_{av}| ≤ Σ_b |(U⁻¹)_{ab}| · Σ_w |M_{wb}||V_{wv}| ≤ A^{n−1} · R_fr · max|V|`.
   * The absolute row sums of `U⁻¹` are at most `1 + Σ_{k=1}^{n−1} βA^{k−1} = A^{n−1}` (proof of Lemma
     `sizes`(a)).
   * `Σ_w |M_{wb}| = ht_Π(±Le_b) ≤ R_fr`.
3. `max|V| ≤ √(2Θ)`. By Corollary `slicechamber` (Theorem M), `±Π` is the simple system `Γ_{Σ_u}` of a
   slice. Its `χ₀`-Gram matrix is, in a topological order, the Euler matrix of `Q_{Σ_u}`: entries 1 on
   the diagonal, `0` or `−b_vw(Q_{Σ_u})` off it. The weights of `Q_{Σ_u}` are those of `Q`, at most
   `√(2Θ)` (§1), and `√(2Θ) ≥ 1`.
4. The last claim follows from Lemma 2: `|β|_∞ ≤ (Σ k_v) G ≤ R G`. ∎

The linear formula `M⁻¹ = U⁻¹MᵀV` replaces the adjugate bound `(n−1)!R_fr^{n−1}` used for `E_*` in Lemma
`caps`(a). The first plan used the row sums of `V` (a factor `1+√(2(n−1)Θ)`). Taking the column `l¹`
norms of `M` against `max|V|` gives the factor `√(2Θ)`.

### Step 4. Frame coordinates via an auxiliary δ-good parameter

**Lemma 4.** `R_fr ≤ R₁`.

*Proof.* Work with the writeup's normalization `(a,b)`. Then `ψ` has the chamber of `φ_{u(s̃)}`, up to
the global sign `ε₀`.

1. *A good parameter nearby.* By Lemma `goods` with `r = u(s̃)`, some `j ∈ {0,…,2n}` makes
   `u(s̃') = u(s̃)ρ^{−2j/(2n+1)}` δ-good, where `s̃' = s̃ρ^{j/(2n+1)}`. Let `Π'` be the simple system of
   `φ_{u(s̃')}`.
2. *Heights there.* By Lemma `heights`, every simple root of the chamber of `ψ^wr_{s̃'} ∘ L⁻¹` has height at
   least `h_*` in absolute value. That lemma is stated for a seed order of a candidate `Q`. Its proof uses
   the seed order only through:
   * Lemma `scale` (hence Lemma `transport`, which uses only the frame properties);
   * Corollary `slicechamber` for `Q`;
   * Lemma `lower`(a),(c),(d) for `Q` and its reflections.

   These hold for a frame, since `Q` is a candidate (§1). Also `ξ = χ(z₊,z₋) = κ₊κ₋χ₀(y⁻,y⁺) ≠ 0`.
3. *Coordinates there.* `Le_a ∈ ±P_{φ_{u(s̃')}}`. So
   `ht_{Π'}(±Le_a) ≤ |ψ^wr_{s̃'}(e_a)|/h_* ≤ (s̃' + 1/s̃')X₁/h_*`, since `|a_k|, |b_k| ≤ X₁`
   (Step 6(a)). By Step 6(c), `s̃ ∈ [sX₁^{−n/2}, sX₁^{n/2}]`, and `ρ^{j/(2n+1)} ≤ ρ ≤ Θ`. With
   `1 < s ≤ 2^{1/8}` this gives `s̃' + 1/s̃' ≤ (2^{1/8}Θ + 1)X₁^{n/2} ≤ 2ΘX₁^{n/2}`. Hence
   `ht_{Π'}(±Le_a) ≤ H_p/h_*`.
4. *At most `n` walls.* `|log u(s̃) − log u(s̃')| = 2j·log ρ/(2n+1) < 2 log ρ`.
   * The walls of the axis are the values `log u(X)`, `X ∈ T`. For each of the `n` τ-orbits they form an
     arithmetic progression with step `2 log ρ`, because `u(τ^{−m}P_i) = ρ^{−2m}u(P_i)`.
   * An open interval shorter than the step contains at most one point of each progression.
   * `u(s̃)` and `u(s̃')` are generic.

   So between them the axis crosses at most `n` walls, counted with multiplicity. By Corollaries
   `slicechamber` and `intermediate` (coinciding walls are crossed one at a time), the chambers met form a
   chain of at most `n+1` slice chambers. Consecutive simple systems are related by `Π_new = s_{π_i}Π_old`
   with `π_i ∈ Π_old`.
5. *Cost of a crossing.* Under `Π_new = s_{π_i}Π_old`, coordinates change by `x'_j = x_j` (`j ≠ i`) and
   `x'_i = −x_i − Σ_{j≠i} ⟨π_i,π_j⟩₀ x_j` (as in Lemma `caps`(b)). Here `|⟨π_i,π_j⟩₀| = b_ij(Q_Σ) ≤ √(2Θ)`
   (§1). So `|x'|₁ ≤ (1+√(2Θ))|x|₁ = κ₁|x|₁`.
6. Since `ht = |·|₁` on real roots, `R_fr ≤ κ₁ⁿ H_p/h_* = R₁`. ∎

### Step 5. Liouville lower bound for `h_min` in `K = Q(ρ, 2^{1/(n+1)})`

**Lemma 5.** `R = H₀/h_min ≤ R̄`.

*Proof.*
1. By Step 6(d), `ψ(x) = ζ(x)/(s a_{k₀} b_{k₁})` with `ζ(x) = s²a(x)b_{k₁} + ε b(x)a_{k₀}`. The factor
   cancels in the ratio, so `R = max_a |ζ(e_a)| / min_v |ζ(g_v)|`.
2. *Numerator.* `|ζ(e_a)| ≤ (s²+1)X₁² ≤ (2^{1/4}+1)X₁² < 3X₁²`.
3. *Denominator.* `ζ(g_v) ≠ 0` (since `ψ(g_v) > 0`), and it is an algebraic integer of `K`, of degree
   `≤ [K:Q] ≤ d = n(n+1)`. An embedding of `K` sends `ρ` to an eigenvalue `ρ'` of `c`, with
   `|ρ'|^{±1} ≤ Θ`, and `s²` to `ωs²` with `|ω| = 1`. The entries of `a`, `b` go to entries of
   `adj(c − ρ'^{±1}I)`, of modulus `≤ X₁` (Lemma `sizes`(b)), and `|g_v|_∞ ≤ Ḡ` (Steps 3, 4). So every
   conjugate of `ζ(g_v)` has modulus at most `s²·nX₁Ḡ·X₁ + nX₁Ḡ·X₁ < 3nḠX₁²`. Lemma `liouville` gives
   `|ζ(g_v)| ≥ (3nḠX₁²)^{1−d}`.
4. So `R ≤ 3X₁²(3nḠX₁²)^{d−1} = R̄`. ∎

There is no circularity: `Ḡ` comes from `R₁`, which uses `h_*` at the auxiliary δ-good parameter
(Step 4), and not `h_min` at the user's `s`.

### Step 6. The Sage normalization

**Lemma 6.** Assume (S). Let `a` be a nonzero row of `adj(c − ρI)` and `b` a nonzero row of
`adj(c − ρ⁻¹I)`, with the sign of `b` chosen so that `(a,b)` satisfies the sign rule. Then:
* (a) the entries of `a` and `b` are algebraic integers of `Q(ρ)`, all of whose conjugates have modulus
  at most `X₁`. Moreover `X₁^{1−n} ≤ |a_{k₀}|, |b_{k₁}| ≤ X₁`;
* (b) `λ₊ = c₊a` and `λ₋ = c₋b` with `c₊ = 1/a_{k₀}` and `c₋ = ε/b_{k₁}`, and `c₊c₋ > 0`;
* (c) `ψ = C·ψ^wr_{s̃}` with `C = sgn(c₊)√(c₊c₋)` and
  `s̃ = s√|c₊/c₋| = s√(|b_{k₁}|/|a_{k₀}|) ∈ [sX₁^{−n/2}, sX₁^{n/2}]`;
* (d) for `x ∈ Zⁿ`, `ζ(x) := s a_{k₀} b_{k₁} ψ(x) = s²a(x)b_{k₁} + ε b(x)a_{k₀}` is an algebraic
  integer of `K = Q(ρ, 2^{1/(n+1)})`, and `[K:Q] ≤ n(n+1)`.

*Proof.*
* (a) `c` is an integer matrix (`U` is unimodular), so the adjugate entries lie in `Z[ρ]` and
  `Z[ρ⁻¹] = Z[ρ]` (`ρ` is a unit, since `det c = ±1`). A conjugate replaces `ρ` by an eigenvalue `ρ'`
  with `|ρ'|^{±1} ≤ Θ` (Lemma `sizes`(a)). Lemma `sizes`(b) bounds the entries of `adj(c − ζI)` for
  `|ζ| ≤ Θ` by `X₁`. The lower bound is Lemma `liouville` in degree `≤ n`.
* (b) The first part is (S), since `a/a_{k₀}` does not depend on the chosen row or its sign, and likewise
  for `b`. For the sign: put `z_± = U^{−T}λ_±ᵀ`, so `χ(z_±, ·) = λ_±`. From `λ₊c = ρλ₊` and
  `χ(cx, cy) = χ(x, y)` (Lemma `coxeter`(a)) we get `cz₊ = ρ⁻¹z₊`. Then
  `χ(z₊,z₊) = χ(cz₊,cz₊) = ρ^{−2}χ(z₊,z₊)`, so `χ(z₊,z₊) = 0`, and likewise `χ(z₋,z₋) = 0`. So the sign
  rule reads `χ(z₊,z₋) + χ(z₋,z₊) > 0`. This expression is bilinear in `(λ₊, λ₋)`, so rescaling by
  `(c₊, c₋)` multiplies it by `c₊c₋`. Both `(a,b)` and `(λ₊,λ₋)` satisfy the rule, hence `c₊c₋ > 0`.
* (c) `C s̃ = s|c₊|·sgn(c₊) = sc₊` and `C/s̃ = sgn(c₊)|c₋|/s = c₋/s`. The interval follows from (a).
* (d) `s² = 2^{1/(n+1)}` is an algebraic integer, and `[K:Q] ≤ [Q(ρ):Q]·(n+1)`. ∎

### Proof of Theorem 1

`descend_adjacent`, `beacon_vector`, `certify_window` and `certify` are finite computations on exact
algebraic numbers. (`certify_window` terminates because `|λ₊| > 1`. Indeed `|λ₊|` is strictly dominant
and `|det c| = 1`, so `|λ₊| = 1` would force all eigenvalues to have modulus 1.)

While the cap has not fired, every vector of the state is a nonzero integer vector with entries in
`[−E', E']`. By Lemma 1.1 with `|S| = (2E'+1)ⁿ − 1`, at most `n((2E'+1)ⁿ − 2)` steps occur before the
cap fires or the descent stops. Counting the step that fires the cap gives at most `n((2E'+1)ⁿ − 1)`.

(The coarser argument also works: finitely many states have entries `≤ E'`, and by (F4) no state
repeats.) ∎

### Proof of Theorem 2

* (a) is Step 0.
* (b) By Lemma 1.2 every vector lies in `W`. By Lemmas 2–5, `β = Σ k_v g_v` with
  `Σ k_v ≤ R ≤ R̄`, `G ≤ √(2Θ)A^{n−1}R_fr ≤ Ḡ` and `|β|_∞ ≤ R̄Ḡ = E`.
* (c) Lemma 1.1 with `S = W` and Lemma 2: at most
  `n(|W| − 1) ≤ n(binom(⌊R̄⌋+n, n) − 2) < N` steps.
* (d) We use Theorem `depth` and the remark in `PROOF.md`.
  * Each greedy step lowers `D(Γ) = Σ_i dp(Lγ_i)` by at least one. Depth is taken in the positive system
    `P` with simple system `Π`; for `ε₀ = −1` use `dp_P(β) = dp_{P_φ}(−β)` and `s_{−π} = s_π`.
  * The proof of Theorem `depth` must exclude one step: `γ_i ↦ γ_j − γ_i` with `α = 1`. Its reverse move
    on the same pair replaces `γ_j` by `γ_j − γ_i`. It is admissible in the adjacent descent and lowers a
    height by `h_i > 2h_i − h_j`. So a decrease-maximizing rule never takes the excluded step.
  * Lemmas `fold` and `rays` need only `P`, `Π` and genericity (Step 0).
  * Initially `D = Σ_a dp(±Le_a) ≤ Σ_a ht_Π(±Le_a) ≤ nR_fr ≤ nR₁` (Lemma 4). Always `D ≥ n`. So there
    are at most `n(R₁ − 1)` steps.

  Only Steps 4 and 6(a),(c) enter. The Liouville bound in `K` (Step 5) is not used. ∎

### Proof of Corollary 3

By Theorem `select`(a), `O⁺ ∈ F ⊂ Λ(B)`. By Proposition `anyclass`, every `σ ∈ Λ(B)` has a frame
(to `Q₁ = Q_{Σ_{u₁}}`). By Theorem 2(b),(c), every run at `σ` stays within entries `E` and stops before
`N` steps. So neither cap fires, and the patched runs coincide with the unpatched run. ∎

## 5. The journal's last idea: a `True` answer forces a seed order (Theorem 4)

The idea was: `True` at any order `σ` ⇒ `σ` is a seed order (Theorem `soundness` and Proposition
`seedorder`) ⇒ `σ ∈ Λ(B)` (Theorem P) ⇒ the patch never changes a `True` answer. Each step checks out.
In fact the frame is available directly from the seed order, so Theorem P is needed only for (b).

*Proof of Theorem 4.* `True` means that the final `Γ` has `G_ab ≤ 0` for `a < b` (upper unitriangular in
position order, so `π = id` in Theorem `soundness`), and `certify` returned `m`, with some sign `g`. The
rows of `C = g(c^m)ᵀΓ⁻¹` are `r_k = gθ(c^m e_k)`, where `θ` takes `Γ`-coordinates. Let `B⁰` be `Q_Γ` with
`b⁰_ab = −χ(γ_a,γ_b) ≥ 0` for `a < b`, so that `U₀ = Gram(Γ)`.

* (a) The proof of Theorem `soundness` shows that `{r_k}` is the set of `c`-vectors of a seed `t` of the
  `B⁰`-pattern, with `b^t_{ℓ(a)ℓ(b)} = b_{σ_aσ_b}`, where `ℓ(a)` is the label of `r_a`. Identify vertex
  `σ_a` of `B` with label `ℓ(a)`. Then the label order `(ℓ(1),…,ℓ(n))` of `B^t` is `σ`, and:
  * Proposition `seedorder`(a): `χ₀(r_a, r_b) = χ(c^m e_a, c^m e_b) = χ(e_a, e_b) = U_ab`, using
    `g² = 1` and Lemma `coxeter`(a). This is `U(B^t, ℓ-order)`;
  * Proposition `seedorder`(b): `StOk(U, ε)` for the signs `ε` of the `r_a`, which is what `certify`
    checked;
  * Proposition `seedorder`(c): `s_{r_a} = θc^m s_{e_a}c^{−m}θ⁻¹`, and the `s_{e_a}` generate `W_U ∋ c`,
    while `θW_Uθ⁻¹ = W(Q_Γ)` (proof of Theorem `soundness`, step (1)).
* (b) Theorem P needs only that `(χ₀(c^t_{σ(a)}, c^t_{σ(b)}))_{a,b}` is upper unitriangular, which is (a).
  It gives `σ ∈ Λ(B^t)`. Winding numbers of chordless cycles are invariant under the identification, so
  `σ ∈ Λ(B)`.
* (c) The transport map `L: e_a ↦ r_a`, i.e. `L = gθc^m`, is a frame to `Q_Γ`:
  * it is an isometry, since `c^m` preserves `χ` and `θ` is the coordinate map of a basis with Gram matrix
    `U₀`;
  * `LcL⁻¹ = θcθ⁻¹ = Φ_{Q_Γ}` (Lemma `coxeter`(b));
  * `Le_a = r_a` is a real root, and the `s_{r_a}` generate `W` (by (a)).

  It remains to check that `Q_Γ` is connected and wild. `B` is mutation equivalent to `Q_Γ` (Theorem
  `soundness`), and mutation preserves connectedness, so `Q_Γ` is connected. `c ∼ Φ_{Q_Γ}` has the
  eigenvalue `ρ` with `|ρ| > 1` (proof of Theorem 1), so `Q_Γ` is neither Dynkin nor affine. Theorem 2
  applies. The run that returned `True` is one of the runs covered there (first-found rule). So it never
  had an entry `> E`, and it took fewer than `N` steps. ∎

(Proposition `anyclass` would also give a frame from (b), to the slice quiver `Q₁`; the frame `L` above
avoids it.)

*Proof of Corollary 5.* The patched program performs the same steps as the original until a cap fires,
and a firing cap returns `False`.
* If the original halts with `False`, the patched program returns `False`, either earlier or at the same
  end.
* If the original halts with `True`, then by Theorem 4 neither cap fires, and the answer is `True`.

The last sentence of Corollary 5 is Theorem 4(b). ∎

*Remarks.*
* The argument of (c) works for any run that ends obtuse, with `L = θ`, provided `Q_Γ` is connected and
  wild. Connectedness holds whenever `ρ` is a simple eigenvalue. Suppose `Q_Γ = Q' ⊔ Q''` with `ρ` an
  eigenvalue of `Φ'`. Then `ρ⁻¹` is also an eigenvalue of `Φ'` (Coxeter polynomials are reciprocal), and
  both are simple. So `λ_± ∘ θ⁻¹` vanish on `K₀(Q'')`, and `ψ` would vanish on the vectors of `Γ` in
  `K₀(Q'')`, contradicting positive heights (as in T-Prop. 1.2). So "obtuse end ⇒ the entry cap never
  fired" holds without `certify`, but it is not needed for Corollary 5.
* `σ ∈ Λ(B)` for every `True` answer is consistent with Corollary `Lambda` and gives a free NO filter.

## 6. Sizes

`python3 cap/sizes.py`. Log₁₀ of the constants (a priori; they depend only on `n`, `β`).

| n | β | 1/h_* | R₁ | Ḡ | R̄ | **E** | Ē (diff) | **N** | **N_gr** | N_A |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 1 | 41.5 | 55.1 | 56.5 | 720.7 | **777.2** | 1119 | **2162** | **55.6** | 2333 |
| 3 | 2 | 51.0 | 68.4 | 70.5 | 899.3 | **969.7** | 1372 | **2698** | **68.9** | 2911 |
| 3 | 3 | 57.7 | 77.9 | 80.4 | 1026 | **1107** | 1552 | **3079** | **78.4** | 3322 |
| 4 | 1 | 111.3 | 139.1 | 141.1 | 2985 | **3126** | 5187 | **11 940** | **139.7** | 12 507 |
| 4 | 2 | 139.4 | 175.5 | 178.4 | 3779 | **3957** | 6199 | **15 114** | **176.1** | 15 830 |
| 4 | 3 | 159.3 | 201.4 | 204.9 | 4343 | **4547** | 6917 | **17 369** | **202.0** | 18 191 |
| 5 | 1 | 240.2 | 289.0 | 291.5 | 9171 | **9462** | 17 657 | **45 852** | **289.7** | 47 313 |
| 5 | 2 | 306.1 | 370.2 | 373.8 | 11 771 | **12 144** | 20 766 | **58 852** | **370.9** | 60 724 |
| 5 | 3 | 352.9 | 427.9 | 432.3 | 13 616 | **14 049** | 22 972 | **68 081** | **428.6** | 70 246 |
| 6 | 1 | 452.2 | 529.8 | 532.8 | 23 282 | **23 815** | 49 126 | **139 690** | **530.6** | 142 890 |
| 6 | 2 | 585.1 | 688.1 | 692.4 | 30 271 | **30 964** | 57 143 | **181 630** | **688.8** | 185 790 |

* Leading orders in units of `lg = log(nA)`: `R₁ ≈ n⁴/2`, `R̄ ≈ n⁶/2` (the factor `d − 1 ≈ n²` from
  Liouville in `K`), `N ≈ n⁷/2`. For example `(20,1)`: `R₁ = 2.27·10⁴ lg`, `E = 9.61·10⁶ lg`,
  `N = 1.92·10⁸ lg`.
* For comparison, the writeup's caps at a δ-good grid value `s^{(j)}` (Lemma `caps`, Corollary `6n4`)
  for `(5,3)` are `R_* = 10^374`, `N_* = 10^1872`, `E_* = 10^1874` and `N'_* = 10^375`. The user's fixed
  algebraic `s` is not δ-good, and that costs the Liouville step in `K`: `R̄ = 10^13616` against
  `R_* = 10^374`.
* The greedy cap `N_gr ≈ R₁` is tiny compared with `N`, because Theorem `depth` replaces "count all roots
  of bounded height" by "depth drops by one per step". It applies only to the greedy rule; the user's
  rule is first-found.

## 7. Measured entry growth in the infinite loops D and E

The runs are certified infinite in T§9.3 (D: `U_m`, `n = 5`, `β = 3`, `ρ ≈ 23.27`, the user's own
order) and T§10.2 (E: `B_E` at SELECT's order `(4,0,1,2,5,3)`, `n = 6`, `β = 2`, `ρ ≈ 12.54`).
`cap/entry_growth.py` replays the user's first-found descent exactly: integer lattice data, heights in
mpmath at `dps` digits, the Sage normalization and sign rule, and `s = 2^{1/(2(n+1))}`. It stops when the
smallest height falls below `10^{−dps/3}`, so comparisons keep a margin of about `dps/3` digits. The
`dps = 1500` and `dps = 4500` replays agree, to the printed two decimals, at all 31 profile points they
have in common (for example D at step 26100: `log₁₀ max|entry| = 394.55` in both; E at step 8100:
`499.60` in both).

| loop | log | steps | `log₁₀ max|entry|` at the end | digits/step overall | fitted, 2nd half |
|---|---|---|---|---|---|
| D | `entry_growth_dps1500.log` | 27 706 | 500.07 | 0.0180 | 0.0140 |
| D | `entry_growth_dps4500.log` | 45 692 | 1500.09 | 0.0328 | 0.0567 |
| E | `entry_growth_dps1500.log` | 8 102 | 499.94 | 0.0617 | 0.0712 |
| E | `entry_growth_dps4500.log` | 27 570 | 1500.19 | 0.0544 | 0.0432 |

Shape of the growth.
* Throughout, `log₁₀ min height ≈ −log₁₀ max|entry|`: heights go to 0 like the reciprocal of the
  entries.
* The growth is geometric on average but irregular. There are long plateaus where the minimal height is
  constant and the maximal entry grows only additively. In D, steps 6 350–10 850 stay at `≈ 10^213`,
  steps 12 100–19 350 at `≈ 10^277`, and steps 21 100–25 600 at `≈ 10^373`. Plateaus alternate with fast
  phases, for example `10^1083 → 10^1500` in steps 36 100–45 692.
* This is the subtractive Euclidean algorithm of the `K = 0` Markov block (T-Thm 9.3, T-Thm 10.1). A
  plateau is a large partial quotient of the ratio of two block heights.

Extrapolated number of steps until the cap fires, if the measured rates persist (`cap/sizes.py`):

| loop | `log₁₀ E` | steps to `E` (rates above) | steps to `Ē` (closed form, §8) | `log₁₀ N` | `log₁₀ N_A` |
|---|---|---|---|---|---|
| D `(5,3)` | 14 049 | `2.5·10⁵`–`1.0·10⁶` | `4.1·10⁵`–`1.6·10⁶` | 68 081 | 70 246 |
| E `(6,2)` | 30 964 | `4.4·10⁵`–`7.2·10⁵` | `8.0·10⁵`–`1.3·10⁶` | 181 626 | 185 785 |

**Heuristic cross-check (not a theorem).** Treat the ratio as a typical real number. By Lévy's theorem
the convergent denominators gain `π²/(12 ln 2 · ln 10) ≈ 0.515` decimal digits per partial quotient. By
Khinchin's weak law, the first `k` partial quotients sum to about `k log₂ k` subtractive steps. This
predicts 500 and 1500 digits after about `9.6·10³` and `3.4·10⁴` steps, against the measured `8.1·10³`–
`2.8·10⁴` and `2.8·10⁴`–`4.6·10⁴`. It predicts `4.0·10⁵` steps to reach `E` for D and `9.5·10⁵` for E.
The heuristic also says that digits per step decay slowly, like `1/log(steps)`, so the true counts may
exceed a linear extrapolation by a small factor. A single huge partial quotient could stall the growth for
much longer, and nothing here excludes that.

**Conclusion.** In both known loops the entry cap fires after about `10⁵`–`10⁶` steps, against `10^68081`
or more for the step cap. Each step then handles integers of up to `10⁴`–`10⁵` digits; this per-step cost
was not measured in Sage's exact arithmetic. The a priori bound `N_A` of Theorem 1 is about as large as `N`.
The practicality claim is empirical, for the known loops only.

## 8. The one-line Sage diff for patch (A) (proposal; the `.sage` file is not edited)

`E` is not an integer and its exact form is long. The diff uses the closed-form cap
`Ē = (nA)^{⌈c(n)⌉} ≥ E` of Lemma 9, with `A = 1 + max|U_ij|` (`= 1+β` for `β ≥ 1`). Every theorem of §3
holds for any cap `≥ E`.

```diff
--- user-impl/is_mutation_acyclic_adj.sage
+++ user-impl/is_mutation_acyclic_adj.sage   (patch (A), proposal)
@@ -124,4 +124,5 @@ def is_mutation_acyclic(U, s=None, print_reflections=False, return_Cs=False):
         if not result:
             break
         C_vectors = result[1]
+        if max(abs(x) for x in C_vectors.list()) > (n*(1+max(abs(x) for x in U.list())))^ceil(n^6/2+3*n^5/2+15*n^4/2+15*n^3/4): return (False, None, C_vectors) if return_Cs else False
     B = U.T - U
```

Notes on the diff.
* Under the Sage preparser `^` is `**`, the exponent is a `Rational` and `ceil` returns an `Integer`. The
  power is an exact integer of about `⌈c(n)⌉·log₂(nA)` bits (`7.6·10⁴` bits for `(5,3)`). Recomputing it
  per step costs far less than one step of exact `AA` arithmetic. Hoisting it before the loop is a
  harmless second line.
* The `return_Cs` branch returns `None` in place of the quiver `R`, which is only built after the loop.
* Replacing `return …` by `break` would keep the return format unchanged. The program then evaluates `ok`
  on the current state. That is `False` whenever the cap is `≥ E`. Indeed, if `ok` were `True` there, the
  state would be obtuse, so the unpatched run would also stop there with `True`, and by Theorem 4 no entry
  of that run exceeds `E`.
* A sharper cap may be substituted for any given `(n,β)`, for example `10^14050` for `(5,3)` (`§6`,
  column E). In the loops this saves about 40–45% of the steps (§7).
* The check runs after each step, so the state never holds an entry above the cap for more than one step.
  Theorem 1 counts that step.

## 9. Status

**Proved here** (elementary, given the cited results):
* Theorem 1;
* Lemmas 1.1, 1.2, 2, 3, 6;
* Lemma 4 (from Lemmas `goods`, `heights` and Corollaries `slicechamber`, `intermediate`);
* Lemma 5 (Liouville in `K`);
* Theorem 2 (assembly), Corollaries 3 and 5, Theorem 4 (§5), Theorem 6;
* Lemma 9 (Appendix).

**Cited** (`writeup/acyclicity.tex` labels):
* `coxeter`, `perron` (with (H5)), `tits`, `dyer`, `soundness`, `seedorder`, `transport`, `axis`, M
  (through `slicechamber`, `intermediate`, `heights`), `slice`, `trace`, `scale`, `goods`, `sizes`,
  `liouville`, `lower`, `heights`, `caps` (conventions only), `depth` (with `fold`, `rays`), `P`, `swap`,
  `anyclass`, `select`, `gset`.
* From the project: `PROOF.md` (invariants, the Theorem at `Λ(B)` orders, the depth remark) and T-Lemma
  2.4(c), which is re-proved in Step 0.
* T§9.3 and T§10.2 for the certification of the loops D and E.

**Assumptions and gaps.**
* (S), the echelon normalization of Sage's `eigenvectors_left`, is assumed, as in T§0 and
  `TERMINATION-PROOF.md` §8. It is used for `λ_± ∈ Q(ρ)ⁿ` (Step 0, Step 5) and for the interval of `s̃`
  (Step 6). With an arbitrary real rescaling of `λ_±`, both Step 0 and Step 5 can fail.
* Lemma `heights` and the counting of Lemma `caps` are stated in the writeup for seed orders and are used
  here for frames. The writeup asserts this transfer (remark after Lemma `swap`; proof of Theorem
  `selectdecide`), and the proof of Lemma `heights` was re-read here: it uses only the frame properties,
  `(Q,σ) ∈ 𝒬(B)`, Corollary `slicechamber` and Lemma `lower`.
* Theorem 2(d) relies on the adjacent version of Theorem `depth` (`PROOF.md`, Remarks), whose single
  delicate case was re-checked here.
* Remark 3.1 (the answer at `O⁺` is `True`) is cited and only sketched. Nothing in the cap theorems
  depends on it.
* The growth figures of §7 are measurements, and the steps-to-cap figures are extrapolations.
* Nothing here is formalized in Lean.

**Self-check of the numbers.** `cap/sizes.py` implements exactly the formulas of §2. `binom(⌊R̄⌋+n, n)` is
evaluated as `R̄ⁿ/n!`, which is exact to many digits since `R̄` is huge. The step-5 constant `3` covers
`1 + s² ≤ 1 + 2^{1/4}`. `cap/closed_form_check.py` re-checks every inequality of Lemma 9.

`cap/frame_check.py` checks Steps 1–3 exactly on three mutation-acyclic examples of the writeup. It runs
the user's first-found descent, then uses the frame `θ` of the obtuse end (§5) and verifies:
* `U = MᵀVM` and `M⁻¹ = U⁻¹MᵀV`;
* every visited vector has nonnegative integer coordinates in the final basis, with `Σk ≤ H₀/h_min`;
* every entry is at most `R·G`;
* `G ≤ √(2Θ)A^{n−1}R_fr`.

All checks pass ("ALL CHECKS PASSED"). The actual sizes are tiny compared with the a priori ones:

| example (`writeup` §3.3, Prop. `lowerbound`) | `n` | `β` | steps | `R = H₀/h_min` | max entry | `log₁₀ R̄` | `log₁₀ E` |
|---|---|---|---|---|---|---|---|
| triangle `(11,−4,3)`, order `(1,2,3)` | 3 | 11 | 2 | 153 | 8 | 1513 | 1631 |
| rank-4 example, order `(1,3,2,4)` | 4 | 379 | 7 | 447 | 237 | 13 276 | 13 901 |
| triangle `b₀₁ = 12, b₁₂ = 2, b₂₀ = 10`, order `(0,1,2)` | 3 | 12 | 6 | 93 | 7 | 1549 | 1670 |

## Appendix. Lemma 9 (closed form): `E ≤ (nA)^{c(n)}`, `c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4`

Let `ℓ = ln(nA)`, with `n ≥ 3` and `A ≥ 2`. Then `ℓ ≥ ln 6`, `ln n ≤ ℓ − ln 2` and `ln A ≤ ℓ − ln 3`.

1. `ln Θ = ℓ + (n−1)ln A ≤ nℓ − (n−1)ln 3`. Hence `ln(2Θ) ≤ nℓ` and `ln(4Θ) ≤ nℓ`, since
   `(n−1)ln 3 ≥ ln 9 > ln 4`. So `ln(2√Θ) ≤ nℓ/2`, and also `ln κ₁ = ln(1+√(2Θ)) ≤ ln(2√Θ)` because
   `Θ ≥ 24`.
2. `(n−1)! ≤ n^{n−2}`, so `ln(n−1)! ≤ (n−2)ℓ`. Hence `ln X₁ ≤ (n−2)ℓ + (n−1)nℓ = (n²−2)ℓ`.
3. `ln(1/δ_*) = n ln(Θ+1) + ln(4n+2) ≤ n·nℓ + 2ℓ`, using `Θ+1 ≤ 2Θ` and `4n+2 ≤ (2n)² ≤ (nA)²`.
4. `ln(1/ξ_*) = (n−1)[2ln n + (n−1)ln A + 2ln X₁] ≤ (n−1)[ln n + ln Θ + 2ln X₁] ≤ (n−1)(2n²+n−3)ℓ
   = (2n³−n²−4n+3)ℓ`.
5. `ln A_Q* ≤ nℓ/2` and `ln(2Θ_Q*) = ln 2n + n ln A_Q* ≤ (1 + n²/2)ℓ`. So
   `ln X₂ ≤ (n−2)ℓ + (n−1)(n²/2+1)ℓ = (n³/2 − n²/2 + 2n − 3)ℓ`. Then
   `ln(1/ν_*) = 2(n−1)ln X₃ + ln X₄ ≤ 2n ln X₂ + 2(n−1)(1+n/2)ℓ + (2+n/2)ℓ = (n⁴ − n³ + 5n² − 4.5n)ℓ`.
6. `ln(1/h_*) = ln(1/δ_*) + ½[ln(1/ξ_*) + ln(1/ν_*)] ≤ (n⁴/2 + n³/2 + 3n² − 4.25n + 3.5)ℓ`.
7. `ln κ₁ⁿ ≤ n²ℓ/2` and `ln H_p = ln 2Θ + (n/2+1)ln X₁ ≤ (n³/2 + n² − 2)ℓ`. So
   `ln R₁ ≤ (n⁴/2 + n³ + 4.5n² − 4.25n + 1.5)ℓ`.
8. `ln Ḡ = ½ln(2Θ) + (n−1)ln A + ln R₁ ≤ (n⁴/2 + n³ + 4.5n² − 2.75n + 0.5)ℓ`.
9. `ln 3 ≤ 0.62ℓ` and `ln 3n ≤ ℓ + ln 1.5 ≤ 1.23ℓ`. So
   `F := ln 3n + ln Ḡ + 2 ln X₁ ≤ (n⁴/2 + n³ + 6.5n² − 2.75n − 2.27)ℓ`, and
   `ln E = ln 3 + 2ln X₁ + (n²+n−1)F + ln Ḡ`
   `≤ (n⁶/2 + 1.5n⁵ + 7.5n⁴ + 3.75n³ − 5.02n² − 2.27n − 0.61)ℓ < c(n)ℓ`. ∎

`cap/closed_form_check.py` evaluates every line for `n = 3,…,30` and `β` from 1 to `10^100` and finds no
violation. The ratio `ln E/(c(n)ℓ)` is at most 0.77 for `n = 3` and tends to 1 as `n` grows, because the
leading term `n⁶/2` is sharp. Also `c(n) ≤ 2n⁶` for `n ≥ 3`. By contrast, `(nA)^{n⁶}` is **not** an
upper bound for `n = 3`: `ln E/ℓ` reaches 1092 > 729 as `β → ∞`.
