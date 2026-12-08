# Kac's theorem (a)+(b): complete paper proof of the route S2–S6 (KAC agent)

Sources: [Kac80] V. G. Kac, Invent. Math. 56 (1980) 57–92; [Kac83] LNM 996, 74–108; [CB] Crawley-Boevey,
*Lectures on representations of quivers* (1992). Everything below is proved here from scratch (modulo
standard algebra in Mathlib); the steps that replace Kac's geometric arguments (his use of dimensions of
varieties for K6 and of the classification of tame quivers for multiples of isotropic roots) are new
elementary counting/linear-algebra arguments (§5).

## 0. Notation

`Q`: finite quiver on `{1..n}` without loops, arrows `a : s(a) → t(a)` (Lean: `B0 : Mat n`, `(B0 i j).toNat`
arrows `i → j`, zero diagonal). `k` a field. `Rep_β(k) = Π_a Mat_{β_{t(a)} × β_{s(a)}}(k)`, `R(β) = dim Rep_β =
Σ_a β_{s(a)} β_{t(a)}`, `GL_β(k) = Π_i GL_{β_i}(k)` acting by `(g·x)_a = g_{t(a)} x_a g_{s(a)}⁻¹`.
Euler form `⟨α,β⟩ = Σ_i α_iβ_i − Σ_a α_{s(a)}β_{t(a)}`, symmetrization `(α,β) = ⟨α,β⟩ + ⟨β,α⟩` (the symmetric
GCM: `(e_i,e_i) = 2`, `(e_i,e_j) = −#edges`), `q(β) = ⟨β,β⟩ = ½(β,β)`. So `Σ_i β_i² − R(β) = q(β)`.
`K = {α ∈ ℕⁿ∖0 : supp α connected, (α,e_i) ≤ 0 ∀ i}` (fundamental set), `Δ⁺_re = W·{e_i} ∩ ℕⁿ`,
`Δ⁺_im = W·K`, `Δ⁺ = Δ⁺_re ⊔ Δ⁺_im` (`Gabriel/KacRoots.lean`). For `β ∈ K`: `(β,β) = Σ β_i (β,e_i) ≤ 0`.
For reps `X,Y`: Ringel's complex `δ : C0 = ⊕_i Hom(X_i,Y_i) → C1 = ⊕_a Hom(X_{s(a)},Y_{t(a)})`,
`δ(f)_a = Y_a f_{s(a)} − f_{t(a)} X_a`; `Hom = ker δ`, `Ext¹ = coker δ`, so
`dim Hom(X,Y) − dim Ext¹(X,Y) = ⟨dim X, dim Y⟩`.
A *brick* is a rep with `End(X) = k·1`.

## 1. S2 (done, `Kac/IndecCount.lean`)
Over a finite field `F`, `I_α(F)` := number of isoclasses of indecomposables of dimension `α` depends only on
the underlying graph: classes of dimension `α` = `GL_α`-orbits (K1: orientation independent number);
Krull–Schmidt: classes ↔ multisets of indecomposable classes; strong induction on `α`.

## 2. S3: descent over finite fields; orientation independence over `\bar F_p`

Fix a prime `p`, `Ω` an algebraic closure of `F_p`. For `q = p^r` let `σ = σ_q : Ω → Ω, x ↦ x^q` (a field
automorphism) and `F_q = {x : x^q = x}` (a subfield with `q` elements: roots of the separable `X^q − X`).
Matrix reps over a subfield `K ⊆ Ω` are base-changed to `L ⊇ K` by inclusion of entries; `σ` acts on matrix reps
over `Ω` entrywise, preserving `≅`, `⊕`, indecomposability (σ bijective).

**Lemma A (fields of definition).** Every `x ∈ Ω` lies in some `F_{p^r}` (`F_p(x)` is a finite field of order
`p^r`, so `x^{p^r} = x`), and `F_{p^r} ⊆ F_{p^{rs}}`. Hence finitely many matrices over `Ω` have all entries in a
common `F_q`; every rep over `Ω` is isomorphic to a matrix rep defined over some `F_q`.

**Lemma B (coefficient splitting; Noether–Deuring for indecomposables).** Let `K ⊆ L` be subfields with
`[L:K] < ∞`, `ω_1 = 1, ω_2, …, ω_s` a `K`-basis of `L`, and `M, N` matrix reps over `K`.
(i) Every `F ∈ Hom_L(M_L, N_L)` is uniquely `Σ_k ω_k f_k` with `f_k ∈ Hom_K(M,N)` (expand the entries of `F` in
the basis; the intertwining equations are `K`-linear in the entries because `M`, `N` have entries in `K`).
Same for `C0`, `C1` and `δ`: `δ_L(Σ ω_k h_k) = Σ ω_k δ(h_k)`.
(ii) If `M` is a brick over `K` then `M_L` is a brick (each `f_k ∈ K·1`). If `D ∈ C1(M,M)` (over `K`) is not in
`im δ_K` then `D ∉ im δ_L` (compare `ω_1`-coefficients).
(iii) (trace trick) Let `M` be indecomposable over `K` and `F : M_L → N_L`, `G : N_L → M_L` with `G F = id`.
Write `F = Σ ω_k f_k`, `G = Σ ω_l g_l` and let `λ : L → K` be the `K`-linear coordinate of `ω_1`. Applying `λ`
entrywise to `Σ_{k,l} ω_kω_l g_l f_k = id` gives `Σ_{k,l} λ(ω_kω_l) g_l f_k = id` in `End_K(M)`, a local ring
(Fitting: `IsIndec.exists_isInv_of_sum_eq_id`), so some `g_l f_k` is invertible: `f_k` is a split mono `M → N`.
(iv) Consequently: if `M, N` are indecomposable over `K` with `M_L ≅ N_L` then `M ≅ N` (a split mono between
reps of the same dimension vector is bijective).

**Lemma C (Lang's theorem for `GL_m`).** For every `g ∈ GL_m(Ω)` there is `h ∈ GL_m(Ω)` with `σ(h) = h g`.
Equivalently, for `a ∈ GL_m(Ω)` the `σ`-semilinear bijection `Ψ(v) = a σ(v)` of `Ωᵐ` has a basis of fixed
vectors (`h` with rows/columns the fixed basis; precisely: `σ(h) = hg ⟺ σ(hᵀ) = gᵀhᵀ`, columns `v` of `hᵀ`
satisfy `σ(v) = gᵀ v`, i.e. `v = Ψ(v)` for `Ψ(v) = (gᵀ)⁻¹σ(v)`).
*Proof.* (1) A nonzero fixed vector exists: take `w ≠ 0`, let `U = span(w, Ψw, Ψ²w, …)`, of dimension `d ≥ 1`
with basis `w_j = Ψ^j w` (`j < d`) and `Ψ w_{d−1} = Σ_j c_j w_j`, `c_0 ≠ 0` (Ψ injective). A vector
`v = Σ x_j w_j` is fixed iff `x_0 = c_0 σ(x_{d−1})`, `x_j = σ(x_{j−1}) + c_j σ(x_{d−1})` (`1 ≤ j < d`); solving
recursively, all `x_j` are `q`-polynomials in `y = x_{d−1}` and the last equation becomes `P(y) = 0` with
`P(y) = c y^{q^d} + (lower q-power terms) − y`, `c = σ^{d−1}(c_0)·… ≠ 0`. `P(y)/y` has degree `q^d − 1 ≥ 1` and
nonzero constant term, so it has a (nonzero) root in `Ω`; then `v ≠ 0`. (2) Induction on `m`: with a fixed
`v_1 ≠ 0`, change basis so `v_1 = e_1`; then `Ψ` has block form `[[1, *],[0, Ψ']]`; take a fixed basis
`u'_2..u'_m` for `Ψ'`, lift to `u_k` with `Ψ u_k = u_k + c_k e_1`, and correct `u_k + d_k e_1` with
`d_k^q − d_k = −c_k` (solvable: `Ω` algebraically closed). The `m` fixed vectors are a basis. ∎

**Lemma D (descent of objects).** If a matrix rep `V` over `Ω` satisfies `σ(V) ≅ V` then `V ≅ V'` with `V'`
defined over `F_q`. *Proof.* Let `g ∈ GL_β(Ω)` with `g·V = σ(V)`; Lemma C gives `h_i` with `σ(h_i) = h_i g_i⁻¹`;
`V' = h·V` satisfies `σ(V') = σ(h)σ(V)σ(h)⁻¹ = h g⁻¹ (g V g⁻¹) g h⁻¹ = V'`, i.e. has entries in `F_q`. ∎

**Lemma E (restriction of scalars).** Let `L = F_{q^d}`, `U'` a matrix rep over `L` of dimension `β`, and
`Res U'` the rep over `F_q` of dimension `dβ` obtained by writing `L^{β_i} ≅ F_q^{dβ_i}` in a basis
`ω_1..ω_d` (entries `c ↦ ρ(c)` = regular representation). Then `(Res U')_Ω ≅ ⊕_{j<d} σ^j(U'_Ω)`.
*Proof.* With the Moore matrix `P = (σ^j(ω_k))_{j,k}` one has `P ρ(c) = diag(c, σ(c), …, σ^{d−1}(c)) P` for
`c ∈ L` (apply `σ^j` to `cω_k = Σ_l ρ(c)_{lk} ω_l`); `P` is invertible by Dedekind–Artin independence of the
distinct characters `σ^j|_L` (`j < d`). Conjugating by `I ⊗ P` vertexwise gives the claim. ∎

**Proposition F (σ-orbits).** Let `𝒩_β` be the set of isoclasses of indecomposable reps of dimension `β` over
`Ω`; `σ` permutes `𝒩_β`, every orbit is finite (Lemma A). Then isoclasses of indecomposable reps over `F_q` of
dimension `α` are in bijection with pairs `(d, O)`, `d | α`, `O` a `σ`-orbit of size exactly `d` in `𝒩_{α/d}`;
the rep `W` corresponds to `O` iff `W_Ω ≅ ⊕_{U ∈ O} U`.
*Proof.* (a) For an orbit `O = {U, σU, …, σ^{d−1}U}` of size `d`: by Lemma D, `U ≅ U'_Ω` with `U'` over `F_{q^d}`
(as `σ^d U ≅ U`); `W_O := Res U'` satisfies `(W_O)_Ω ≅ ⊕ O` (Lemma E). `W_O` is indecomposable: if
`W_O ≅ W_1 ⊕ W_2` over `F_q`, Krull–Schmidt over `Ω` writes `(W_1)_Ω ≅ ⊕_{j∈J} σ^jU` for a set `J ⊆ ℤ/d`
(the `σ^jU` are pairwise non-isomorphic); `(W_1)_Ω` is σ-invariant (defined over `F_q`), so `J + 1 = J`, so
`J = ∅` or `J = ℤ/d`. (b) Injectivity: if `(W_1)_Ω ≅ ⊕O ≅ (W_2)_Ω` then `W_1 ≅ W_2` by Lemma B(iv) (both
indecomposable, the isomorphism is defined over a finite field by Lemma A). (c) Every indecomposable `W` over
`F_q` is some `W_O`: let `U` be an indecomposable summand of `W_Ω` and `O` its orbit. Over a finite `L ⊇ F_{q^d}`
over which everything is defined, `U` is a summand of `W_L` and of `(W_O)_L`; so there are `F : W_L → (W_O)_L`,
`G : (W_O)_L → W_L` with `GF = e` the idempotent of `U` in `End(W_L)`. Write `F = Σω_k f_k`, `G = Σ ω_l g_l`
(Lemma B(i)). If all `g_l f_k` lay in `J = rad End_{F_q}(W)` (= non-units; nilpotent ideal, `J^N = 0`, finite
local ring), then `e ∈ J ⊗ L` would be nilpotent, so `e = 0`, absurd. So some `g_l f_k` is a unit, `W` is a
summand of `W_O`, and `W ≅ W_O` as `W_O` is indecomposable. ∎

**Definition.** `N_β(q) := #{c ∈ 𝒩_β : σ_q(c) = c}` (finite: by Lemma D each such class is defined over
`F_q`).

**Theorem G.** (i) `I_α(F_q) = Σ_{d | α} P_d(α/d, q)/d`, where `P_d(β,q)` = number of `c ∈ 𝒩_β` of exact
`σ_q`-period `d`, and `Σ_{d | e} P_d(β,q) = N_β(q^e)` (since `σ_q^e = σ_{q^e}`). (ii) For quivers `Q, Q'` with
the same underlying graph, `N^Q_α(p^r) = N^{Q'}_α(p^r)` for all `α, r`. (iii) For all `α, N`: "there are `N`
pairwise non-isomorphic indecomposables of dimension `α` over `Ω`" holds for `Q` iff it holds for `Q'`.
*Proof.* (i) Proposition F. (ii) Strong induction on `α`: in (i) the `d = 1` term is `P_1(α,q) = N_α(q)`; the
`d ≥ 2` terms are determined recursively (`P_d = N(q^d) − Σ_{e|d, e<d} P_e`) by the `N_{α/d}(q^e)`, `α/d < α`,
equal by induction; `I_α(F_q)` is orientation independent (§1). (iii) `⇐`: if `N_α(q) ≥ N` there are `N`
classes. `⇒`: `N` classes have representatives over a common `F_q` (Lemma A), all `σ_q`-fixed, so
`N_α(q) ≥ N`. Apply (ii). ∎

## 3. S4: transfer to every algebraically closed field

For fixed `Q, α, N` the statements
* `Φ_{≥N}`: there exist `N` pairwise non-isomorphic indecomposable reps of dimension `α`,
are first-order sentences in the language of rings: a rep is a tuple of `R(α)` variables; "indecomposable" is
`∀ e (e an idempotent endomorphism, i.e. polynomial equations e_t x_a = x_a e_s, e_i² = e_i) → (e = 0 ∨ e = 1)`;
"`x ≅ y`" is `∃ g, Π_i det g_i ≠ 0 ∧ g_t x_a = y_a g_s`. (For `α = 0` there is no indecomposable.) By
completeness of `ACF_p` (Mathlib `FirstOrder.Field.ACF_isComplete`) a sentence true in `\bar F_p` holds in every
algebraically closed field of characteristic `p`; by the Lefschetz principle
(`ACF_zero_realize_iff_infinite_ACF_prime_realize`) a sentence true in `\bar F_p` for all `p` holds in every
algebraically closed field of characteristic 0. Kac's statements (a), (b), "infinitely many" are, for each
`α`, conjunctions/negations of the `Φ_{≥N}` (`(a)`: `Φ_{≥1} ↔ α ∈ Δ⁺`; `(b)`: `¬Φ_{≥2}` for real `α`;
infinitely many: `Φ_{≥N}` for all `N`). So it suffices to prove them over `Ω = \bar F_p` for every `p`.

## 4. S5: indecomposable ⇒ root (over `Ω`; uses Theorem G(iii) with `N = 1`)

Let `V` be indecomposable of dimension `α` (so `α ≠ 0`, supp α connected: a disconnected support splits `V`).
Induction on `ht α`. If `(α,e_i) ≤ 0 ∀ i`, `α ∈ K ⊆ Δ⁺_im`. Otherwise pick `i` with `(α,e_i) > 0`. If `α = e_i`,
it is a real root. Otherwise reorient `Q` to `Q'` with `i` a sink (same graph); by G(iii) there is an
indecomposable of dimension `α` for `Q'`; BGP (`indecDim_reflect`, step (3)) gives an indecomposable of
dimension `s_iα = α − (α,e_i)e_i` for `σ_iQ'` (same graph), `ht(s_iα) < ht α`; by induction `s_iα ∈ Δ⁺`, so
`α = s_i(s_iα) ∈ Δ⁺` (`KMPosRoot.reflect`; `s_iα ≠ e_i` since `s_ie_i = −e_i`). ∎

## 5. S6: root ⇒ indecomposable; uniqueness for real roots; infinitely many for imaginary roots

### 5.1 Kac's lemma (elementary form)
**Lemma 5.1.** Let `α ∈ K` and `0 ≤ β ≤ α` (componentwise). Then `(β, α−β) ≤ 0`; and if `β ∉ ℚα` then
`(β, α−β) < 0`.
*Proof.* Let `S = supp α`, `t_i = β_i/α_i ∈ [0,1]` (`i ∈ S`; `β_i = 0` off `S`), `c_ij = (e_i,e_j)α_iα_j`
(symmetric, `c_ij ≤ 0` for `i ≠ j`), `r_i = Σ_j c_ij = α_i(e_i,α) ≤ 0`. Then
`(β, α−β) = Σ_{i,j∈S} c_ij t_i(1−t_j) = Σ_i r_i t_i(1−t_i) + ½ Σ_{i≠j} c_ij (t_i−t_j)²`
(expand: `½Σ_{i≠j}c_ij(t_i²+t_j²) = Σ_i t_i²(r_i − c_ii)`). Both sums are `≤ 0`. If `β ∉ ℚα` the `t_i` are not
all equal, so (S connected) some edge `i — j` of `S` has `t_i ≠ t_j`, contributing `c_ij(t_i−t_j)² < 0`. ∎

**Corollary 5.2.** If `β ∈ K` is primitive (no `d ≥ 2` divides all `β_i`) and `0 < γ < β` then
`(γ, β−γ) ≤ −1` (`γ = (a/b)β` in lowest terms with `b ≥ 2` would force `b | β_i ∀ i`). Also `q(β) ≤ 0`.

### 5.2 Counting bricks over `F_q`
Let `F` be a finite field, `|F| = q`, `β ∈ ℕⁿ`, `G = GL_β(F)`, `X = Rep_β(F)` (`|X| = q^{R}`, `R = R(β)`).
For `φ = (φ_i) ∈ Π_i Mat_{β_i}(F)` let `Y_φ = {x : φ ∈ End x} = {x : x_a φ_{s(a)} = φ_{t(a)} x_a ∀ a}`, so
`|Y_φ| = Π_a |C(φ_{s(a)}, φ_{t(a)})|` with `C(A,B) = {M : BM = MA}`.
Rank vector of `φ`: `(rank φ_i)_i`. Write `γ' = β − γ`, `|β| = Σβ_i`.

**Lemma 5.3 (factorization counts).** Let `m ≥ r`. (i) Every `N ∈ Mat_m(F)` of rank `r` is `N = AB` with
`A ∈ Mat_{m×r}` of rank `r` (injective) and `B ∈ Mat_{r×m}` (rank factorization). If `N² = N` then `BA = I_r`;
if `N² = 0` then `BA = 0` (cancel the injective `A` on the left and the surjective `B` on the right).
(ii) For fixed injective `A`, `{B : BA = 0}` has `q^{r(m−r)}` elements (`B ↦ BA` is onto `Mat_r`), and
`{B : BA = I}` is a coset of it. (iii) The map `(A,B) ↦ AB` on `{A injective}` has fibres of size `≥ |GL_r|`
(`(Ag, g⁻¹B)`, `g ∈ GL_r`, are distinct). Hence, with `|GL_r| ≥ q^{r²}/2^r` (`q^r − q^k ≥ q^{r−1}(q−1) ≥ q^r/2`):
`#{e = e², rank r} ≤ 2^r q^{2r(m−r)}` and `#{N : N² = 0, rank r} ≤ 2^r q^{2r(m−r)}`.

**Lemma 5.4 (intertwiner dimensions).** Let `A ∈ Mat_m`, `B ∈ Mat_{m'}` of ranks `r, r'`.
(i) If `A² = A`, `B² = B`: `dim C(A,B) ≤ rr' + (m−r)(m'−r')` (`M ∈ C(A,B)` maps `im A → im B`,
`ker A → ker B`, and is determined by these restrictions as `Fᵐ = im A ⊕ ker A`).
(ii) If `A² = 0`, `B² = 0`: `dim C(A,B) ≤ (m−r)(m'−r') + rr'`. Restriction `Φ : M ↦ M|_{ker A}` maps
`C(A,B)` into `{f : ker A → ker B, f(im A) ⊆ im B}`, of dimension `rr' + (m−2r)(m'−r')`; `ker Φ` consists of
`M = L∘A` with `L : im A → ker B` (from `BLA = LA² = 0`), of dimension `≤ r(m'−r')`. Sum:
`rr' + (m−2r)(m'−r') + r(m'−r') = (m−r)(m'−r') + rr'`.

**Exponents.** Counting pairs `(x, φ)` with `φ ∈ End x`:
* `T1_γ = {x : End x has an idempotent of rank vector γ}`: `|T1_γ| ≤ Σ_{e} |Y_e| ≤ Π_i 2^{γ_i}
  q^{2γ_iγ'_i} · q^{Σ_a (γ_sγ_t + γ'_sγ'_t)} = 2^{|γ|} q^{R + (γ,γ')}`.
* `T2_γ = {x : End x has ψ ≠ 0, ψ² = 0, rank vector γ}` (then `2γ ≤ β`, `γ ≠ 0`): each such `x` has the
  `q − 1` elements `λψ`, so `|T2_γ| ≤ (q−1)⁻¹ Σ_ψ |Y_ψ| ≤ (q−1)⁻¹ 2^{|γ|} q^{Σ_i 2γ_iγ'_i + Σ_a(γ'_sγ'_t +
  γ_sγ_t)} = (q−1)⁻¹ 2^{|γ|} q^{R + (γ,γ')}`.
(`R + (γ,γ') = Σ_a(γ_sγ_t + γ'_sγ'_t) + 2Σ_iγ_iγ'_i`, expand `R = Σ_a (γ+γ')_s(γ+γ')_t`.)

**Proposition 5.5 (non-bricks).** Let `β` be primitive, `x ∈ Rep_β(F)`, `End x ≠ F·1`. Then `End x` contains
an idempotent `≠ 0, 1` or a nonzero `ψ` with `ψ² = 0`.
*Proof.* If no nontrivial idempotent, `x` is indecomposable (`x ≠ 0` as `β ≠ 0`) and by Fitting every
endomorphism is nilpotent or invertible. A nonzero nilpotent `φ` with `φ^k ≠ 0 = φ^{k+1}` gives `ψ = φ^k`.
Otherwise `D = End x` is a finite division ring `≠ F`; for `t ∈ D ∖ F`, `L = F[t]` is a finite commutative domain,
a field with `|L| = q^d`, `d ≥ 2`; each `F^{β_i}` is an `L`-vector space (via `t_i`), so `q^{β_i} = q^{d m_i}`
and `d | β_i` for all `i`, contradicting primitivity. ∎

**Theorem 5.6.** Let `β ∈ K` be primitive, `C(β) = 2·Π_i(β_i+1)·2^{|β|}`. If `q ≥ 2C(β)` then at least `q^R/2`
points of `Rep_β(F)` are bricks, and there are at least `(q−1)/2` isoclasses of bricks of dimension `β`.
*Proof.* Non-bricks lie in `⋃_{0<γ<β} T1_γ ∪ ⋃_{0<γ, 2γ≤β} T2_γ` (5.5); in both cases `0 < γ < β`, so each
set has `≤ 2^{|β|}q^{R−1}` points by Cor. 5.2; so at most `C(β)q^{R−1} ≤ q^R/2` non-bricks.
A brick has stabilizer `F^*·1` in `G`, so its orbit has `|G|/(q−1) ≤ q^{Σβ_i²}/(q−1)` points; the number of
brick orbits is `≥ (q^R/2)(q−1)/q^{Σβ_i²} = (q−1)q^{−q(β)}/2 ≥ (q−1)/2` as `q(β) ≤ 0`. ∎

### 5.3 The tower lemma (any field `k`)
Let `V` be a brick of dimension `β` and `D ∈ C1(V,V) ∖ im δ` (exists when `dim Ext¹(V,V) = 1 − q(β) ≥ 1`,
e.g. `β ∈ K`). For `m ≥ 1` let `E_m` have spaces `V_i ⊗ k[t]/(t^m)` (i.e. `V_i^m`, coefficients of
`1, t, …, t^{m−1}`) and arrows `E_a = V_a ⊗ 1 + D_a ⊗ t`.
**Lemma 5.7.** (a) `τ = 1 ⊗ t ∈ End E_m`, `τ^m = 0 ≠ τ^{m−1}`; `F^j = τ^jE_m` are subreps, `F^1 ≅ E_{m−1}`,
`E_m/F^1 ≅ V`, the socle map `v ↦ v t^{m−1}` is a monomorphism `V → E_m`.
(b) `dim Hom(V, E_j) = 1` for all `j ≥ 1`.
(c) `dim Hom(E_j, E_m) ≤ j`; in particular `dim End E_m ≤ m`.
(d) `End E_m = k[τ] ≅ k[t]/(t^m)`; `E_m` is indecomposable, of dimension `mβ`.
(e) `E_m/(rad End E_m)E_m ≅ V`; hence `E_m(V,D) ≅ E_m(V',D')` implies `V ≅ V'`.
(f) For a field extension `L/k` with `V_L` a brick and `D_L ∉ im δ_L` (Lemma B(ii) for finite extensions of
finite fields), `(E_m)_L = E_m(V_L, D_L)` is indecomposable.
*Proof.* (a) direct. (b) `j = 1`: `End V = k`. For `j ≥ 2`, `0 → F^1 → E_j → V → 0` (`p` = constant
coefficient) and left exactness give `dim Hom(V,E_j) ≤ dim Hom(V,E_{j−1}) + dim im(p_*)`. If `f : V → E_j` had
`p f = λ·id`, `λ ≠ 0`, normalize `λ = 1` and reduce mod `t²`: `f'(v) = v + h(v)t` with `h_i ∈ End V_i`; the
intertwining condition is `V_a v + (V_a h + D_a)v t = V_a v + h V_a v t`, i.e. `D = −δ(h)`, contradiction.
So `p_* = 0` (as `Hom(V,V) = k`) and `dim Hom(V,E_j) ≤ 1`; the socle map gives `≥ 1`. (c) `0 → F^1 ≅ E_{j−1} →
E_j → V → 0` and left exactness of `Hom(−,E_m)`: `dim Hom(E_j,E_m) ≤ dim Hom(V,E_m) + dim Hom(E_{j−1},E_m)
≤ 1 + (j−1)`. (d) `1, τ, …, τ^{m−1}` are linearly independent (apply to `v ⊗ 1`, `v ≠ 0`), so by (c)
`End E_m = k[τ]`, a local ring whose idempotents are `0, 1`. (e) `rad End E_m = τk[τ]`, `(rad)E_m = τE_m = F^1`;
an isomorphism `E ≅ E'` conjugates `End E` onto `End E'`, hence radicals and `(rad)E` onto `(rad)E'`.
(f) is (d) over `L`. ∎

### 5.4 The fundamental set
**Theorem 5.8.** Let `α ∈ K`, `α = mβ` with `β` primitive (then `β ∈ K`). For every finite field `F` with
`q = |F| ≥ 2C(β)` there are at least `(q−1)/2` pairwise non-isomorphic reps of dimension `α` over `F` that stay
indecomposable and pairwise non-isomorphic over `Ω` (when `F ⊆ Ω`).
*Proof.* Theorem 5.6 gives `≥ (q−1)/2` non-isomorphic bricks `V` of dimension `β`; `dim Ext¹(V,V) =
1 − q(β) ≥ 1` gives `D`; take `E_m(V,D)` (5.7(d)). Over `Ω`: an idempotent or isomorphism is defined over a
finite `L ⊇ F` (Lemma A); `(E_m)_L` is indecomposable by 5.7(f)+Lemma B(ii); if `E_m(V)_L ≅ E_m(V')_L` then
`V_L ≅ V'_L` (5.7(e) over `L`), so `V ≅ V'` by Lemma B(iv). ∎
So for `α ∈ K`, every `N` and every `p`: there are `≥ N` pairwise non-isomorphic indecomposables of dimension
`α` over `Ω = \bar F_p` (take `q = p^r` large).

### 5.5 Reflections and the final assembly over `Ω`
Write `Φ_{≥N}(Q, α)` for "≥ N pairwise non-isomorphic indecomposables of dimension `α` for `Q` over `Ω`"; by
G(iii) it depends only on the graph. BGP (`indecDim_reflect_iff`, `iso_of_Sp_iso`, `exists_Sp_iso`): for `i` a
sink of `Q` and `α ≠ e_i`, isoclasses of indecomposables of dimension `α` for `Q` ↔ those of dimension
`s_iα` for `σ_iQ`. Hence `Φ_{≥N}(Γ, α) ⟺ Φ_{≥N}(Γ, s_iα)` for `α, s_iα ∈ ℕⁿ`, `α ≠ e_i` (graph `Γ`).
* **Imaginary roots.** `α ∈ Δ⁺_im`: `KMPosRoot.reduce`/`eq_of_antidom` give a chain of simple reflections
  `α = s_{i_1}⋯s_{i_k}β`, `β ∈ K`, through positive imaginary roots (never `e_i`). 5.4 gives `Φ_{≥N}(β)` for
  all `N`, hence `Φ_{≥N}(α)` for all `N`: infinitely many indecomposables, in particular (a).
* **Real roots.** Induction on height: `α = e_i`: the simple rep, and any rep of dimension `e_i` is simple, so
  exactly one class. `α ∈ Δ⁺_re`, `α ≠ e_i ∀ i`: some `(α,e_i) > 0` (else `α ∈ K`, but `q(α) = 1 > 0`), and
  `s_iα ∈ Δ⁺_re` has smaller height; `Φ_{≥1}(s_iα) ∧ ¬Φ_{≥2}(s_iα)` transfers to `α`.
* **Non-roots.** S5.
Together with §3 this proves Kac's theorem (a), (b) and the infinitude for imaginary roots over every
algebraically closed field. ∎

## 6. Formalization map (as built, `lean/QuiverMutation/Kac/`, namespace `QuiverMutation.KacThm`)
`IndecCount` (§1) · `Fields` (Ω, σ_q, F_q, Lemma A) · `MatRep` (matrix reps) · `BaseChange` (Lemma B) ·
`Lang` (Lemmas C, D) · `ClassOps` (class sums/base change; replaces Lemma E: F2 applies descent to ⊕ of an
orbit) · `Orbits` (Prop. F) · `Count` (Thm G) · `Reflect`, `Assembly` (§4, §5.5) · `KacLemma` (5.1–5.2) ·
`LinCount` (5.3–5.4) · `NonBrick` (5.5) · `BrickCount` (5.6) · `Tower` (5.7) · `Fund` (5.8, `kac_omega`) ·
`Transfer` (§3, `kac_theorem`, `kac_theorem_rep`).
