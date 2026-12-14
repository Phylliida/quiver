# One frozen vertex: the labelled ice orbit has the degree of the word problem

Complete proof (agent ICEC, 2026-12-12) of the theorem behind `ICE.md` §§1–5, in the precise form
that is to be formalized in `lean/QuiverMutation/IceComp/`. Exact-arithmetic checks:
`check_icec.py` (this folder). Errors and gaps found in `ICE.md` are listed in §10.

## 0. The theorem

A *finite presentation* is `P = (k, R)`: `k` letters `a_1..a_k`, `R` a finite list of words over
them (`WordProblem.Word k`); `G = G_P = ⟨a | R⟩`, `WP(P) = {u : u = 1 in G}`.
Mutation (`gmutate`): `μ_k(B)_{ij} = −B_ij` if `k ∈ {i,j}`, else
`B_ij + (B_ik|B_kj| + |B_ik|B_kj)/2`. For an index `f`,
`IceReach f B C :⟺ ∃ ks, f ∉ ks ∧ μ_ks(B) = C` (`Tang.IceSlice.IceReach`).

**Theorem A.** There is a computable (indeed primitive recursive) map `P ↦ (n_P, B_P)`,
`B_P` a skew-symmetric integer `n_P × n_P` matrix, `f_P := n_P − 1` (last index), such that for
**every** finite presentation `P`

    {C ∈ ℤ^{n_P×n_P} : IceReach f_P B_P C}  ≡_T  WP(P).

Lean form: `TuringEquivalent (chiP (IceReach f_P B_P)) (chiP (IsTrivial R))` with `CEFam.chiP`.
The target `C` is arbitrary; the reductions are not uniform in `P` (two finite tables are
hard-coded, §8.4, §7.3), the construction is.

*Decisions.* (i) The statement must be uniform in `P` (a fixed universal presentation only gives the
degree `0'`); the construction is uniform, which is what a Σ⁰₃ corollary needs. (ii) The relabelled
version (ICE §5 end) is **not** in scope; it needs extra weights `c_ij` and a rigidity argument.
(iii) The Σ⁰₃-completeness corollary needs Boone's uniform degree theorem (c.e. index `e` ↦
finite presentation with `WP ≡_T W_e`, uniformly). It is not in the library (only the many-one
Novikov–Boone theorem `WordProblem.novikovBoone`), so the corollary is out of reach here; with that
theorem it follows exactly as in `CEFam/IndexSet.lean`.

## 1. Gram model of mutation

**Lemma 1.1.** Let `ω` be an alternating bilinear form on a ℤ-module `V`, and `c_v ∈ V` with
`B_vw = ω(c_v,c_w)`. Define `c'_k = −c_k` and, for `w ≠ k`, `c'_w = c_w + [B_kw]_+ c_k`. Then
`μ_k(B)_vw = ω(c'_v,c'_w)`. Note `c_w + B_kw c_k = T_{c_k} c_w` where `T_c z := z + ω(c,z) c`
is an `ω`-isometry (a transvection; `T_{−c} = T_c`).

*Proof.* Entries at `k`: `ω(c'_w, −c_k) = −B_wk − [B_kw]_+ ω(c_k,c_k) = −B_wk`. For `v,w ≠ k`:
`ω(c'_v,c'_w) = B_vw + [B_kw]_+ B_vk + [B_kv]_+ B_kw`. With `p = B_vk`, `q = B_kw`, this is
`B_vw + [q]_+ p + [−p]_+ q`, which equals `(p|q|+|p|q)/2` in all four sign cases
(`p,q>0`: `pq`; `p,q<0`: `−pq`; mixed: `0`). ∎

## 2. The construction

### 2.1 The group `J`, the free group `F`, the list `T`, the extension `E`

Index set `Ω = {0, 0', 1, …, k}`; `B₀ := G × ℤ^Ω` (basis `e_ω`). The **cyclic list**
`D := (d_0, d_{0'}, d_1, d'_1, …, d_k, d'_k)`, `d_ω := (1, e_ω)`, `d'_i := (a_i, e_i)`; all have
infinite order. `J` is `B₀` with one involution `s_d` adjoined per `d ∈ D` with `s_d d s_d = d⁻¹`
(the tree of groups with centre `B₀` and leaves `D∞ = ⟨d⟩ ⋊ ⟨s_d⟩` amalgamated over `⟨d⟩`).
The **letters** are the `N := 2|D| = 4k+4` involutions `σ_d := s_d`, `σ'_d := s_d d`; then
`d = σ_d σ'_d`, and `s_d d s_d = d⁻¹` is a consequence of `σ_d² = σ'_d² = 1`. Hence

    J = ⟨σ | σ² (all letters), [d_ω, d] (ω ∈ Ω, d ∈ D), r(α) (r ∈ R)⟩,   α_i := d'_i d_i⁻¹,

with every `d` replaced by its two-letter word. (The `d_ω` are central, `α_i ↦ (a_i,0)`, so the
`D`-generated group with these relators is `G × ℤ^Ω`.) Call this relator list `R_J`.

`F` is free on the letters; `θ : F → F` inverts each letter. The list

    T := (letters) ++ R_J ++ [q·r : q letter, r ∈ R_J]

(words over the letters), `N := ⟨⟨θ(t)t : t ∈ T⟩⟩ ⊴ F`, `E := F/N`, `M := ⟨(t,t⁻¹) : t ∈ T⟩ ≤ F×F`.
The distinguished element `x := σ_{d_0} σ_{d_{0'}}`, and for a `G`-word `u` the word
`ι(u) ∈ F` substitutes `a_i ↦ α_i` (as letters: `σ_{d'_i}σ'_{d'_i}σ'_{d_i}σ_{d_i}`).

### 2.2 The `SL₂(ℤ)` data

Order the letters so that the first three are `σ_{d_0}, σ'_{d_0}, σ_{d_{0'}}`, and send the `j`-th
letter (`j ≥ 1`) to `γ_j := U^j V U^{−j} = [[1+16j, −64j²],[4, 1−16j]]` (`Tang.gmat`),
`U = [[1,4],[0,1]]`, `V = [[1,0],[4,1]]`; `φ : F → SL₂(ℤ)` is the induced homomorphism. On
`M₂(ℤ)` put `β(Y,Z) := tr(adj(Y) Z)` (symmetric, `β(Z,Z) = 2 det Z`, nondegenerate). The
**normals** are `g_0 := 1` and `g_l := φ(T_l)` (`l = 1..|T|`); `m := 1 + |T|` (≥ 2; in fact ≥ 9).

    A_ij := β(g_i,g_j),   X := [[−1,1],[−1,1]] = d ρ,  d = (1,1)ᵀ, ρ = (−1,1),   x⁰_i := β(X, g_i).

Facts: `A_ii = 2`; `A_ij ≡ 2 (mod 16)` (for `g,h ∈ Γ(4)`, `adj(g)h = I+4Z` with `det = 1`, so
`tr Z = −4 det Z` and `tr = 2 − 16 det Z`); `adj(X) = −X` so `s(X) = X` for `s(Z) := −adj Z`.

### 2.3 Block data and base matrices

    ε = (+,+,+,+,−,−,−,−),  u = (1,1,−1,−1,1,1,−1,−1),  h = (1017,985,1003,999,1009,993,1015,987),
    w := Dh,  ũ := Du,  D := diag(ε),  H := 1017 = max h,  h_min := 985.

Identities (Part A of the script): `hᵀDh = hᵀDu = uᵀDu = 0`, `1ᵀDh = 1ᵀDu = 0`, `hᵀu = 0`,
`uᵀu = 8`, `h ≡ u (mod 4)`, `h` odd and pairwise distinct, and

    (P)  Σ_{a∈S} ε_a h_a² ≠ 0  for every S ⊆ {1..8}, 0 < |S| < 8   (254 subsets; min |·| = 120).

Write `μ(n) := Σ_a n_a h_a²` for `n ∈ ℤ⁸`. Constants: `V := max_{i≠j} |A_ij|`,
`L := 2·10^18·(V+1)` (even), `λ := L + 1/2`, `δ := 1/(100H)`, `C := 32(H+1)`.

For `i ≠ j` and `a,b ∈ {1..8}` put

    M_ij(a,b) := λ h_a h_b − (A_ij/4) u_a u_b = ((4L+2) h_a h_b − A_ij u_a u_b)/4  > 0,

an even integer (mod 8: `(4L+2)h_ah_b ≡ 2h_ah_b ≡ 2u_au_b ≡ A_ij u_a u_b`, using `L` even,
`h ≡ u (4)`, `A ≡ 2 (16)`). A **base matrix** with orientation `o` (`o_ij = −o_ji = ±1`, `i ≠ j`)
and data `x ∈ ℤ^m` is the `(8m+1)`-square matrix, principal indices `ia` (`i ∈ [m]`, `a ∈ [8]`),
last index `f`:

    Base(o,x)_{ia,jb} = o_ij ε_a ε_b M_ij(a,b)  (i ≠ j),   0 (i = j),
    Base(o,x)_{f,jb} = x_j u_b,   Base(o,x)_{jb,f} = −x_j u_b,   Base(o,x)_{ff} = 0.

Equivalently the `(i,j)` block is `o_ij(λ w wᵀ − (A_ij/4) ũ ũᵀ)`. Finally
`B_P := Base(o⁰, x⁰)` with `o⁰_ij = +1` for `i < j`, `n_P = 8m+1`. Everything here is computable
(primitive recursive) from `P`.

## 3. Whole-block moves

For a block `i` write `μ_{[i]}` for the 8 mutations at `i1..i8` (any order, see below).

**Lemma 3.1 (block lemma).** `μ_{[i]} Base(o,x) = Base(o',x')` with `o'_jl = −o_jl` if
`i ∈ {j,l}`, `o'_jl = o_jl` otherwise, and `x'_j = x_j − A_ij x_i` (all `j`, so `x'_i = −x_i`).

*Proof.* Entries inside block `i` are `0`; a mutation at `ia` changes entries of row `ib`
(`b ≠ a`) by `corr(B_{ib,ia}, ·) = 0`, so rows of block `i` keep their values (up to the sign flip
of the pivot row itself) during the 8 steps, and the steps commute (`μ_kμ_l = μ_lμ_k` when
`B_kl = 0`). Hence the total change of an entry `(y,z)`, `y,z ∉ block i`, is
`Σ_a corr(B_{y,ia}, B_{ia,z})` evaluated on the **original** matrix, and entries meeting block `i`
are negated.

*Principal entries* (`y = jb`, `z = lc`, `j,l ≠ i`, possibly `j = l`):
`B_{y,ia} = o_ji ε_b ε_a M_ji(b,a)`, `B_{ia,z} = o_il ε_a ε_c M_il(a,c)`. Their signs agree iff
`o_ji ε_b = o_il ε_c`, independently of `a`. If they disagree all corrections vanish; if they agree
the sum is `o_ji ε_b Σ_a ε_a M_ji(b,a) M_il(a,c) = o_ji ε_b (M_ji D M_il)_{bc} = 0`, because
`M_ji D M_il` is a combination of `h hᵀDh hᵀ, h hᵀDu uᵀ, u uᵀDh hᵀ, u uᵀDu uᵀ`, all `0`.

*Data row* (`y = f`, `z = jb`, `j ≠ i`): `corr(p,q) = (p|q| + |p|q)/2` with `p = x_i u_a`,
`q = o_ij ε_a ε_b M_ij(a,b)`, `|q| = M_ij(a,b)`, `|p| = |x_i|`. Summing over `a`:
`(x_i (uᵀM_ij)_b + |x_i| o_ij ε_b (1ᵀ D M_ij)_b)/2`. Now `1ᵀDM_ij = 0` and
`uᵀM_ij = λ(uᵀh)hᵀ − (A_ij/4)(uᵀu)uᵀ = −2A_ij uᵀ`, so the change is `−A_ij x_i u_b`. Entries
`(f, ia)` are negated: `−x_i = x_i − A_ii x_i`. The entry `(f,f)` stays `0`. ∎

So whole-block words `β ∈ [m]*` act on `(o,x)`: `x ↦ R_β x` with the row reflections
`R_i x := x − x_i A_{i,·}` (`Tang.rowRefl A i`), and `o ↦ o ⊙ τ(π(β))` where `π(β) ∈ (ℤ/2)^m`
counts letters mod 2 and `τ(π)_jl = (−1)^{π_j+π_l}`. **BlockReach**`(X) :⟺ ∃β, μ_β(B_P) = X`.

## 4. Vectors, the free product tree, and the evaluation lemma

Fix a base matrix `X₀ = Base(o,x)`; only its principal part `P₀` matters in §§4–5 (the principal
part of `μ_k B` depends only on the principal part of `B` when `k ≠ f`). Let `V = ℤ^{8m}` with
basis `e_v`, `ω(y,z) := yᵀ P₀ z`, `T_v := T_{e_v}`. Since `ω(e_{ia}, e_{ib}) = 0`, the `T_{ia}`
(`a = 1..8`) commute, and `Γ := *_{i=1}^m H_i`, `H_i = ℤ⁸`, acts on `V` by `T_i(n) z := z + Σ_a n_a
ω(e_{ia},z) e_{ia}`. Elements of `H_i` fix every `e_{ia'}` (`ω(e_{ia},e_{ia'}) = 0`).

**Evaluations.** For `z ∈ V` and a block `i` put `E_i(z) := (ω(e_{ia},z))_a`. Writing `z_j ∈ ℤ⁸`
for the block-`j` part of `z`,

    E_i(z) = λ Φ_i(z) w − Ψ_i(z) ũ,   Φ_i(z) := Σ_{j≠i} o_ij wᵀz_j,   Ψ_i(z) := Σ_{j≠i} o_ij (A_ij/4) ũᵀz_j   (4.1)

exactly (the `(i,j)` block of `P₀` is `o_ij(λ w wᵀ − (A_ij/4) ũ ũᵀ)`). `T_i(n)` adds
`n ⊙ E_i(z)` to the block-`i` part of `z`.

**States.** A *configuration* assigns to each principal vertex `v` (of type `t(v)` = its block) a
sign `s_v` and `g_v ∈ Γ`; its vector is `c_v := s_v g_v e_v` and its *location* the coset
`g_v H_{t(v)}` (which determines `g_v e_v`). The configuration *represents* a principal matrix `B`
if `B_vw = ω(c_v,c_w)`. Initially `s ≡ 1`, `g ≡ 1` represents `P₀`. Mutation at `k` (Lemma 1.1):
`s_k ↦ −s_k`, and every `w` with `B_kw > 0` gets `g_w ↦ (g_k T_k g_k⁻¹) g_w` (an element of `Γ`;
its operator is `T_{c_k}`); the new configuration represents `μ_k B`. A mutation does not move the
location of its pivot. Vertices at one location have `ω = 0` between them. A **packet** is the set
of vertices at one location.

**The tree.** The bipartite graph with vertex set `Γ ⊔ ⨆_i Γ/H_i`, `g — gH_i`, is a tree (reduced
words in the free product; Mathlib `Monoid.CoprodI.Word`). We only use the following algebraic
facts. For a *block node* `p = gH_i` and a location `y = g_yH_j ≠ p`, write the reduced word of
`g⁻¹g_y` as `h_y · x_y · (tail in H_j)` with `h_y ∈ H_i` (possibly `1`), `x_y` not starting with
type `i` and not ending with type `j`. `n_y := h_y ∈ ℤ⁸` is the **arm** of `y` at `p`, and the
syllables of `x_y` are the **letters of the chord** `p→y` (independent of the coset
representatives). For two locations `y ≠ z` the chord `y→z` has letters the syllables of the
stripped reduced word of `g_y⁻¹g_z`. If `y,z ≠ p` have arms `n_y ≠ n_z` at `p`, then
`g_y⁻¹g_z = (tail)⁻¹ x_y⁻¹ (n_z−n_y) x_z (tail)` is reduced, so `p` is an **internal node** of the
chord `y→z`, with letter `n_z − n_y` there, and the other letters are those of `p→y` and `p→z`.
If `n_y = n_z`, then `p` is not on the chord.

A letter `n ∈ ℤ⁸∖0` is **good** if `8|μ(n)| ≥ ‖n‖₁` (then `|μ(n)| ≥ 1`, `μ(n) ∈ ℤ`). A chord
is good if all its letters are.

**Lemma 4.1 (evaluation).** Let `x_1⋯x_r` be a reduced word in `Γ` with good syllables
`x_l = T_{t_l}(n_l)`, `v` a vertex of type `j ≠ t_r`, and `ζ := x_1⋯x_r e_v`, `τ := t_1`
(`τ := j` if `r = 0`). There is `κ > 0` with

    (A) ‖ζ‖₁ ≤ C κ,    (B) for every block t ≠ τ: |Φ_t(ζ)| ≥ κ/2 and |Ψ_t(ζ)| ≤ δ λ |Φ_t(ζ)|.

In particular, for `i ≠ τ`, `E_i(ζ) = λ Φ_i(ζ) (w − ρ ũ)` with `|ρ| ≤ δ`, so every entry is
nonzero with sign `sign(Φ_i(ζ)) ε_a`, and `|E_i(ζ)_a| ≥ λ|Φ_i(ζ)|(h_min − δ)`.

*Proof.* Induction on `r`. `r = 0`: `ζ = e_v`, `v = jb`, `κ := h_b`. (A) `1 ≤ C h_b`.
(B) `Φ_t = o_tj w_b`, `|Φ_t| = h_b`; `|Ψ_t| = |A_tj|/4 ≤ V/4 ≤ δλh_min ≤ δλ|Φ_t|` by (c1) below.
Step: `ζ' = x ζ` with `x = T_t(n)`, `t ≠ τ`, `n` good; by (B), `E_t(ζ) = λφ w − ψ ũ` with
`φ := Φ_t(ζ)`, `ψ := Ψ_t(ζ)`, `|ψ| ≤ δλ|φ|`. The added vector is `Δ = λφ (n⊙w) − ψ (n⊙ũ)` on
block `t`. Using `w_a² = h_a²`, `w_aũ_a = h_a u_a`, `ũ_a² = 1`, `‖n‖₁ ≤ 8|μ(n)|`, `θ₀ := 1 − 8Hδ
= 23/25`:

    κ' := |wᵀΔ| ≥ λ|φ||μ(n)| − δλ|φ| H‖n‖₁ ≥ θ₀ λ|φ||μ(n)| ≥ (θ₀/2) λ κ,
    ‖Δ‖₁, |ũᵀΔ| ≤ λ|φ|(H+δ)‖n‖₁ ≤ 8(H+δ)κ'/θ₀.

New (A): `‖ζ'‖₁ ≤ Cκ + 8(H+δ)κ'/θ₀ ≤ (2C/(θ₀λ) + 8(H+δ)/θ₀) κ' ≤ Cκ'` (c2). New (B), `t' ≠ t`:
`Φ_{t'}(ζ') = Φ_{t'}(ζ) + o_{t't} wᵀΔ` and `|Φ_{t'}(ζ)| ≤ H‖ζ‖₁ ≤ HCκ ≤ (2HC/(θ₀λ)) κ' ≤ κ'/2`
(c3), so `|Φ_{t'}(ζ')| ≥ κ'/2`; `Ψ_{t'}(ζ') = Ψ_{t'}(ζ) + o_{t't}(A_{t't}/4) ũᵀΔ`, so
`|Ψ_{t'}(ζ')| ≤ (V/4)(Cκ + 8(H+δ)κ'/θ₀) ≤ (V/4)(2C/(θ₀λ) + 8(H+δ)/θ₀)κ' ≤ δλκ'/2` (c4). The
sign claim: `|ρ ũ_a| ≤ δ < h_min ≤ |w_a|`. ∎

**Constants** (exact rational checks, Part B; each is linear in `V` against `λ ≥ 2·10^18(V+1)`):
(c1) `V/4 ≤ δλh_min`; (c2) `2C/(θ₀λ) + 8(H+δ)/θ₀ ≤ C`; (c3) `2HC/(θ₀λ) ≤ 1/2`;
(c4) `(V/4)(2C/(θ₀λ) + 8(H+δ)/θ₀) ≤ δλ/2` (LHS `< 2213 V`, RHS `> 4.9·10^{12}(V+1)`);
(c5) `8(2Hδ + δ²) ≤ 1/4`; (c6) `16 C² p_max ≤ λ²/100` with `p_max := λH² + V/4 ≥ max|P₀|`;
(c7) `λ h_min² > V/4` (so `M_ij > 0`).

**Germs.** Let `p = gH_i` be a block node and `v` a vertex at a location `y ≠ p` such that the
chord `p→y` is good. With `ζ_v := x_y e_v` (§4 tree notation) we have
`ω(g e_{ia}, c_v) = s_v E_i(ζ_v)_a` (`h_y ∈ H_i` and the tail fix what they must), so by Lemma 4.1
its sign is `γ^p_v ε_a` with the **germ** `γ^p_v := s_v · sign Φ_i(ζ_v) ∈ {±1}`. If `a` is a
resident of `p` (so `c_a = s_a g e_{ia}`), `sign B_av = r_a γ^p_v` with `r_a := s_a ε_a`.
The germ of `v` at `p` depends only on `s_v` and the chord `p→y`.

**Lemma 4.2 (pairing).** Let `y ≠ z` be locations with good chord, `p = gH_i` an internal node of
it, `v ∈ y`, `v' ∈ z`, arms `n_y ≠ n_z` at `p`. Then

    sign B_{vv'} = − γ^p_v γ^p_{v'} sign μ(n_z − n_y),   |B_{vv'}| ≥ ½ λ²|Φ_vΦ_{v'}| |μ(n_z−n_y)|,   (1)

where `Φ_v := Φ_i(ζ_v)`. If instead `y ≠ z` are in the **same** arm at an occupied or internal `p`
with good chords `p→y`, `p→z`, then `|B_{vv'}| ≤ λ²|Φ_vΦ_{v'}|/100`.

*Proof.* Translating by `g` and `h_y`: `B_{vv'} = s_vs_{v'} ω(ζ_v, T_i(n) ζ_{v'})`,
`n := n_z − n_y`, and `ω(ζ_v, T_i(n)ζ_{v'}) = ω(ζ_v,ζ_{v'}) − Σ_a n_a E_i(ζ_{v'})_a E_i(ζ_v)_a`.
By Lemma 4.1 the sum is `λ²Φ_vΦ_{v'}(μ(n) + e)` with
`|e| ≤ (2Hδ + δ²)‖n‖₁ ≤ |μ(n)|/4` (c5). By (A), (B):
`|ω(ζ_v,ζ_{v'})| ≤ p_max C² κ_vκ_{v'} ≤ 4C²p_max |Φ_vΦ_{v'}| ≤ λ²|Φ_vΦ_{v'}|/400` (c6). Since
`|μ(n)| ≥ 1`, the main term dominates. Same arm: `n = 0`, only the residual term remains. ∎

**Corollary 4.3.** If all chords between occupied locations are good, then (Z) for principal
`v,v'`: `B_vv' = 0` iff `v,v'` are at the same location (for different locations use Lemma 4.1 at
the endpoint: `B_vv' = s_v s_{v'} E_{t(v)}(·)_a ≠ 0`); hence packets are exactly the zero-pattern
classes of the principal part. (G) For each block node `p` on such a chord or occupied, outside
vertices have germs as above, and (1) holds for every pair in different arms at `p`.

## 5. Escape after a partial block

**Moves.** A *packet move* fires a nonempty subset `S` of the residents of one packet `p` (in any
order: residents have pairwise zero entries throughout, so the mutations commute). The movers
for `a ∈ S` are the `w` with `B_aw > 0`, i.e. (homogeneous case) the outsiders `y` with
`r_a γ^p_y = +1`; residents of `p` never move, and `B_{a'y}` (`a' ∈ S`) is unchanged by firing
`a ≠ a'` (`B_{a'a} = 0`). An **escape sequence** from the base `X₀` is a list of packet moves
`(p_1,S_1), …, (p_ℓ,S_ℓ)` such that `S_1` is a proper nonempty subset of a block of `X₀`, and for
`t ≥ 2`, `p_t ≠ p_{t−1}` (the **apex** after move `t−1` is `p_{t−1}`).

**Theorem 5.1 (escape).** Along an escape sequence (`ℓ ≥ 1`), after every move:
(I1) every chord between occupied locations is good; hence (Z) of Cor. 4.3;
(I2) every packet other than the apex is homogeneous (`r` constant, value `ρ_q`);
(I3) **Cond(q)** for every non-apex packet `q`: if outsiders `y,z` lie in different arms at `q`
and `γ^q_y = ρ_q = −γ^q_z` (a *mover* and a *stayer* of `q`), then `B_zy > 0`;
(I4) every non-apex packet has outsiders of both germs;
(I5) *apex condition*: if the last move was `(p,S)` with `t ≥ 2` (prior value `ρ := ρ_p`), then
`B_zy > 0` for all outsiders `y,z` of `p` with `γ^p_y = ρ = −γ^p_z`; if it was the first move
(`p = H_i`), the outsiders form exactly two arms at `p`, one per germ, and `sign B_yz = −σ` for
`γ_y = +, γ_z = −`, where `σ := sign Σ_{a∈S_1} ε_a h_a²`.
Moreover the number of locations never decreases and equals `2m−1` after the first move, and the
**arrow sum** `Σ_{v<w} |B_vw|` over principal indices strictly increases at every move `t ≥ 2`.

*Proof — first move.* At `X₀` everything is at `g = 1`; for `y = jb` (`j ≠ i`) the germ at `H_i` is
`γ_y = o_ij ε_b` (from `B_{ia,jb} = o_ij ε_aε_b M`), and `r_a = ε_a` on block `i`. Firing `a` moves
`y` iff `ε_a = γ_y`, by `T_{ia}` (vectors of block `i` stay `e_{ia}` up to sign). So `y` ends at
location `n_{γ_y} H_j`, `n_± := 1_{S∩{ε=±}}` ∈ `H_i`, i.e. in arm `n_{γ_y}` of `H_i`. As
`n_+ − n_− = Σ_{a∈S} ε_a 1_a ≠ 0`, every block `j ≠ i` splits into its two `ε_b o_ij`-halves at
two distinct locations: `1 + 2(m−1)` locations. Chords: between halves in different arms the only
letter is `±(n_+ − n_−)` with `|μ| = |Σ_S ε_a h_a²| ≥ 1` by (P) and `‖·‖₁ = |S| ≤ 7 ≤ 8|μ|`: good;
all other chords are empty (I1). Halves are homogeneous (`r_b = ε_b = γ_y o_ij`, constant) (I2).
Two-arm rule: by (1) at `H_i`, `sign B_yz = −γ_yγ_z sign μ(n_− − n_+) = −σ` for `γ_y = +` (I5).
(I3) is vacuous: a half-block `q = n_γ H_j` sees **every** outsider through the ordinary node
`n_γ`, i.e. in arm `0` (the other halves `n_γ H_l` are adjacent to `n_γ`; everything else is
reached via `n_γ — H_i`). (I4): let `a ∈ q`, `γ_a = γ`; take `z` in the other arm (e.g. the other
half of block `j`). By the two-arm rule `sign B_az = −γσ`. A resident `k` of `H_i`
has `sign B_ak = −r_k γ`. Choose `k` with `r_k = −σ`; then `sign B_ak = σγ = −sign B_az`. Such
`k` exists: after firing, `r_k = −ε_k` on `S` and `ε_k` off `S`; if no `k` had `r_k = −σ`, then
`S ⊇ {ε = −σ}` and `S ∩ {ε = σ} = ∅`, so `S = {ε = −σ}` and `Σ_S ε h² = −σ Σ_{ε=−σ} h²` has sign
`−σ`, contradicting the definition of `σ`.

*Proof — later move.* Suppose all assertions hold and we fire `S ≠ ∅` at a non-apex packet `q`
(homogeneous, `ρ := ρ_q`). Let `M` (movers) and `St` (stayers) be the outsiders of `q` with germ
`ρ` resp. `−ρ`, and `R_q` the residents. All of `S` has the same movers (`r_a = ρ`), and each `a ∈ S`
moves them by `g_q T_{ia} g_q⁻¹`, so every mover is translated by `Θ := g_q T_i(1_S) g_q⁻¹` and
stayers and residents stay; `s` flips exactly on `S`. Facts used repeatedly:

* *Rigidity.* `Θ` is an isometry fixing every `c_k`, `k ∈ R_q` (`ω(c_a,c_k) = 0`) and the location
  `q`, so `M ∪ R_q` and `St ∪ R_q` are each moved rigidly: entries, arms, chords and germs among
  their members are unchanged, except that entries and germs of vertices of `S` change sign.
* *Germs of a packet are ∝ r.* For a resident `a` of `q'` and any `v` outside `q'`,
  `sign B_av = r_a γ^{q'}_v` and `= −r_v γ^{v's location}_a`; hence for residents `v` of one packet
  `y`, `γ^{q}_v = c·r_v` with `c` independent of `v`. In particular a homogeneous packet lies
  entirely in `M`, in `St`, or is `q`; the apex `p₀` may split into two homogeneous pieces.
* *New letters at `q`.* For `y ∈ M`, `z ∈ St`: arms `n_y,n_z` at `q`. If `n_y ≠ n_z`, Cond(q)
  and (1) give `μ(n_y − n_z) > 0`; the new letter is `N' := n_y − n_z + 1_S`, with
  `μ(N') = μ(n_y−n_z) + Σ_S h_a² > 0` and `‖N'‖₁ ≤ ‖n_y−n_z‖₁ + |S|`, so good. If `n_y = n_z`,
  the new letter is `1_S`, good. Other pairs keep their chords (rigidity), and a chord between a
  mover and a stayer is `(q→y)⁻¹ N' (q→z)` with `q` occupied, so good. **(I1)** holds; no two
  locations merge (movers end in arms `≠` stayers' arms at `q`), and the count of locations
  does not decrease.
* *New apex condition* **(I5)**: for `y ∈ M`, `z ∈ St`, (1) at `q` in the new state gives
  `sign B'_yz = −γ_yγ_z sign μ(n'_z − n'_y) = sign μ(−N') = −1`, i.e. `B'_zy > 0` (germs at `q`
  of outsiders are unchanged by rotation about `q`).

**(I2)**: packets other than `q` are old non-apex packets (unchanged residents and `r`) or pieces
of `p₀` (homogeneous by the second fact).

**(I3)** at a new non-apex packet `q'`, resident `a` (`r_a = ρ'`), outsiders `y,z` in different
arms at `q'`, new germs opposite. Cond(q') is equivalent to `sign B'_zy = sign B'_za`
(since `sign B_ay = r_aγ_y = −r_aγ_z = sign B_za`). `q' ⊆ M` or `q' ⊆ St`; let `G` be that group.

* (B1) `y,z ∉ R_q`, one in `M` and one in `St`: the condition `sign B'_zy = sign B'_za` is symmetric in
  `y,z` (it is equivalent to `sign B'_yz = sign B'_ya`, as `sign B'_ay = sign B'_za`), so assume
  `y` is in the group of `a`. By (I5) new,
  if `a,y ∈ M`, `z ∈ St`: `B'_za > 0` and `B'_zy > 0`; if `a,y ∈ St`, `z ∈ M`: `B'_az, B'_yz > 0`.
  Either way `sign B'_zy = sign B'_za`.
* (B2/B3) Some of `y,z` lies in the group other than `G` and the other one is in `R_q` or in that
  same other group: then both are seen from `q'` through `q` (movers and stayers are in different
  arms at `q`), so `y,z` are in the same arm at `q'` — vacuous.
* (A2) `y ∈ S` (fired now), `z ∈ G` (if `z ∈ R_q` the two share a location: vacuous). Then
  `B'_zy = −B_zy`, `B'_za = B_za`. Old: `sign B_yz = ρ γ^q_z = ρ γ^q_a = sign B_ya` (`z,a ∈ G`),
  and new germs opposite at `q'` means old germs equal (`y` flipped), so
  `sign B_ay = r_aγ^{q'}_y = r_aγ^{q'}_z = sign B_az`. Hence `sign B'_zy = sign B_yz =
  sign B_ya = −sign B_ay = −sign B_az = sign B_za = sign B'_za`. (Symmetric if `z ∈ S`.)
* (A1) `y,z ∈ G ∪ (R_q∖S)`: rigid, nothing relevant changes. If `q'` was a non-apex packet,
  the old Cond(q') applies. Otherwise `q'` is a piece of the old apex `p₀`:
  – `p₀` came from a homogeneous firing `(p₀,S₀)` with prior value `ρ₀`. If `ρ' = ρ₀` (unfired
    piece), Cond(q') is the old apex condition. If `ρ' = −ρ₀` (fired piece), there is no such
    pair at all: pick `k ∈ S`; `y,z` have opposite germs at `p₀`, so one of them, `x`, has germ
    opposite to `k`'s (residents of `q` share germs at `p₀`, so `x ∉ R_q`, `x ∈ G`). By the old
    apex condition the triangle `k, x, a` (a fired at `p₀`) is cyclic, so `B_ka`, `B_kx` have
    opposite signs; but `a, x ∈ G`, so `sign B_ka = r_kγ^q_a = r_kγ^q_x = sign B_kx`.
  – `p₀ = H_i` came from the first move. Pick `k ∈ S`; `k` shares its arm (= germ) at `H_i` with
    one of `y,z`, say `y` (else swap). Two-arm rule: `sign B_kz = sign B_yz`; same germ:
    `sign B_ka = sign B_ya`; rigidity: `sign B_ka = sign B_kz`. So `sign B_yz = sign B_ya =
    sign B_az` (opposite germs of `y,z` at `q'`), which is Cond(q').

**(I4)** at `q' ≠ q`, resident `a`, take `k ∈ S`. If `a ∈ M`: before, `sign B_ka = ρ·ρ = +`, so
`B'_ak > 0`; a stayer `z` of `q` exists (old (I4) at `q`) and `B'_za > 0` by (I5). If `a ∈ St`:
`B'_ak < 0` and a mover `y` gives `B'_ay > 0`. Both signs occur.

**Growth.** Only mover–stayer entries change in absolute value. For `y ∈ M`, `z ∈ St`:
if `n_y ≠ n_z`, `B'_yz − B_yz = s_ys_z Σ_{a∈S} E_i(ζ_z)_a E_i(ζ_y)_a`, a sum of `|S|` nonzero terms
of sign `s_ys_z sign(Φ_yΦ_z) = γ_yγ_z = −1`, and `B_yz < 0` by Cond(q); so `|B'_yz| > |B_yz|`.
If `n_y = n_z`: `|B_yz| ≤ λ²|Φ_yΦ_z|/100` and `|B'_yz| ≥ λ²|Φ_yΦ_z|(¾μ(1_S) − 1/100) > |B_yz|`.
A mover–stayer pair exists by (I4). ∎

**Corollary 5.2.** After an escape sequence of length `ℓ ≥ 1` the principal part has `≥ 2m−1 > m`
zero-pattern classes (so it is not the principal part of any base matrix), and its arrow sum is
`≥ ℓ − 1`.

## 6. Compression and the bounded search

Mutations at principal vertices with pairwise zero entries commute and are involutions, and
firing residents of one packet keeps their mutual entries `0` (`corr(B_ba, B_ac) = 0`).

**Theorem 6.1.** For every word `ks` over principal indices there are a whole-block word `β` and an
escape sequence `E` (possibly empty) from the base `X := μ_β(B_P)` with `μ_ks(B_P) = μ_E(X)`.

*Proof.* Induction on `ks`, appending a letter `k` to a pair `(β, E)`.
`E = []`: `k` lies in a block of the base `X`; put `E := [(block, {k})]` (proper: `1 < 8`).
`E = E'·(p,S)` with apex `p`. If `k` is not a resident of `p` (in the state after `E`), append
`(q,{k})`, `q` the packet of `k` (`q ≠ p`): a valid move. If `k` is a resident of `p`, replace the
last move by `(p, S Δ {k})` (same matrix, by commutation and involutivity); if `S Δ {k} = ∅` drop
it (`E := E'`); if `E' = []` and `S Δ {k}` is the whole block, set `β := β·i`, `E := []` (Lemma 3.1);
otherwise the result is a valid escape sequence (the first move is still a proper nonempty subset;
later moves are nonempty, `p` is still a packet of the state after `E'` with the same residents, and
`p ≠` the previous apex). ∎

**Corollary 6.2 (bounded search).** For every `n_P × n_P` integer matrix `C`, with
`ar(C) := Σ_{v<w, v,w ≠ f} |C_vw|`:

    IceReach f B_P C  ⟺  ∃ w ∈ (principal indices)*, |w| ≤ 8(1 + ar(C)), BlockReach(μ_w C).

In particular a base matrix is ice-reachable iff it is BlockReach-able.

*Proof.* (⟸) `C = μ_{rev w}(μ_w C)` and `μ_w C = μ_β B_P`. (⟹) Theorem 6.1; if `E = []` take
`w = []`; else `ℓ := |E| ≤ 1 + ar(C)` by Cor. 5.2, and `w` := the reversed flattened `E`
(`|w| ≤ 8ℓ`) gives `μ_w C = X`. For a base `C`, `E ≠ []` is impossible (Cor. 5.2). ∎

## 7. Block orbits as an orbit of a reflection group on `M₂(ℤ)`

**Lemma 7.1.** `ev(Z) := (β(Z,g_i))_{i<m}` is injective on `M₂(ℤ)` (indeed on `M₂(ℚ)`): the
`4×4` matrix `(β(E_ab, g_l))_{l≤3}` (`g_0..g_3 = 1, γ_1, γ_2, γ_3`, as `T` starts with the first three
letters) is invertible (Part E). With `r_g(Z) := Z − β(Z,g) g`: `R_i(ev Z) = ev(r_{g_i} Z)`
(`β(r_gZ, g_j) = β(Z,g_j) − β(Z,g)A`), `r_g² = 1` (`β(g,g) = 2`), and for `det g = 1`,
`r_g(Z) = −g adj(Z) g` (put `Y = adj(Z)g`; then `adj Y = adj(g) Z` and `Y + adj Y = (tr Y)·I`).

Hence (`Λ(a,b)Z := aZb⁻¹`, `s := r_{g_0}`, `s(Z) = −adj Z`): `r_g r_h = Λ(gh⁻¹, g⁻¹h)`,
`r_{g_l} s = Λ(g_l, g_l⁻¹)`, `sΛ(a,b) = Λ(b,a)s`. The group `W := ⟨r_{g_i}⟩` consists of the maps
`Λ(φa,φb)` and `Λ(φa,φb)∘s` with `(a,b) ∈ M`, and since `s(X) = X` and `M` is swap-closed,

    W·X = { φ(a) X φ(b)⁻¹ : (a,b) ∈ M }.                                            (7.1)

**Lemma 7.2.** `BlockReach(Y)` iff `Y = Base(o',ev Z)` for some `Z` and some block word `β` with
`r_β X = Z` (`r_β` := apply the letters of `β` in order) and `o' = o⁰ ⊙ τ(π(β))`. The set
`Π(Z) := {π(β) : r_β X = Z}` equals `π(β₀) + Π_X` for any `β₀ ∈` it, where
`Π_X := Π(X) ≤ (ℤ/2)^m` is a subgroup (concatenate with `rev β₀`; `r` are involutions).

**Lemma 7.3 (ping-pong decoding).** Put `pc_j(v) := v_0 − 4jv_1`, `X_j := {v : |pc_j v| < |v_1|}`.
`γ_j^n` fixes `pc_j` and adds `4n·pc_j(v)` to `v_1`. The `X_j` are pairwise disjoint
(`|pc_j − pc_{j'}| = 4|j−j'||v_1|`) and `±d ∉ ⋃X_j`. For a reduced word
`w = γ_{j_1}^{n_1}⋯γ_{j_r}^{n_r}` (`r ≥ 1`), `v := φ(w)d ∈ X_{j_1}` and
`|v_1| ≥ ∏(4|n_l|−1) ≥ Σ_l |n_l| = |w|` (if `v ∉ X_j`, `v ≠ 0`, then
`|v'_1| ≥ (4|n|−1)|pc_j v| ≥ (4|n|−1)|v_1|` and `|v'_1| ≥ 3|pc_j v'|`). Consequently
`φ(a)d = ±φ(a')d ⇒ a = a'`, the stabilizer of `X` in `φ(F)×φ(F)` is trivial, and for a given
`p ∈ ℤ²` the (unique, if any) `a` with `φ(a)d = ±p` is found among reduced words of length `≤ ‖p‖_∞`.

**Decoding a target.** `X = dρ`, `ρ = (Jd)ᵀ`, `J = [[0,−1],[1,0]]`, and `ρ b⁻¹ = (J b d)ᵀ` for
`b ∈ SL₂`, so `φ(a)Xφ(b)⁻¹ = (φ(a)d)(Jφ(b)d)ᵀ`. Given `Z`: if `rank Z ≠ 1` reject; write
`Z = p qᵀ` with `p` primitive (unique up to a common sign with `q`); find `a, b` by Lemma 7.3 with
`φ(a)d = εp`, `φ(b)d = −εJq` for one `ε ∈ {±1}` (at most one pair `(a,b)` overall, since the
stabilizer is trivial), else reject. Then `Z ∈ W·X ⟺ (a,b) ∈ M`.

## 8. The groups

**Lemma 8.1 (normal form for `J`).** Every element of `J` is `g_0 s_{d_1} g_1 ⋯ s_{d_l} g_l`
(`g_t ∈ B₀`). Call it *reduced* if there is no `t` with `d_t = d_{t+1}` and `g_t ∈ ⟨d_t⟩`.
A reduced form with `l ≥ 1` is `≠ 1`, and `B₀ → J` is injective. *Proof.* `J` is the iterated
amalgam `J_0 = B₀`, `J_{c+1} = J_c *_{⟨D_c⟩} D∞` (`D_c` the `c`-th element of `D`, `ℤ → J_c`
injective as `D_c ∈ B₀ ↪ J_c` has infinite order). By the normal form theorem for amalgamated
free products (Lyndon–Schupp IV.2.6; Mathlib `Monoid.PushoutI`, `Reduced.eq_empty_of_mem_range`,
`of_injective`), by induction on `c`: an element of `J_c` whose reduced form has a stable letter is
not in `B₀`, so a star-reduced word is reduced in every amalgam step. ∎

**Lemma 8.2.** `WP(J) ≡_T WP(G)`. (≥) `u ↦ ι(u)`, injectivity of `G ↪ B₀ ↪ J`.
(≤) Rewrite a word as an alternating form with `B₀`-syllables `(u, v)` (`G`-word, vector). A pinch
`s_d (u,v) s_d` with `(u,v) ∈ ⟨d⟩` is decided with one `WP(G)` query: for `d = (1,e_ω)`:
`v ∈ ℤe_ω ∧ u = 1`; for `d = (a_i,e_i)`: `v = n e_i ∧ u a_i^{−n} = 1`; it is replaced by
`(1,e_ω)^{−n}` resp. `(a_i,e_i)^{−n}`. Pinches strictly shorten the word; at the end the form is
reduced, and it is `1` iff `l = 0`, `v = 0` and `u = 1` (one more query). ∎

**Lemma 8.3.** For a `G`-word `u`: `[x, ι(u)] = 1` in `J` iff `u = 1` in `G`. *Proof.*
`x ι(u) x⁻¹ ι(u)⁻¹ = s_{d_0} s_{d_{0'}} (u,0) s_{d_{0'}} s_{d_0} (u⁻¹,0)`; if `u ≠ 1` then
`(u,0) ∉ ⟨d_{0'}⟩`, the other adjacent letters are different, so the form is reduced with `l = 4`. ∎

**Lemma 8.4 (the extension).** (a) In `E` every `r ∈ R_J` is central: `θ(r)r, q⁻¹θ(r)qr ∈ N`
give `θ(r) = r⁻¹` and `[q,r] = 1` for every letter `q`. (b) `E/⟨R_J⟩ ≅ J`: modulo `R_J` (which
contains all `σ²`) `θ` acts trivially, so `θ(t)t ≡ t²`, and `t² = 1` in `J` for every `t ∈ T`
(`σ² ∈ R_J`, `r = 1`, `(qr)² = q² = 1`). (c) `θ(N) = N` (`θ(θ(t)t) = t(θ(t)t)t⁻¹`).
(d) `M = {(a,b) : θ(a)⁻¹b ∈ N}`: `⊆` since it is a subgroup containing the generators
(`t⁻¹ = θ(t)·(θ(t)⁻¹t⁻¹)`, `θ(t)⁻¹t⁻¹ = (tθ(t))⁻¹ ∈ N`); `⊇` since `(q,θ(q)) = (q,q⁻¹) ∈ M`
for letters gives the twisted diagonal `{(a,θa)}`, `(t,t⁻¹)(t,θt)⁻¹ = (1,(θ(t)t)⁻¹)`, and conjugating
by `(a,θa)` gives `{1}×N ⊆ M`. (e) `WP(E) ≤_T WP(J)`: given `v`, ask `v = 1` in `J`; if not,
`v ≠ 1` in `E`; if so, find by search an identity `v = ∏_j w_j r_j^{±1} w_j⁻¹` in `F`, so
`v = ∏ r_j^{±1}` in `E` by (a); with `c ∈ ℤ^{R_J}` the exponent vector, `v = 1` in `E` iff
`c ∈ Λ := ker(ℤ^{R_J} → E)`, a fixed subgroup; membership in it is decided by a hard-coded
homomorphism `ℤ^{R_J} → ℤ^e × ∏ℤ/d_i` with kernel `Λ` (structure theorem). (f) For a `G`-word
`u`: `u = 1 in G ⟺ ([x,ι(u)], 1) ∈ M`. (⟹) `ι(u) = 1` in `J` ⇒ `ι(u)` central in `E` ⇒
`[x,ι(u)] ∈ N` ⇒ by (c),(d) `([x,ιu],1) ∈ M`. (⟸) then `[x,ι(u)] ∈ N`, so `= 1` in `J`; Lemma 8.3.

## 9. The two reductions

**Upper bound** (`IceReach ≤_T WP(P)`). Given `C`: enumerate the finitely many words `w` of
Corollary 6.2; for each, decide `BlockReach(Y)`, `Y := μ_w C`: check the shape `Y = Base(o',x')`
(computable); solve `ev Z = x'` (Lemma 7.1; reject if no integral solution); decode `(a,b)`
(§7; reject on failure); ask `θ(a)⁻¹b = 1` in `E` (Lemma 8.4 (d),(e) and Lemma 8.2: oracle
`WP(P)`); if yes, find `β₀` with `r_{β₀}X = Z` by enumeration (it exists) and accept iff
`o' ∈ {o⁰ ⊙ τ(π(β₀)+π) : π ∈ Π_X}` (hard-coded finite `Π_X`).

**Lower bound** (`WP(P) ≤_T IceReach`). Given a `G`-word `u`, put `Z_u := φ([x,ι(u)]) X` and
query the `2^m` targets `Base(o⁰⊙τ(π), ev Z_u)`; answer yes iff some answer is yes.
(⟹) `u = 1` ⇒ `([x,ιu],1) ∈ M` ⇒ `Z_u ∈ W·X` by (7.1) ⇒ `Z_u = r_β X` ⇒ the target with
`π = π(β)` is `μ_β(B_P)`. (⟸) a reachable base target is BlockReach-able (Cor. 6.2), so
`ev(r_βX) = ev(Z_u)`, `r_βX = Z_u` (Lemma 7.1), so `Z_u = φ(a)Xφ(b)⁻¹` with `(a,b) ∈ M`, and by
trivial stabilizer `a = [x,ι(u)]`, `b = 1`; Lemma 8.4 (f). ∎ (Theorem A)

## 10. Findings on `ICE.md`, checks, and the formalization plan

**Errors / gaps in `ICE.md` (all repaired above).**
1. *Group side vs. the Lean compilers.* The existing Lean chains (`Tang/Membership.lean`,
   `NormRoute/QuiverN3.lean`, `Ren/Pair38.lean`) use Tang's list `𝒯` over `Gen k` with
   `a_i = t_i s_i` and non-involutive letters. For that list `E/⟨relators⟩ =
   ⟨x,t,s,pad | r(ts), r(t⁻¹s⁻¹)⟩`, whose word problem is not known to be `≤_T WP(G)`; it serves
   the lower bound only. ICE §5's involution device is essential for the upper bound. ICE's
   `G * Free(h_i)` with `b_i = h_i, c_i = a_ih_i` and its exponent algorithm are replaced by
   `B₀ = G × ℤ^Ω` (membership in `⟨d⟩` read off from the abelian coordinate), and the free letter
   `x` by `x = s_{d_0}s_{d_{0'}} ∈ J`, so that `E/Z = J` exactly (one normal form theory only).
2. *ICE §2 estimates.* Only sketched (constants "increase L also so that…", the bound
   `‖z‖₁ ≤ C|t|/L` mixes scales). Replaced by the exact decomposition (4.1) — block entries have
   rank 2, so evaluations lie exactly in `span(w,ũ)` — and the invariant (A),(B) of Lemma 4.1
   with explicit constants (c1)–(c7) and `L = 2·10^18(V+1)`.
3. *ICE §3 induction.* The "path condition" was stated for internal points of chords and its
   case analysis skipped cases. Reformulated as Cond(q) at occupied non-apex packets for pairs in
   different arms; missing facts added: Cond is **vacuous** right after the first move (a
   half-block sees all outsiders in one arm), the rigid cases with a fired vertex (A2), the cases
   seen through the pivot (B2/B3), and the old-apex cases (A1) for both kinds of apex. The
   "tree bookkeeping" paragraph is not needed. Both-signs argument for the first firing checked
   (`k` with `r_k = −σ` exists unless `S = {ε = −σ}`, which contradicts the sign of `σ`).
4. *ICE §4 compression* ("shortest path, fewest moves") is replaced by the constructive
   Theorem 6.1; the bound is `|w| ≤ 8(1 + ar(C))`.
5. *ICE §1* `c_ij` only matter for relabelling; dropped (`λ = L + ½`).
6. *ICE §5 ping-pong*: "≥ 3 per syllable" is right; exact form Lemma 7.3 (also gives the search
   bound `|a| ≤ ‖p‖_∞`). Parity: as in ICE, via the hard-coded subgroup `Π_X`.
7. *Σ⁰₃ corollary*: depends on Boone's uniform degree theorem, which is cited, not proved, and
   not formalized; per rule 4 it is not claimed here.
No step of `ICE.md` §§1–5 turned out false; the gaps above are all closed in §§3–9.

**Exact checks** (`check_icec.py`, integers/fractions only): Part A identities and (P); Part B
(c1)–(c7) for `V ∈ {2,…,10^30}`; Part C block lemma incl. data row on random `A`, `o`, `x`;
Part D the tree model on random escape sequences — Gram consistency, (Z), goodness of all
chords, germ patterns, formula (1), (I2)–(I4), strict growth (150 runs, 705 later moves);
Part E the `2×2` identities (`r_g = −g adj(·) g`, `A ≡ 2 mod 16`, invertibility of the
`4×4` matrix, ping-pong growth). Evidence only; the proof is §§1–9.

**Formalization plan** (`lean/QuiverMutation/IceComp/`; estimates in Lean lines):
`Defs` (block data, `Base`, `B_P`, computability of `P ↦ B_P`, ~500) · `Block` (Lemma 3.1, ~400) ·
`Gram` (Lemma 1.1, configurations over `Monoid.CoprodI`, ~600) · `Eval` (Lemmas 4.1–4.2 over `ℚ`,
~1000) · `Tree` (arms/chords from reduced words, ~1000) · `Escape` (Theorem 5.1, ~2500) ·
`Compress` (Thm 6.1, Cor 6.2, ~500) · `Refl` (§7, reusing `Tang.Lam`, `Tang.refl`, ping-pong,
~800) · `Amalgam` (Lemma 8.1 via iterated `Monoid.PushoutI`, Lemmas 8.2–8.3, ~1500) · `Ext`
(Lemma 8.4, lattice, ~800) · `Oracle` (a generic use-principle lemma turning a computable
query/answer protocol into `TuringReducible`, plus `Computable` proofs of the algorithms, ~2000) ·
`Main` (~300). Total ≈ 12k lines. The lower bound (`WP ≤_T IceReach`) needs everything except
growth/(I4), the search bound, `Amalgam`'s algorithm, the lattice and most of `Oracle` (≈ 7k).

**Formalization status (ICEC4, 2026-12-13).** Theorem A is formalized, unconditional: `IceComp.theoremA`
(`lean/QuiverMutation/IceComp/Upper.lean`; axioms propext, Classical.choice, Quot.sound). Deviations from §§7–9
in the formal route (all proved): decoding uses a bounded search over pairs of words `(a, b)` with
`|a|, |b| ≤ ‖Z‖₁` (ping-pong length bound + `φ(a)d`, `φ(b)d` read off the rank-one `Z`) instead of an explicit
rank-1 factorization; `Z` is recovered from `ev Z` by an explicit integral left inverse on coordinates `0..3`;
the parity test searches a block word `β₀` reaching the data and then consults the fixed finite table of
orientations reachable with the base data; `WP(J) ≤ WP(G)` is a stack algorithm whose correctness uses an action
of `J` on normal forms with canonical tails `d^{-v_{dom d}} b` (no choice of transversals); the lattice `Λ` is
handled by a general lemma (membership in any subgroup of `ℤⁿ` is primitive recursive).
