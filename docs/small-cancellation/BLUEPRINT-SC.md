# BLUEPRINT-SC: classical free-product small cancellation for the 3(r+1)-normal compression

Status: blueprint only (no Lean). 2026-11-30. Journal: `docs/small-cancellation/journal.md`.
Sources: `prover-logs/collatz quiver.txt` (lines 765–806: the 3r+3 count; 1013–1200: the explicit small-cancellation
trick, the window certificate, the 24 normals), `prover-logs/improved-gadget.txt` (lines 1290–1480: the CEP version
of the compression and the spanning argument), Lyndon–Schupp *Combinatorial Group Theory* (LS) Ch. V §§1–4, 9.

---

## 0. Executive summary (go / no-go information)

**What the compression buys.** Tang's set `𝒯` currently has `(2K+2)(r+1)` normals (`mTP_eq`, trim T1; `K = 2` after
`twoGenRels`). The prover replaces the free group `F(Gen k)` by the index-2 free subgroup `F₂ = ⟨α, β⟩` of
`J = C₂ * C₂ * C₂` and gets `3(r+1)` normals, independently of the number of generators:

| instance | relators `r` | now: SC2 (SC1) | 3(r+1)-route: SC2 (SC1, SC3 `4m+2`) | variant B, 4(r+1): SC2 |
|---|---|---|---|---|
| Collatz (`collatzRels`) | 7 | **196** (199) | **100** (103, 98) | 132 |
| KLR (`klrRels`) | 9 | **244** | **124** (127, 122) | 164 |

**Is the argument sound?** Yes (§1), with the exact embedding theorem needed being
**`K := G * ⟨x⟩ ↪ J/⟨⟨R'_1,…,R'_r⟩⟩_J`**, which follows from **LS Corollary V.9.4** (factors of a C′(1/6) quotient of a
free product embed) applied to the free product `C₂ * C₂ * C₂ * K` and the relators `h_g g⁻¹`. Flags (all repairable,
none fatal): the prover's piece bound is off by one (pieces through a split `K`-syllable have length ≤ 18, not 17;
still `6·18 = 108 < 109`); the window check must treat `K`-syllables robustly; the 4-dimensional span needs a relator
normal (the prover's argument is right, a concrete check is needed); `SC2` needs `m` even (`r` odd, or one free
palindromic padding normal); our generic membership layer is hard-wired to the alphabet `Gen k` (§1.4).

**Cost.** The Tang side is cheap and low-risk (~1.5–2.5k lines). The small-cancellation side is not: there is no
small cancellation, van Kampen diagram, planar map or Euler-characteristic infrastructure in Mathlib (§3), and every
known proof of Greendlinger's lemma goes through planar diagrams. Estimate **11–21k lines in total**, of which the
diagram layer (maps, van Kampen, reduction, curvature) is **7–13k** and carries the risk (§5).

**Entry sizes grow.** Normals become words of several hundred letters in `α, β`: source entries ≈ 480–800 digits
(now 231 for Collatz SC2), target `n = 3` ≈ 1,200–1,900 digits (now 641 binary / 539 unary). Shorter certificates
help: we found valid certificates with `h`-words of length 66 instead of the prover's 108 (§4, §6).

**Recommendation.** GO only behind a gate: first build the diagram layer for the *free-group* special case
(combinatorial maps + van Kampen + reduction + Greendlinger, milestones SC-M2…SC-M4 restricted to free groups,
≈ 6–8k lines). If that lands within ~1.5× of its estimate, generalize to free products and finish (the remaining
steps are routine). If the user cares mainly about the vertex count of *some* explicit undecidable quiver, compare
first with the SC3 track (Collatz 98 needs SC3 *and* this blueprint; SC3 alone gives 4·48+2 = 194).

---

## 1. Audit of the compression argument

### 1.1 What our pipeline consumes

The chain for a presentation `rels : List (Word (k+1))` is (`Tang/MembershipNP.lean`, `Tang/MembershipN.lean`,
`Tang/InstanceSC2.lean`):

1. **Tang's set and subgroup.** `F = FreeGroup (Gen k)`, `Gen k = {x, pad₀, pad₁, t_i, s_i}` (`2k+3` letters);
   `θ = theta : q ↦ q⁻¹` on every letter; for a list of words `TL`,
   `NsubL TL = ⟨⟨θ(g)·g : g ∈ 𝒯⟩⟩` and `MsubL TL = ⟨(g, g⁻¹) : g ∈ 𝒯⟩ ≤ F × F`.
   T1: `𝒯 = TWP rels = allGens ∪ substWP(rels) ∪ allGens·substWP(rels)` (`substLetterP : a₀ ↦ pad₀pad₁,
   a_{i+1} ↦ t_i s_i`), normals `gListP rels = [] :: 𝒯`, `mTP = (2K+2)(r+1)`.
2. **Group side** `isTrivial_iff_mem_NP : IsTrivial rels u ↔ [x, substP u] ∈ NsubL (TWP rels)`.
   (⟹) `centralP_rel`: `θ(R)R ∈ N` gives `θ(R) ≡ R⁻¹`; `θ(qR)qR = q⁻¹θ(R)qR ∈ N` gives `[q, R] ≡ 1` for every letter
   `q`, so each substituted relator is central in `F/N`, hence so is `substP u` when `u = 1`.
   (⟸) the permutation representation `χᴾ : F → Perm(Bool × G)` (`x ↦ swap`, `t_i ↦ T_a`, `s_i ↦ T_a·a`, all
   involutions, so `χᴾ ∘ θ = χᴾ` and `N ≤ ker χᴾ`), and `χᴾ([x, substP u]) = 1 ⟹ u = 1`.
3. **Matrix side** `mem_NL_iff_refl` (needs `HasGens TL`: every letter of `F` is in `𝒯`): `w ∈ N ⟺ Λ(φ w, 1)` is
   a product of reflections `refl (ρ.vL ([] :: TL) i)`, for a `LetterRep` `ρ` (faithful `F → SL₂(ℤ)` with image in
   `Γ(4)` and the spanning condition (F4) for the four fixed normals `1, x, pad₀, pad₁`).
4. **Quiver side** `refl_iff_mutEquivSC2m` — **generic in the normals** `v : Fin m → V4 → ℤ`: it needs only
   `FrameHyp m v` (`2 ≤ m`, `bil(vᵢ,vᵢ) = 2`, `bil(vᵢ,vⱼ) ≡ 2 mod 4`, span), `Even m`, `3 ≤ m`, `vᵢ ≡ vec(1) mod 4`, and a
   target `L` with a two-sided inverse and `red4 L = 1`. (SC1: `refl_iff_mutEquivSC1m`, also generic.)

So a new instance needs exactly: a free group `F'` with letter-inverting `θ'`, a list `𝒯'` containing all letters,
a statement **`IsTrivial rels u ↔ w'(u) ∈ ⟨⟨θ'(g)g : g ∈ 𝒯'⟩⟩`**, a faithful `Γ(4)` letter representation, and the
`FrameHyp` facts for the resulting normals. Steps 3–4 are reused; only step 2 changes mathematically.

### 1.2 The 3(r+1) route, stated in the pipeline's form

Let `J = ⟨t₀,t₁,t₂ | tᵢ²⟩`, `F₂ = ⟨α, β⟩ ≤ J` with `α = t₁t₀`, `β = t₂t₀` (the even-length subgroup; free of rank
2, index 2). Conjugation by `t₀` restricts to `θ' : α ↦ α⁻¹, β ↦ β⁻¹` — **exactly Tang's `θ` on the free group on
`{α, β}`**. Let `G = ⟨S | r₁,…,r_r⟩` (`rels`), `K = G * ⟨x⟩`, and fix even-length reduced words `h_g ∈ F₂` for
`g ∈ S ∪ {x}`. Put `R'_j = r_j(h)` (substitute `g ↦ h_g`), `ũ = u(h)`, and

    𝒯' = {α, β} ∪ {R'_j, αR'_j, βR'_j : j ≤ r},   N' = ⟨⟨θ'(g)·g : g ∈ 𝒯'⟩⟩ ≤ F₂,   |[] :: 𝒯'| = 3(r+1).

**Theorem J (what replaces `isTrivial_iff_mem_NP`).** If `K ↪ Q := J/⟨⟨R'_1,…,R'_r⟩⟩_J` via `g ↦ h_g`, then for every
word `u` on `S`: `IsTrivial rels u ↔ [h_x, ũ] ∈ N'`.

*Proof.* (⟹) Verbatim `centralP_rel`: `θ'(R')R' ∈ N'` and `θ'(qR')qR' ∈ N'` for `q ∈ {α, β}` make every `R'_j` central
in `F₂/N'`; `ũ` lies in the normal closure of the `R'_j` in `F₂` (substitution is a homomorphism sending `r_j ↦ R'_j`),
so `[h_x, ũ] ∈ N'`. (⟸) `N' ≤ ker(F₂ → Q)`: `θ'(g)g = t₀gt₀g`, which is `1` for `g = α, β`, a product of two
conjugates of `R'` for `g = R'`, and `≡ t₀αt₀α = 1` mod `⟨⟨R'⟩⟩_J` for `g = αR'` (same for `β`). So `[h_x, ũ] = 1` in
`Q`, hence `[x, u] = 1` in `K` by the embedding, hence `u = 1` in `G` (in `G * ⟨x⟩`, `x` commutes with no nontrivial
element of `G` — free product normal form). ∎

Two remarks on the hypothesis:
* The embedding is needed **into the quotient of `J`**, not of `F₂`: `⟨⟨R'⟩⟩_J ∩ F₂ = ⟨⟨R', θ'(R')⟩⟩_{F₂}`, and the
  relations `θ'(R') = 1` are exactly what makes `N' ≤ ker` work. (The prover's text says "quotient of `J`": correct.)
* By Tietze, `Q ≅ (J * K)/⟨⟨h_g g⁻¹ : g ∈ S ∪ {x}⟩⟩` (map `K → Q`, `g ↦ h_g`, is well defined since `r_j(h) = R'_j`;
  inverse on `J` the inclusion). So the hypothesis of Theorem J is "the factor `K` embeds in the quotient of the
  free product `C₂ * C₂ * C₂ * K` by the relators `h_g g⁻¹`".

**Theorem SC-Embed (LS Corollary V.9.4, p. 278).** Let `F = *_{i∈I} G_i` be a free product, `R ⊆ F` symmetrized
(§2.1) and satisfying C′(1/6) with respect to syllable length. Then each `G_i → F/⟨⟨R⟩⟩` is injective.

Applied with `I = {0,1,2,3}`, `G₀ = G₁ = G₂ = C₂`, `G₃ = K`, `R` = symmetrization of `{h_g g⁻¹}`, it gives the
hypothesis of Theorem J. This is the *weak* statement actually used: only the factor `K` must embed, and only
nontrivial elements of length 1 must survive. Neither the full Greendlinger lemma nor the solution of the word
problem nor the CEP is needed — but every known proof of even this weak statement goes through Greendlinger's lemma
over free products (§2).

### 1.3 Flags

1. **Piece bound off by one (harmless).** The prover argues pieces have length ≤ 17 and uses `6·17 = 102 < 109`.
   The symmetrized set over the free product also contains the conjugates `y⁻¹ · h_g · (g⁻¹y)` that split the
   `K`-syllable (`y ∈ K ∖ {1, g⁻¹}`, length 110), and a piece can start with the partial syllable `y⁻¹`; the correct
   bound from distinct length-17 windows is **18** (Lemma W, §4). Since `6·18 = 108 < 109` and `< 110`, C′(1/6) still
   holds, with almost no slack. Any shortening of the certificate must keep `6(L+1) < n+1`.
2. **`K`-syllables in the windows.** The prover's 1,308 windows use one symbol per generator. That is correct only if
   the six elements `a, b, t, s, c, x` and their inverses are pairwise distinct in `K` (true for Collatz, but it must be
   proved; it also needs `g ≠ 1`, used anyway for the relators to have length `n+1`). Robust alternative: check all
   windows with every `K`-syllable replaced by **one wildcard symbol** `★`; then Lemma W needs only `g ≠ 1`. Our search
   (§6) finds wildcard certificates as easily as plain ones.
3. **Nontriviality of the `K`-letters.** Lemma W needs `g ≠ 1` in `K` for all `g ∈ S ∪ {x}`. For Collatz this follows
   from the HNN model `Collatz/Group.lean` (`a, b, t, s, c` are nontrivial there) and `x` is free; for KLR it must be
   shown (any nontrivial quotient detecting each generator suffices).
4. **Span (F4).** `LetterRep.span` uses the four normals `1, x, pad₀, pad₁`. With two letters only `1, α, β` are
   "head" normals, and for `α ↦ U = [1 4; 0 1]`, `β ↦ V = [1 0; 4 1]` they span only the 3-space of matrices with
   equal diagonal entries. The prover's argument (`improved-gadget.txt` §3: if every normal had equal diagonal, every
   `θ'(g)g` would be trivial and `E` free) shows some relator normal completes the span; for an explicit instance we
   simply check one 4×4 determinant (§4). Alternatively add one palindromic word `g` (e.g. `αβα`) to `𝒯'`: then
   `θ'(g)g = 1` in `F₂`, so `N'` is unchanged, at the cost of one normal (4 vertices).
5. **Parity of `m`.** `refl_iff_mutEquivSC2m` needs `Even m` (`EmatP`/`EmatQ` invertibility). `m = 3(r+1)` is even iff
   `r` is odd: Collatz `r = 7` ✓ (`m = 24`), KLR `r = 9` ✓ (`m = 30`). Otherwise pad with one palindromic normal.
6. **Alphabet.** Our generic layer (`MembershipN.lean`, `LetterRep.lean`, `theta`, `HasGens`, `FrameHead`) is stated
   for `FreeGroup (Gen k)`; `Gen k` has `2k+3 ≥ 3` letters, never 2. The rank-2 instance needs a copy of that layer
   over an arbitrary finite alphabet (or `Fin 2`), ~600–900 lines of mostly mechanical adaptation (§5).
7. **Sizes in the prover's text.** "98 vertices" is `4m + 2` (two data vertices, our SC3 track); with our committed SC2
   architecture it is `4·24 + 4 = 100`.
8. **Not used / out of scope.** The CEP version (Ol'shanskii) and the "congruence approximation" corollary
   (`collatz quiver.txt` §4) play no role. The local numerical checks reported by the prover (rank 24, mutations of
   single reflections) are irrelevant once the global theorem is formal.

### 1.4 Variant B (cheaper on the Tang side, larger quiver)

Keep `F = FreeGroup (Gen 0) = F(x, pad₀, pad₁)` with `pad₀ = α`, `pad₁ = β`, and keep `x` as a genuine free letter,
realized in `J' = C₂^{*4}` as `x = t₃t₀` with a fourth involution `t₃` not occurring in any relator. Then
`Q' = J'/⟨⟨R'⟩⟩ = (J/⟨⟨R'⟩⟩) * ⟨t₃⟩`, and `[t₃t₀, ũ] = t₃(t₀ũt₀)t₃ũ⁻¹ ≠ 1` whenever `ũ ≠ 1` in `J/⟨⟨R'⟩⟩` (alternating
normal form). So only **`G ↪ J/⟨⟨R'⟩⟩`** is needed (relators `h_g g⁻¹` for `g ∈ S` only, `W = |S|`), and the whole
existing layer (`Gen 0`, `LetterRep`, `FrameHead`, spanning from `repNP 0`) is reused. Cost: `𝒯 = allGens ∪ R' ∪
allGens·R'` has `4(r+1)` normals (Collatz 132, KLR 164 with SC2). The small-cancellation work is identical. Variant B
is a sensible first deliverable if the generic-layer generalization is unwelcome; the 3(r+1) route saves a further
`4(r+1)` vertices (32 / 40).

### 1.5 Why not a normal-form (Britton) proof instead of small cancellation?

Our current T1 proof of (⟸) is a free-factor argument in disguise: each generator of `G` becomes a product of *two
private* involutions (`T_a`, `T_a·a`), i.e. `2K+2` involutions in all. Getting down to *three* involutions with only
the `r` substituted relators means embedding `K` in a quotient of `J` in which the subgroup `⟨h_g⟩` is not a free
factor of anything; amalgam/HNN constructions (as in `TwoGen.lean`) always leave extra generators (stable letters)
or extra relators. We know of no Britton-only route to the 3(r+1) count; the classical tools are C′(1/6) over free
products (this blueprint) or the CEP (out of scope).

---

## 2. The small-cancellation theorem

### 2.1 Definitions (LS V.9, syllable version)

Free product `F = *_{i∈I} G_i` (Mathlib `Monoid.CoprodI G`, normal forms `Monoid.CoprodI.Word`: lists of
`⟨i, g⟩` with `g ≠ 1`, adjacent indices distinct).

* `|w|` = number of syllables of the normal form.
* `u · v` is **semi-reduced** if no syllable cancels: if the last syllable of `u` and the first of `v` lie in the same
  factor their product is `≠ 1` (they *merge*), so `|uv| ∈ {|u|+|v|−1, |u|+|v|}`. Notation `w ≡ u·v`.
* `w` is **cyclically reduced** if `|w| ≤ 1` or its first and last syllables lie in different factors; **weakly
  cyclically reduced** if `|w| ≤ 1` or its last syllable is not the inverse of its first.
* `R` is **symmetrized** if all its elements are weakly cyclically reduced and `R` is closed under inverses and under
  weakly cyclically reduced conjugates. (For `r = h·g⁻¹` with `h` a reduced `C₂`-word of length `n` and `g ∈ K∖{1}`:
  the rotations of `r^{±1}` (length `n+1`) and the split conjugates `y⁻¹·h·(g⁻¹y)` and their rotations' analogues for
  `r⁻¹` (length `n+2`), `y ∈ K∖{1, g⁻¹}` — an infinite set, harmless.)
* A **piece** is an element `b` with `r₁ ≡ b·c₁`, `r₂ ≡ b·c₂` for distinct `r₁, r₂ ∈ R`.
* **C′(λ)**: `|r| > 1/λ` for all `r ∈ R`, and `r ≡ b·c` with `b` a piece implies `|b| < λ|r|`.

### 2.2 Statements needed

* **SC-Embed** (target, §1.2): C′(1/6) ⟹ every factor embeds in `F/⟨⟨R⟩⟩`.
* **Greendlinger (weak form, over free products)** (LS §V.9, the free-product version of LS Theorem V.4.4, from
  which Cor. 9.4 is deduced; `λ = 1/6`): if `w ∈ ⟨⟨R⟩⟩`, `w ≠ 1`, `w` weakly
  cyclically reduced, then some cyclic permutation of `w` contains a subword `s` of some `r ∈ R` with
  `|s| > (1−3λ)|r| = |r|/2`. Hence `|w| ≥ 4` (`|r| ≥ 7`), so no nontrivial factor element (length 1) lies in
  `⟨⟨R⟩⟩`, which is SC-Embed.
* For the formalization the **minimal statement** is: *a reduced C′(1/6) diagram over `F` with at least one region
  has boundary length ≥ 2* (in fact ≥ 4). We recommend proving the standard boundary-region lemma (below) since the
  extra cost is small and it is the form in which the curvature argument naturally comes out.

### 2.3 Paper proof outline (what the formalizer implements)

**(P1) Diagrams over free products.** A *diagram* is a finite connected planar map `M` (see §2.4 for the encoding)
whose oriented edges carry labels `λ(e) ∈ ⋃_i (G_i ∖ {1})` with `λ(e⁻¹) = λ(e)⁻¹`; edges are grouped into *arcs*
(maximal paths through vertices of degree 2). The label of a path is the product of its edge labels in `F`. Conditions:
(i) the boundary label of each inner region, read from some corner, is an element of `R` read as a semi-reduced product
of its edge labels — consecutive edges with labels in the same factor *merge* at the corner; (ii) for an interior
vertex all of whose incident edge-ends carry labels of one factor `G_i`, the product of the corner contributions is
`1` in `G_i` (an "`i`-vertex"; this is where finite factors such as `C₂` and splittings of `K`-syllables live).
**Van Kampen (⟹):** if `w ∈ ⟨⟨R⟩⟩` then there is a diagram whose boundary label is `w` (equality in `F`; boundary read
as a semi-reduced product after folding). Construction: write `w = ∏ uⱼ rⱼ uⱼ⁻¹` (`PresentedGroup` / normal closure
induction), build the bouquet of "lollipops" (a tree with one region glued per factor), then *fold* the boundary:
merge two consecutive boundary edges with labels in the same factor (product `≠ 1`: one edge; product `= 1`:
identify them, possibly pinching off a spherical sub-diagram which is discarded).

**(P2) Reduced diagrams.** Two distinct regions `D₁, D₂` sharing an edge are a *cancelling pair* if, read from that
edge, their labels are mutually inverse. A diagram with the minimal number of regions among all diagrams with the same
boundary label has no cancelling pair (excise `D₁ ∪ D₂` and glue the two remaining boundary arcs: fewer regions, same
boundary label). In a reduced diagram every interior arc is a piece (C′(1/6) definition), so every inner region with
no boundary edge has **≥ 7 arcs** (arc lengths, counted with the merged syllables at corners, add up to at least
`|r|`, each `< |r|/6`).

**(P3) Euler / curvature.** For a connected, simply connected planar map with `V` vertices, `E` edges (arcs),
`F` inner regions: `V − E + F = 1`. Writing `d(v)` for vertex degrees, `d(D)` for the number of arcs of `D` and
`b` for the number of boundary arcs, `2E = Σ_v d(v) = Σ_D d(D) + b`, hence

    Σ_v (6 − 2d(v)) + Σ_D (6 − d(D)) = 6 + b          (★)

(arbitrary weights: LS V.3, "[p, q]-maps", Strebel's curvature). Interior vertices have `d(v) ≥ 3` (degree-2 vertices are
absorbed into arcs; degree-1 interior vertices do not occur in a diagram without spurs), inner regions have
`d(D) ≥ 7`. The argument of LS §V.4 (Theorem 4.4, Greendlinger's lemma; proof by (★) applied to the map, with a careful treatment of boundary vertices and
of the "extremal" disks of a singular disc diagram) gives: **if `M` has ≥ 1 region, there is a boundary region `D`
with at most 3 interior arcs, so its boundary arc on `∂M` has length `> |r| − 3·|r|/6 = |r|/2`.** LS §V.9 states
that these proofs carry over verbatim once diagrams over free products are set up; the extra work is in (P1) (merging
at corners, `i`-vertices) and in the length bookkeeping of (P2).

**(P4) SC-Embed.** A nontrivial `w ∈ G_i ∩ ⟨⟨R⟩⟩` would give (P1–P2) a reduced diagram with ≥ 1 region and boundary
length 1, contradicting (P3) (`|r|/2 > 3`).

### 2.4 Diagram models compared

| model | encoding | planarity | fit for Lean | verdict |
|---|---|---|---|---|
| topological planar maps / 2-complexes in `ℝ²` | CW-complexes, Jordan curve | topology | hopeless (no Jordan curve theorem infrastructure for this; disc diagrams are singular) | no |
| **combinatorial maps** (rotation systems) | finite set of darts, fixed-point-free involution `ι` (edge reversal), permutation `σ` (rotation at vertices); vertices = `σ`-cycles, faces = `σι`-cycles, one marked outer face | **genus 0 ⟺ `V − E + F = 2`** (a purely numerical condition, kept as an invariant of the constructions) | good: `Equiv.Perm` on a `Fintype`, cycles via `Equiv.Perm.cycleFactors`/orbits; all counting is `Finset` arithmetic | **recommended** |
| pictures (Rourke, Pride, Collins–Huebschmann; Short for free products) | dual graph: discs for relators, arcs for letters | still planar | same encoding underneath (a picture *is* a combinatorial map); more natural for relative presentations | equivalent; use only if the relative-presentation reformulation (below) is chosen |
| diagram-free: Dehn algorithm / induction on derivations | products of conjugates, rewriting | none | no known proof of Greendlinger's lemma of reasonable length; Greendlinger's original 1960 combinatorial proofs are long and widely regarded as unreadable | no |

**Recommendation: combinatorial maps with Euler's formula as invariant.** Concretely:

* `structure CMap` with `darts : Type`, `[Fintype darts]`, `ι : Equiv.Perm darts` (involutive, fixed-point free),
  `σ : Equiv.Perm darts`, outer face marked; `IsDisc M : V − E + F = 2 ∧ connected` (with the outer face counted in
  `F`). Never define planarity topologically: every diagram is produced by operations (single region, gluing a region
  along a boundary arc, attaching an edge/tree at a boundary vertex, folding two consecutive boundary darts, excising a
  cancelling pair) that are proven to preserve `IsDisc` (or to split off a sphere, `V − E + F = 2` on each component).
* Work with **singular disc diagrams** (contractible planar complexes: trees of discs and arcs) from the start; they
  are closed under the operations above and are what van Kampen produces.
* Prove only the direction of van Kampen that is used (P1), and get reducedness by **minimal region count** (P2), so
  that surgery is needed only once (excision of a cancelling pair).

**Alternative worth keeping in mind (relative presentations).** Equivalently, `K ↪ Q` iff `K ↪ F₂/⟨⟨R', θ'(R')⟩⟩`;
by Tietze with a second copy `K'` this is the relative presentation `⟨K * K', α, β | h_g g⁻¹, θ'(h_g) g'⁻¹⟩` over a
free group with coefficient group `K * K'` — no torsion factors (`C₂`), so no `i`-vertices of finite factors, but twice
as many relators in the certificate and a less textbook-standard C′(1/6) theory (relative small cancellation). We
recommend LS V.9 (free products with `C₂` factors) because it is the standard reference with a complete proof.

---

## 3. Mathlib inventory (`2f9133ab`, as pinned in `lean/lakefile.lean`)

**Exists and is directly useful**
* `PresentedGroup`, `PresentedGroup.toGroup`, `mk_eq_one_iff`; our `WordProblem.IsTrivial`, `relSet`, `evalW`.
* `Monoid.CoprodI G` (free product of a family), `lift`, `of_injective`, **`Monoid.CoprodI.Word`** (reduced words) with
  `Word.equiv : CoprodI G ≃ Word G` (normal form theorem), `rcons`, `equivPair`, `NeWord`, the ping-pong lemma
  `lift_injective_of_ping_pong`; binary `Monoid.Coprod`.
* `FreeGroup`: `reduce`, `Red`, `toWord`, `FreeGroup/CyclicallyReduced.lean`, Nielsen–Schreier (non-constructive).
* `HNNExtension` with `NormalWord`/`ReducedWord` and Britton's lemma (`ReducedWord.toList_eq_nil_of_mem_of_range`) —
  used throughout `WordProblem/`; `Monoid.PushoutI` (amalgamated products) with normal forms.
* `Equiv.Perm`, cycle types and orbits (`Equiv.Perm.cycleFactorsFinset`, `SameCycle`) — the raw material for
  combinatorial maps; `Finset` sums for curvature bookkeeping.

**Exists in this project**
* The whole Tang pipeline with generic quiver theorems (`refl_iff_mutEquivSC1m`, `refl_iff_mutEquivSC2m`), `Γ(4)`
  ping-pong letter families (`PingPongN`, `repNP`), the fast verified evaluators and exporters (`Collatz/Fast2.lean`,
  `Collatz/Decimal.lean`, `Exec/ExportCollatz.lean`), `Collatz/Group.lean` (an HNN model of `G_C` in which the
  nontriviality of the generators, needed by Lemma W, is a short computation).

**Missing (to be built)**
* Syllable length, semi-reduced products, (weakly) cyclically reduced elements and symmetrized sets over `CoprodI`;
  pieces; C′(λ).
* Any notion of planar graph, combinatorial map, rotation system, face, Euler characteristic of a map (Mathlib's
  `SimpleGraph` has no planarity; `Algebra/Homology/EulerCharacteristic` is homological and unusable here).
* Van Kampen diagrams, van Kampen's lemma, reduced diagrams, Lyndon/Strebel curvature, Greendlinger's lemma, Dehn's
  algorithm, small cancellation of any kind. (A web search found no formalization of Greendlinger's lemma or van Kampen
  diagrams in Lean, Coq/Rocq or Isabelle.)

---

## 4. The certificate

### 4.1 Lemma W (window certificate ⟹ C′(1/6))

**Setting.** Factors `G₀ = G₁ = G₂ = C₂` (generators `t₀, t₁, t₂`), `G₃ = K`. Words `h₁,…,h_W` over `{0,1,2}` of
length `n` with no two equal adjacent letters (reduced in `J`), elements `g₁,…,g_W ∈ K ∖ {1}`, relators
`r_k = t_{h_k[0]} ⋯ t_{h_k[n−1]} · g_k⁻¹` (`n+1` syllables, cyclically reduced), `R` = their symmetrization.
Cyclic strings of length `n+1`: `c_k = h_k ★` and `c̄_k = ★ h_k^{rev}` (`h^{rev}` is `h` reversed: `tᵢ⁻¹ = tᵢ`).

**Hypothesis (Win_L).** The `2W(n+1)` cyclic windows of length `L` of the strings `c_k, c̄_k` are pairwise distinct
(`★` a single wildcard symbol for all `K`-syllables).

**Conclusion.** Every piece has length `≤ L+1`. Hence, if `6(L+1) < n+1`, `R` satisfies C′(1/6).

*Proof.* Elements of `R`: (I) rotations of `r_k^{±1}` (length `n+1`, every syllable a full symbol of `c_k` / `c̄_k`);
(II) split conjugates whose first and last syllables are proper parts `z₂, z₁` of the `K`-syllable (`z₁z₂ = g^{∓1}`,
length `n+2`), all other syllables full. Let `b` be a piece, `r ≡ b·c`, `r' ≡ b·c'`, `r ≠ r'`. Merging can only happen
at the end of `b`, and only in the factor `K` (in `C₂` a merge would be a cancellation); so syllables `1, …, |b|−1` of
`b` are syllables of both `r` and `r'`, the first one equal to the first syllable of `r` and of `r'`. If `|b| ≥ L+2`,
syllables `2, …, L+1` of `b` are full symbols in both words and form the same length-`L` window of the corresponding
cyclic strings; by (Win_L) the two occurrences are the same position of the same string `c_k` or `c̄_k`. So `r, r'` are
conjugates of the same `r_k^{±1}` with the same phase, and they have the same first syllable; type I/I gives the same
rotation, type II/II the same split (`z₂ = z₂'` determines `z₁`), and type I/II is impossible (the first syllables would
be `g^{∓1}` and a proper part `z₂ ≠ g^{∓1}` of it). Hence `r = r'`, a contradiction. ∎

(With one symbol per generator instead of `★`, the same proof works under the extra hypothesis that the `g_k^{±1}` are
pairwise distinct in `K`.)

### 4.2 Lengths

* Prover: `W = 6` (Collatz: `a, b, t, s, c, x`), `n = 108`, `L = 17`, `2·6·109 = 1,308` windows; pieces `≤ 18`,
  `6·18 = 108 < 109` ✓ (§1.3.1).
* Pure windows (no `★`) carry the content: `2W(n−L+1)` factors of length `L` of the `h_k` and their reversals, in a
  space of `3·2^{L−1}` reduced words; windows containing `★` are distinct among themselves automatically except for
  coincidences of the `★`-straddling factors, which the wildcard check covers.
* Shortest certificates found by a greedy search (§6), with `n = 6L+6`: Collatz `W = 6`: **`n = 66`, `L = 10`**
  (relators of length 67); KLR `W = 4`: **`n = 54`, `L = 8`** (length 55). In `α, β` letters a word of `n` involutions has
  at most `n` letters (pairs `tᵢtⱼ = α_i α_j⁻¹` with `α₀ = 1`; about `2n/3` on average).

### 4.3 Proving the certificate in Lean

* The hypotheses of Lemma W for explicit data are decidable statements about lists over `Fin 4`. Do **not** decide
  `List.Nodup` of 1,308 windows directly (quadratic, slow kernel reduction). Encode each window as a natural number
  (base 4, `< 4^L`), sort with `List.mergeSort`, and `decide` `List.Pairwise (· < ·)` of the sorted list (`Nat`
  comparisons are GMP-accelerated in the kernel); prove once that sortedness implies `Nodup` of the encodings and that
  the encoding is injective. Also `decide`: each `h_k` reduced and of even length. Expected kernel time: seconds.
* No `native_decide` is needed (project rule).
* The `FrameHyp.span` check for the explicit normals is a nonzero 4×4 determinant with entries of a few hundred digits:
  `decide` on `Int` arithmetic computed by the linear-time fold (`wfast`-style) — kernel `Nat` arithmetic is
  GMP-accelerated; feasible.

### 4.4 Entry sizes

Numerical estimate (`α ↦ [1 4; 0 1]`, `β ↦ [1 0; 4 1]`, random certificate words; scratch script in the journal):

| certificate | max normal entry | max `|bil(vᵢ,vⱼ)|` (≈ source entries) | target `n = 3` (unary) | target `n = 27` (unary) |
|---|---|---|---|---|
| prover size `n = 108` | 507 digits | 720 digits (prover: 795) | ≈ 1,730 (prover: 1,923) | ≈ 8,700 |
| shortest found `n = 66` | 350 | 483 | ≈ 1,170 | ≈ 6,100 |
| **now** (Collatz SC2, two generators) | — | 231 | 539 (binary 641) | 2,736 (binary 1,465) |

The binary spelling (`Collatz/Binary.lean`) applies unchanged (it is a statement about `G`), so large-`n` targets grow
like `O(log n)` here too. Entries grow roughly linearly in the `h`-word length, so certificate length is the knob.

---

## 5. Lean plan

### 5.1 Milestones and estimates

| id | content | lines | risk |
|---|---|---|---|
| SC-M0 | syllable combinatorics over `Monoid.CoprodI.Word`: length, semi-reduced products, weakly cyclically reduced, cyclic conjugates, symmetrization of a finite set, pieces, C′(λ); the Tietze iso `J/⟨⟨r_j(h)⟩⟩ ≅ (J * K)/⟨⟨h_g g⁻¹⟩⟩` | 800–1,500 | low |
| SC-M1 | Lemma W + window checker (sorting, encoding) + explicit Collatz/KLR certificates by `decide` | 700–1,300 | low |
| SC-M2 | combinatorial maps: darts, `σ`, `ι`, vertices/faces as cycles, degrees, Euler characteristic, singular disc diagrams, the construction operations and their Euler invariants, arcs | 2,000–3,500 | medium |
| SC-M3 | diagrams over free products (labels, merging at corners, `i`-vertices), van Kampen (⟹) by lollipops + folding, minimal ⟹ reduced (excision surgery) | 3,000–6,000 | **high** |
| SC-M4 | curvature (★), degree bounds from C′(1/6), boundary-region lemma (LS §V.4 adapted), Greendlinger weak form | 2,000–3,500 | medium–high |
| SC-M5 | SC-Embed (Cor. V.9.4) for the 4-factor free product; Theorem J's hypothesis | 200–400 | low |
| SC-M6 | Tang side: rank-2 copy of the generic layer (`MembershipN`, `LetterRep` without the `Gen`-specific span, `HasGens`, `theta`), faithful `Γ(4)` letters (e.g. `gmatH 0, gmatH 1` with the existing ping-pong of `PingPongN`, or Sanov's `U, V`), Theorem J, explicit normals + `FrameHyp` (span by `decide`), instance via `refl_iff_mutEquivSC2m` (and SC1 / SC3), sizes, Collatz & KLR final theorems, fast evaluator + exporter reuse | 1,500–2,500 | low |
| | **total** | **10,200–18,700** (+15% integration ≈ **11–21k**) | |

Variant B (§1.4) replaces SC-M6 by ~800–1,200 lines (no generic-layer copy, no span check) and uses `W = |S|`.

### 5.2 Order and gate

1. SC-M0, SC-M1 (cheap, independent, de-risk the certificate and the exact definitions).
2. **Gate:** SC-M2 + SC-M3 + SC-M4 **for free groups only** (all factors `ℤ`, no merging, no `i`-vertices): the
   classical Greendlinger lemma, ≈ 6–8k lines. Decide at the end of this step whether to continue (budget overrun
   > 1.5× ⟹ stop and keep the 196/244 instances). **User 2026-11-30: tolerance raised to 3×.**
3. Generalize M2–M4 to free products (corner merging, `i`-vertices, split syllables): +1.5–3k.
4. SC-M5, SC-M6; final theorems `collatz_quiverJ_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceJ
   (collatzTargetJ n)` with `NSC2 = 100`, and the KLR analogue (`124`), standard axioms only.

### 5.3 Risks

* **R1 (high): diagram surgery.** Excising a cancelling pair and regluing can disconnect the diagram or create sphere
  components; the invariant must be stated for singular disc diagrams, and the label bookkeeping across the cut is
  fiddly. Mitigation: minimal-region-count argument (surgery only once), operations on combinatorial maps defined by
  explicit dart permutations, a small library of "local moves" with Euler-invariance lemmas.
* **R2 (medium–high): free-product corners.** Semi-reduced readings with merging at corners, split `K`-syllables,
  `C₂` factors (`t·t = 1`), `i`-vertices. Mitigation: the free-group gate first; keep labels as syllables (one factor
  element per edge) so that merging is a property of corners only.
* **R3 (medium): boundary cases of the curvature argument** (diagrams with cut vertices, spurs, a single region,
  boundary vertices of degree 2). Mitigation: follow LS V.4 closely (it treats exactly these), or Strebel's appendix in
  *Sur les groupes hyperboliques d'après Gromov* for a self-contained curvature proof.
* **R4 (low): kernel performance** of the certificate and span checks — mitigated by sorting and linear-time folds.
* **R5 (low): thin C′(1/6) margin** (`18 < 109/6 = 18.17`): Lemma W must be proved with the exact bound `L+1`; shorter
  certificates must keep `6(L+1) < n+1`.

### 5.4 How it plugs into `Tang/`

A **new instance, not a new letter representation of `Gen k`**: the free group changes (rank 2), so neither
`LetterRep k` nor `gListP` apply as they are. New files (names indicative):
`SmallCancellation/{Words,Window,Maps,Diagrams,VanKampen,Curvature,Embed}.lean` for SC-M0…M5, and
`Tang/MembershipJ.lean` (rank-2 generic layer + Theorem J), `Tang/InstanceJ.lean` (normals `vJ`, `FrameHyp`, the SC2
quiver via `refl_iff_mutEquivSC2m`, `NJ_eq : N = 4·3(r+1) + 4`), `Collatz/QuiverJ.lean`, `KLR/QuiverJ.lean`
(explicit `h`-words, certificates, final theorems). The quiver-side theorems are reused unchanged because they are
generic in the normals.

---

## 6. Numerical experiment (cheap check of the window idea)

`docs/small-cancellation/window_experiment.py` (run `python3 -I …`, ~2 s, fixed seed):

* Random reduced words, `W = 6`, `n = 108`, `L = 17`: **20/400** sets pass (1,104 pure windows in a space of 196,608;
  birthday estimate `e^{−3.1} ≈ 4.5%`), all of them also with the wildcard check. For a passing set the longest common
  factor between distinct positions (full syllables) is 16, so pieces are `≤ 18` — consistent with Lemma W, and
  showing the prover's "≤ 17" is attained only for type-I pieces.
* Greedy construction (letter by letter avoiding used windows and palindromic windows), `n = 6L+6`: certificates
  exist for `W = 6` down to **`L = 10, n = 66`** and for `W = 4` down to **`L = 8, n = 54`** (both including the wildcard
  windows); `L = 9` (`W = 6`) and `L = 7` (`W = 4`) were not found (the pure-window count approaches the space size
  `3·2^{L−1}`).
* Entry-size estimate for the 24 Collatz normals: see §4.4; the 4-dimensional span holds in both trials.

---

## 7. References

* R. C. Lyndon, P. E. Schupp, *Combinatorial Group Theory*, Springer 1977: Ch. V §1–4 (maps, van Kampen, curvature,
  Greendlinger), §9 (small cancellation over free products; **Corollary 9.4, p. 278**: free factors embed).
* M. D. Greendlinger, *Dehn's algorithm for the word problem*, CPAM 13 (1960); *On Dehn's algorithm for the conjugacy
  and word problems*, CPAM 13 (1960).
* R. Strebel, appendix "Small cancellation groups" in Ghys–de la Harpe (eds.), *Sur les groupes hyperboliques d'après
  Gromov* (1990) — curvature proof of Greendlinger's lemma.
* A. Yu. Ol'shanskii, *Geometry of Defining Relations in Groups* (1991); *SQ-universality of hyperbolic groups*,
  Mat. Sb. 186 (1995) (CEP; out of scope here).
* H. Short, *Topological methods in group theory: the adjunction problem*, thesis (1981) (small cancellation over free
  products via pictures); C. Rourke, *Presentations and the trivial group* (1979); D. Collins, J. Huebschmann,
  *Spherical diagrams and identities among relations*, Math. Ann. 261 (1982) (pictures).
* Secondary sources confirming LS V.9.4 and the free-product C′(1/6) definition: arXiv:1409.3678 (Martin–Steenbock),
  arXiv:2111.03008, arXiv:1705.09651.
