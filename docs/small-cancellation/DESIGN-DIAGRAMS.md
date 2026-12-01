# DESIGN-DIAGRAMS: the diagram layer (gate M2–M4), refined after M0/M1

Companion to `BLUEPRINT-SC.md` (§2.3–2.4, §5). Written 2026-11-30 at the start of the gate.

## 1. Only the weak statement is needed, and it needs no Greendlinger boundary analysis

SC-Embed (`K ↪ F/⟨⟨R⟩⟩`) only needs: **a reduced C′(1/6) diagram over the free product whose boundary has length
≤ 1 has no faces.** (A nontrivial `k ∈ K ∩ ⟨⟨R⟩⟩` would give such a diagram with boundary label `k` and ≥ 1 face.)
This follows from a *global* Euler count, with no analysis of boundary regions:

* data: vertices with degree `deg v` (= number of darts ending at `v`), faces (inner + one outer), darts `= 2E`;
* `corners f` := number of darts `d` on the boundary of `f` with `deg (head d) ≥ 3` (= number of arcs of `f`);
* hypotheses: Euler `V + F = E + 2` (connected planar, `F` counts the outer face); no vertex of degree 0 or 1;
  every inner face has `corners f ≥ 7`;
* count: `Σ_v deg v = 2E`, `Σ_f corners f = S₃ := Σ_{deg v ≥ 3} deg v`, `V₃ ≤ S₃/3`; with `V = V₂ + V₃`,
  `2E = 2V₂ + S₃`, Euler gives `2V₃ + 2F = S₃ + 4`, and `F ≤ 1 + S₃/7` gives `S₃ (2/3 + 2/7 − 1) ≥ 2`: **false**.

Where the hypotheses come from, for a *minimal* diagram with boundary a single syllable:
* no degree-1 vertices: a spur would put `x x⁻¹` into a face label (relators are cyclically reduced) or give the
  outer boundary length ≥ 2;
* no degree-0 vertices: connected with ≥ 1 edge;
* `corners f ≥ 7` for inner `f`: the corners cut `∂f` into segments through degree-2 vertices; along such a segment
  the face on the other side is one fixed face `f'` (walk structure at degree-2 vertices); if `f'` is inner the segment
  label is a common prefix of two readings `r ≠ r'` (≠ by reducedness), i.e. a **piece**, so `< |r|/6`; if `f'` is
  the outer face the segment has length ≤ 1 `< |r|/6`; a face with 0 corners is bounded by one closed segment, so it
  would share all `|r|` syllables with one face — impossible by C′(1/6) / reducedness. Hence ≥ 7 segments.

So the old M4 (curvature + Greendlinger, 2–3.5k lines) shrinks to the counting lemma (`SmallCancel/Euler.lean`,
done) plus the segment argument (~300–500 lines). The weight of the gate is entirely in **maps + van Kampen +
reduction**.

## 2. Recommended data model: explicit cell data, Euler as a maintained invariant

Instead of combinatorial maps `(darts, σ, α)` with faces/vertices as permutation orbits (which needs orbit-count
lemmas for `σ * swap a b`, absent from Mathlib), use **explicit data** and keep `V + F = E + 2` as an invariant that
every construction step updates by a known amount:

* `E` edges (`Fintype`), darts `E × Bool`, reversal `α (e, b) = (e, !b)`;
* `head : E × Bool → V` (vertices a `Fintype`), `tail d = head (α d)`;
* faces `F` (`Fintype`) with a distinguished `outer`, and for each face a **cyclic boundary list** `bd f : List (E × Bool)`;
  every dart occurs exactly once in exactly one `bd f`; consecutive darts are a walk (`head dᵢ = tail dᵢ₊₁`);
* labels `λ : E × Bool → Syl G` with `λ (α d) = λ d⁻¹` (syllables; for free groups `G i = ℤ`);
* inner face labels: the cyclic word `bd f ↦ λ` is a rotation of an element of `R` (for free products later: up to
  merging at corners — see §4);
* boundary word: `bd outer ↦ λ⁻¹`-reading equals the boundary label.

The counting lemma only uses `deg`, `corners`, Euler and the per-face corner bound — all definable from this data.

## 3. Construction steps (each with explicit `ΔV, ΔE, ΔF`)

| step | effect | `(ΔV, ΔE, ΔF)` |
|---|---|---|
| single vertex | trivial diagram, boundary `1` | `V=1, E=0, F=1` |
| attach a lollipop at a boundary vertex | path `u` then a face reading `r` | `(+|u|+|r|−1, +|u|+|r|, +1)` |
| fold two consecutive outer darts with mutually inverse labels, distinct far ends | identify edges and far ends | `(−1, −1, 0)` |
| fold, equal far ends | identify edges; the region they enclosed becomes a separate (spherical) component, discarded | faces decrease |
| delete an edge between two distinct faces | merge the faces (cancelling pair removal) | `(0, −1, −1)` |

* **van Kampen (⟹)**: induction on `w = ∏ uᵢ rᵢ^{±1} uᵢ⁻¹` (normal-closure induction in `CoprodI`): bouquet of
  lollipops at one base vertex, then fold the outer boundary until it reads the reduced word of `w`.
* **reduction**: among diagrams with boundary label `w`, take one with the fewest faces. A cancelling pair (two inner
  faces reading the same element of `R` from a shared edge) is removed by deleting the edge (faces merge into one face
  whose label is `p p⁻¹`) and folding that face shut (`|p|` folds; equal-far-end folds discard spheres), giving fewer
  faces with the same boundary — contradiction. Hence every interior segment is a piece (§1).

## 4. Free products (after the gate)

Edges carry syllables. Along a face boundary, consecutive syllables of the same factor may *merge* (`SemiRed`), and
the outer boundary must be consolidated as well as folded. Plan: allow a face label to be the reduced product of its
edge labels (merges only at corners), consolidate outer edges at degree-2 vertices, and count segment lengths with
`|product| ≤ Σ |segments|` (so the `≥ 7` bound survives). `i`-vertices (all edges of one factor with product 1 around
the vertex) are just vertices for the count.

## 5. Revised estimate for the gate (free groups)

| part | lines |
|---|---|
| counting lemma (`Euler.lean`) | ~100 (done) |
| explicit diagram structure, invariants, readings | 600–1,000 |
| construction steps with `Δ`-bookkeeping | 800–1,500 |
| van Kampen (⟹) | 600–1,200 |
| reduction (minimality ⟹ pieces) + segment argument | 700–1,300 |
| weak Greendlinger for free groups | 100–200 |
| **total** | **2,900–5,300** (old estimate 6–8k) |

## 6. Implementation design (2026-11-30, second agent) — supersedes §2–3 where they differ

**Why not the loose explicit-data model of §2.** With only the number `V + F − E` as invariant, surgery breaks it:
removing a whole sphere component (e.g. a cancelling pair `D₁ ∪ D₂` that is itself a sphere) costs `−2`, and a spur
at a vertex of degree > 1 (impossible in a real map, possible in loose data) can disconnect. Some topological
rigidity (a rotation system) and a component count are needed.

**Model: rotation systems on a fixed dart type, with ghosts.**
* Darts `D := E × Bool` (`E` a `Fintype`), `α (e,b) = (e,!b)`; the map is one permutation `φ : Perm D` = "next dart
  in the face". Vertices = cycles of `σ := φ * α`, faces = cycles of `φ`, `comp` = classes of the equivalence
  generated by `d ~ φ d`, `d ~ α d` (same for `σ`).
* **Invariant `2V + 2F ≥ |D| + 4·comp`** (i.e. `V − E + F ≥ 2·comp`). Unused/deleted edges are **ghosts**: face
  `(d αd)`, two σ-fixed points; each ghost contributes exactly 0. The all-ghost map `φ = α` has equality.
* **Every operation is a sequence of swaps** `φ ↦ swap x y * φ` (then also `σ ↦ swap x y * σ`). A swap splits or
  merges one φ-cycle and one σ-cycle (`cyc ± 1`), and `comp` changes by `≤ +1` (split) / `≤ 0` (merge) /
  `≤ −1` (merge across components). Allowed swap types (invariant preserved): **(A)** φ-split; **(B)** φ-merge and
  σ-split; **(E)** φ-merge, σ-merge, across components. (Forbidden: double merge inside a component = adding genus.)
* Cycle lists `IsCyc φ ℓ` (nodup, `φ ℓᵢ = ℓᵢ₊₁` cyclically): merge `x::A`, `y::B ↦ x::A ++ y::B`; split
  `x::A ++ y::B ↦ x::A, y::B`. All face-reading bookkeeping is done with these two lemmas plus rotation.
* Operations: `attach g c` (ghost edge `g` hung into corner `c`: type E), `connect` (ghost attached at one corner,
  far end swapped into another corner of the same face: E then A), `deleteEdge a` (`face a ≠ face αa`:
  `swap a (φ αa)` type B, then `swap αa (φ₁ a)` type A), `spurRemove` (type A), `digonSplit` (type A),
  `fold` = spurRemove or digonSplit + deleteEdge. No operation ever discards anything: pinched spheres stay as extra
  components (the invariant accounts for them), deleted edges become ghosts.
* **Final count** (re-proved for this model): invariant + `comp ≥ #ghosts + 1` + no σ-fixed live dart + every face
  other than the outer face and the ghost faces has `≥ 7` corners ⟹ False. (Spheres' faces are inner faces, and
  they satisfy the corner bound by the same reducedness argument.)
* Labels `lab : D → A` with `lab (α d) = inv (lab d)`; faces are judged by a rotation-invariant predicate on their
  reading (`∈ R` for free groups; "consolidates into `R`" later for free products). van Kampen: start with one ghost
  edge as the whole diagram (boundary `y y⁻¹`), insert lollipops `c ρ c⁻¹` at the base corner (pendants + one
  connect), so the boundary product is `w`; then fold the outer face. Reduction: minimal number of inner live faces;
  cancelling pair ⟹ `deleteEdge` + `m` folds of the merged face (`c ++ c⁻¹`) gives fewer faces.
* Files: `SmallCancel/Diagram/{Perm,Map,Ops,VanKampen,Reduce,Weak}.lean`.
* **Fold spec (as implemented).** For a face `Cyc φ d₁ (d₂ :: Q)`, `fold_spec` gives `φ'` with `Euler φ'`, `ghost φ' d₂`,
  every old face disjoint from `d₁ :: d₂ :: Q` mapped by `s := sub d₂ d₁` (`rev d₂ ↦ d₁`, else identity) to a face of
  `φ'`, and `Q.map s` a face of `φ'`. Spurs (`d₂ = rev d₁`) are the case `s = id`. Labels: `lab ∘ s = lab` when
  `lab d₂ = (lab d₁)⁻¹`, so readings are unchanged except the folded face, which loses `[x, x⁻¹]`.

## 7. Free products (after the gate) — plan

Reuse everything generic (`Perm`, `Map`, `Ops`, `Labeled`, `Reduce`, `VanKampen` are generic in the label type `A`,
the inverse `inv` and the face predicate `Good`). Labels `A := Syl G`, `inv ⟨i,x⟩ = ⟨i,x⁻¹⟩`, `ev = CoprodI.of`.
* **Consolidation** `cons : List (Syl G) → List (Syl G)`: merge maximal runs of consecutive same-factor syllables
  into their product. Face predicate `Good l := ∀ k, cons (l.rotate k) ∈ symmClosure rs` (rotation-invariant by
  definition). Facts needed: `cons` of a cyclically reduced word is itself (van Kampen faces are Good); `cons` is
  unchanged by subdividing a syllable and by deleting an adjacent pair `x x⁻¹` inside a run; a rotation of a
  `Good` reading starting inside a run consolidates to a split word (that is why `symmClosure` contains them);
  `|cons (a ++ b)| ≤ |cons a| + |cons b|` and `cons (a ++ b)` is a semi-reduced product of `cons a`, `cons b`.
* **Subdivision** of an edge with a ghost (three swaps: attach, split, merge; check the swap types) — used to
  merge two consecutive outer darts `x, y` of one factor with `xy ≠ 1`: subdivide the first into `xy, y⁻¹`, fold
  `y⁻¹ y`. Boundary reduction then reaches the normal form `[k]` (`CoprodI.Word`).
* **Leaves** are no longer excluded by reducedness (`z₁ x x⁻¹ z₂` inside one run is Good); remove them by a spur
  fold in `no_monogon` (fewer live darts, readings' `cons` unchanged).
* **Segments**: runs can have many edges, so replace the window covering of `corners_seven` by an explicit
  segmentation at the corner darts; each segment `s` gives a piece `cons s` (semi-reduced prefix, `IsPiece`,
  `C6` of `Words.lean`), or lies on the outer monogon, or yields a cancelling pair / a self-inverse relator; then
  `|r| ≤ Σ |cons sᵢ| < corners · |r|/6`. A face with no corner is one closed run (whole relator shared).
* `SCHyp.self` for the Lemma W relators follows from the window injectivity with `ε₁ ≠ ε₂`.

## 8. Free products as implemented (supersedes §7 where they differ)

Specialised to `C₂ * C₂ * C₂ * K` and the Lemma W relators `rⱼ = t_{hⱼ} gⱼ⁻¹` (`gⱼ ≠ 1`).
* Labels `Lbl K := t i | k y` (`t i` an involution, `k y` a `K`-letter, possibly `y = 1`). A **relator face** reads,
  up to rotation, `word (h j) ε κ` = `t_{h j} ++ κ` (`ε = true`, `∏κ = (g j)⁻¹`) or `κ ++ t_{(h j).reverse}`
  (`ε = false`, `∏κ = g j`): exactly one `K`-run, arbitrarily subdivided. A **K-face** reads only `K`-letters with
  product 1. Diagrams use `Good' = relator ∨ K-face`; final diagrams have no K-faces.
* No subdivision operation (merging by subdivision has a termination problem when the dart is a bridge of the
  face). Instead **pinch**: a `K`-run `Y` with `∏Y = 1` between two equal letters `t i … t i` of a face is cut off as
  its own K-face by one φ-splitting swap (`connect_diag`), then `t i t i` is folded. The "innermost pair" lemma
  (free-product normal forms, `CoprodI.Word`): a word whose value lies in `K` and that contains a `t`-letter has
  such a pattern.
* Outer face: all `K`-letters, value `≠ 1` (from `k ≠ 1`); it may be long — runs adjacent to it lie inside one
  `K`-run, so they meet one block.
* Reductions, all decreasing the number of live darts (plain induction): `t`-letter in the outer face (pinch +
  fold); K-face (absorb into the face across one of its edges: relator face → its `K`-run gets longer, K-face →
  merge, outer face → outer grows; a K-face closed under `rev` is a whole component, destroyed by splitting it
  into monogons and pairing them into ghosts); leaf (spur fold); matched window (cancelling pair: delete a shared
  `t`-edge, the merged face has value 1, pinch/fold it down to a K-face).
* Corner count at the level of **blocks** (the `n+1` symbols of `strW`): every `L+1` consecutive blocks of a relator
  face contain a corner dart, else the run through them has `L` interior full blocks that appear reversed in the
  neighbouring face, and window injectivity (`hinj`, with `strW h (!ε) = (strW h ε).reverse`) gives the same relator
  at the same phase with opposite orientation: a cancelling pair, or (same face) `ε = !ε`. Covering: `7(L+1) > …`,
  i.e. `corners ≥ ⌈(n+1)/(L+1)⌉ ≥ 7` since `6(L+1) < n+1`.

### §8 addendum (as finished, 2026-11-30)
* `KFace` is now the **trivial face**: nonempty reading of value 1 (any letters). A cancelling pair (C5) or a merge
  therefore leaves a `Good'` face directly; trivial faces are then removed one step at a time.
* Main induction `no_valid` (FreeProd/Main.lean), on live darts, case order:
  1. `t`-letter on the outer face → `move_outer_t`;
  2. a non-relator (hence trivial) inner face: contains a `t` → `move_inner_t` (innermost pattern, pinch via
     `split_face` with the face exempt, `fold_inner`, `unexempt`); all-`K` with an edge to another face → outer
     neighbour: `move_absorb_outer` (`deleteEdge_outer`, merged face becomes outer, `rebase`), relator neighbour:
     `move_merge_inner` + `relGood_replace`, trivial neighbour: `move_merge_inner` (value 1); face closed under `rev`
     → `destroy_closed` (repeated `removeEdge_spec`, strong induction on face length);
  3. leaf → `move_leaf`; 4. degree-2 vertex inside a `K`-run → `move_kk`; 5. cancelling `t`-edge → `move_merge_inner`;
  6. otherwise `FinalFP`, and `count_false` + `corners_seven_FP` give the contradiction.
* `embed_K` = `vanKampen` (y₀ := the `K`-letter `k`) + `no_valid`; `embed_K_relW` restates it for `prodW (relW ..)`.

## §9. SC-M5 as implemented (2026-11-30)
* `Embed.lean` (generic): `J = CoprodI (Fin 3 → C₂)`, `subst h : F(Fin k) → J` (`g_j ↦ t_{h j}`),
  `QJ = J/⟨⟨subst h '' relSet rels⟩⟩`, `kToQ : ⟨Fin k | rels⟩ → QJ`. `kToQ_injective` from `embed_K_relW` through
  `psi : QJ → P = (C₂*C₂*C₂*K)/⟨⟨relW⟩⟩` (identity on the `tᵢ`, `psi ∘ kToQ = mk ∘ ofK`); `tietze : QJ ≃* P`;
  `subst_mem_iff : subst h w ∈ ⟨⟨subst h '' R⟩⟩ ↔ w ∈ ⟨⟨R⟩⟩`.
* `K = G * ⟨x⟩` is `⟨Fin (k+1) | liftRels rels⟩` (relators along `castSucc`; `x = last`).
* Nontriviality of the generators: Collatz directly (`a`: affine rep on `ZMod 5`, `a ↦ x+1`, `t, s ↦ 2x`; `b,t,s,c`:
  exponent sum mod 2; `x`: exponent sum). KLR: the generator `S` is not detected by any abelian quotient (Thue rule
  `00101 → 100` under `η` forces `S = 1` there), and a nonabelian rep would depend on the huge rule `U₃ → V₃`.
  **Twist instead**: present `K` on `y_j = g_j x` and `x` (`twistRels`: `g_j ↦ y_j x⁻¹`), assign the certificate
  words to `y_j, x`; then every generator maps to the transposition under the constant map to `C₂`, so all are
  nontrivial for any `G`. The effective images are `h_{g_j} = h_j h_x⁻¹` (only matrix entries grow, not the quiver).
  The M6 Theorem J takes a general hom `ψ : F(Fin (k+1)) → J` with `ψ w ∈ ⟨⟨ψ '' R⟩⟩ ↔ w ∈ ⟨⟨R⟩⟩`.

## §10. SC-M6 as implemented (2026-12-01, Variant A)
* `Tang/MembershipJ.lean`: the generic layer of `MembershipN`/`LetterRep` over an arbitrary alphabet `A`
  (`thetaA`, `TsetJ`, `NsubJ`, `MsubJ`, `HasGensJ`, `RepJ` without a span field, `mem_NJ_iff_refl`, `frameHyp_vJ`
  given the span, `vJ_mod4`, `lamJ_mod4`).
* `SmallCancel/TheoremJ.lean`: `F₂ = FreeGroup (Fin 2)`, `iota : α ↦ t₁t₀, β ↦ t₂t₀`, `iota_theta` (conjugation by
  `t₀` is `θ`), `pairW` (`t_a t_b = e_a e_b⁻¹`), `TLJ = [α, β, R'_j, αR'_j, βR'_j]`, `commJW`, the free-product
  lemma `isTrivial_of_comm` (permutation rep on `Bool × G`), **`theoremJ`** for any `ψ` with the embedding property.
* `SmallCancel/QuiverJ.lean`: `repF2` (`gmatH 0`, `gmatH 1`; `genH_injective`), the spanning condition `span_TLJ`
  (`z ⊥ 1, α, β ⇒ z ∈ ℤ(1,0,1,−1)`, so one relator normal with `W₁₁ − W₀₁ − W₀₀ ≠ 0` suffices; checked by
  `decide +kernel` on the data fold `w4`, `toMat_w4`), twisted images `hFtw`, **`isTrivial_iff_mutEquivJ`**
  (`12 (r+1) + 4` vertices). `ComputJ.lean`: `primrec_tgtJ`, `undecidable_quiverJ`.
* `CollatzJ.lean`: **`collatz_quiverJ_iff`** (`Mat 100`). `KLRJ.lean`: `klr_head` (lazy kernel reduction of
  `klrRels.head?` to `S⁻¹D⁴SD⁻¹`, ~5 s), **`klr_quiverJ_iff`**, **`klrSourceJ_undecidable`** (`Mat 124`).
