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
