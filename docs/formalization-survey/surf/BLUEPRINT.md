# SURF blueprint: quivers from triangulated surfaces (Fomin–Shapiro–Thurston) in Lean

Agent SURF, 2026-12-08. Lean dir `lean/QuiverMutation/Surfaces/`, journal `docs/formalization-survey/agents/SURF.md`.

Sources (downloaded):
* [FST] S. Fomin, M. Shapiro, D. Thurston, *Cluster algebras and triangulated surfaces. Part I: Cluster
  complexes*, Acta Math. 201 (2008) 83–146, arXiv math/0608367 → `docs/papers/fst-math0608367/src/main.tex`.
  Numbering checked against the LaTeX counters (theorem counter shared, per section).
* [FeST] A. Felikson, M. Shapiro, P. Tumarkin, *Skew-symmetric cluster algebras of finite mutation type*,
  JEMS 14 (2012) 1135–1180, arXiv 0811.1703 → `docs/papers/fst-mutfinite-0811.1703/src/quivers41.tex`.
* [FN] Fomin–Neville, `docs/papers/fomin-neville-2406.03604/COQ-9.tex` (Prop 16.10 = `pr:punctured-annulus`).

## 0. Summary of the plan

| Milestone | Content | FST refs | Est. Lean lines | Status |
|---|---|---|---|---|
| M1 | dart encoding of ideal triangulations; arcs; self-folded triangles; π_T; B(T); skew; entries in {0,±1,±2} | Def 2.1, 2.6, Rem 2.8, Def 4.1 | 400 | — |
| M2 | flips; **flip = mutation** (incl. self-folded triangles); folded-arc trick | Def 3.5, Prop 4.8 | 1200 | — |
| M3 | **mutation-finiteness**: class of B(T) finite, all entries ≤ 2; class ⊆ {B(T') : T' ideal triangulation of the same surface} up to relabelling | Cor 12.2, Prop 12.3 (⊆) | 300 | — |
| M4 | invariants (punctures, boundary components and their marked points, rank, Euler characteristic) preserved by flips; tagged triangulations (Def 9.2/Lemma 9.3 model), B(T) of tagged T, tagged flip = mutation | Prop 2.10 (combinatorial form), Def 9.2, 9.6, Lemma 9.7 | 700 | — |
| M5 | **flip-connectivity modulo isomorphism**: two triangulations with the same invariants are related by flips and an isomorphism; hence all B(T) of one (S,M) are mutation-equivalent, class = {B(T)} | Prop 3.8 (mod mapping class group), Prop 4.10, Prop 12.3 (⊇), Prop 7.10 | 4000–6000 | — |
| M6 | [FN, Prop 16.10] in general (once-punctured annulus, any n1, n2) | FN Prop 16.10 | 400 | needs M5 |
| M7 | Felikson–Shapiro–Tumarkin classification | FeST Thm 6.1 etc. | 20k+ (blueprint only) | — |

## 1. The encoding (M1) and why it is faithful

**Data.** A *gluing* on a finite type `D` of *darts* (= sides of triangles, each with the orientation induced by
its triangle) is a pair of maps `σ α : D → D` with
* `σ ∘ σ ∘ σ = id`, `σ d ≠ d` (triangles = `σ`-orbits, all of size 3; `σ d` is the side following `d` in
  clockwise order),
* `α ∘ α = id` (gluing; `α d = d` means `d` is a boundary segment, otherwise `{d, α d}` is an arc).

This is literally FST Remark 2.8 ("start with a finite collection of disjoint oriented triangles, take a partial
matching of their sides, glue the triangles along the matched sides, making sure that orientations match")
and is dual to the trivalent fat-graph model of FST Remark 2.9 (loops allowed ⇔ self-folded triangles).
Orientation compatibility is automatic: gluing `d` to `α d` reverses the orientation induced from the two
triangles.

**Correspondence with FST Def 2.1–2.6.** For a gluing, the glued surface is a compact oriented surface with
boundary, the vertices (classes of corners under `d ~ σ(α d)` for glued `d`) are the marked points, interior
vertices are punctures, boundary edges are the fixed points of `α`; the images of the glued sides are pairwise
compatible, distinct, essential arcs (an Euler count shows there is no triangulated unpunctured monogon or digon,
so no arc is contractible and no two arcs are isotopic), and they form a maximal collection, i.e. an ideal
triangulation. Conversely, cutting (S, M) along an ideal triangulation gives a gluing. Self-folded triangles
are the triangles with two sides glued to each other. FST's exclusions (Def 2.1) are realizable as gluings only
for the once-punctured monogon (1 triangle), the unpunctured triangle (1 triangle, no arcs) and the
thrice-punctured sphere (2 triangles); all statements below hold for them too, so no exclusion is needed in
Lean (where needed, statements are for all gluings).

**Arcs.** `Arc α := {s : Sym2 D // ∃ d, α d ≠ d ∧ s = s(d, α d)}` (depends on `α` only). Flips change `σ` and
keep `α`, so `B(T)` and `B(f_k T)` are matrices on the same index type, and the label of every arc other than
`k` is unchanged, exactly as in FST Prop 4.8 ("the labeling of all other arcs remains unchanged"); the arc `k`
keeps its label for the new diagonal.

**B(T) (FST Def 4.1).** `arcOf d : Option (Arc α)`; `SF d` = the triangle of `d` is self-folded
(`α d = σ d ∨ α (σ d) = σ² d ∨ α (σ² d) = d`); `π a` = the remaining side of the self-folded triangle folded
along `a` if that side is an arc, else `a` (when it is a boundary segment the surface is a once-punctured
monogon and both choices give a zero row); `χ a d = [arcOf d = some (π a)]`;

  `B a b = Σ_{d : D, ¬SF d} (χ a d · χ b (σ d) − χ b d · χ a (σ d))`.

For a non-self-folded triangle `Δ = (d, σd, σ²d)` the three sides are distinct, so the inner sum over `d ∈ Δ`
is exactly FST's `b^Δ_{ab}` (1 if `π b` follows `π a` clockwise, −1 if counter-clockwise, 0 otherwise).
Lemmas: `B_skew`, `abs_B_le_two` (only the ≤ 2 darts of the arc `π a` contribute, each by ±1 or 0).

Index type for library compatibility: `Matrix (Arc α) (Arc α) ℤ` with `Tang.gmutate`, `Tang.grelabel`,
`Tang.GMutEquiv`; transport to `Mat n` by `Tang.mutEquiv_reindex_iff` when needed.

## 2. Flips = mutations (M2)

**Flip (FST Def 3.5).** For a dart `e1` with `e2 = α e1 ∉ {e1, σ e1, σ² e1}` (the arc is not the folded side of
a self-folded triangle, FST: "cannot be flipped" otherwise), write `x_i = σ e_i`, `y_i = σ² e_i`. The quadrilateral
has boundary `x1 y1 x2 y2`; the new triangles are `(e1, y1, x2)` and `(e2, y2, x1)`:
`σ' : e1 ↦ y1 ↦ x2 ↦ e1, e2 ↦ y2 ↦ x1 ↦ e2`, `σ' = σ` elsewhere, `α' = α`. Symmetric in `e1 ↔ e2`, so it is a
flip of the arc. Lemmas: `flip` is a gluing; flipping twice gives the original gluing up to the dart swap
`e1 ↔ e2` (so `B (flip (flip G)) = B G`).

**Prop 4.8 (`flip_B`):** `B (flip G e1) = gmutate (arc e1) (B G)`.
Proof (locality + finite check):
1. All six darts `S6 = {e1,x1,y1,e2,x2,y2}` are distinct; outside `S6`, `σ' = σ` and `SF' = SF`.
2. `π` changes only for an arc whose old and new `π`-values both have all their darts in `S6`
   (cases: `α x1 = y1` / `α x2 = y2` — inner arc of an old self-folded triangle with loop `k`;
   `α y1 = x2` / `α y2 = x1` — becomes the inner arc of a new self-folded triangle with loop `k`).
   Hence the sum over darts outside `S6` is unchanged for every pair `a, b`, and it vanishes when `a = k`.
3. Inside `S6`: everything is determined by the gluing pattern of `{x1,y1,x2,y2}` (10 partial matchings) and by
   the "local kind" of `a`, `b` (which block of `S6` is hit by `π a` before/after). The identity
   `L'(a,b) − L(a,b) = corr(L(a,k), L(k,b))` and `L'(k,b) = −L(k,b)` is checked by `decide` over the finite model
   (262 cases; checked in Python first: `surf/scripts/flip_local_check.py`). The 16 failing combinations are
   exactly "π a is a folded arc", excluded by the lemma *π a is never folded* (old) / *π' a never folded* (new).

**Folded-arc trick (needed for M3; this is what tagged arcs do, FST Def 7.2 / Def 9.6):** if `a` is folded with
arc loop `r`, then rows/columns `a` and `r` of `B` coincide and `B a r = 0`, so `B = grelabel (swap a r) B` and
`gmutate a B = grelabel (swap a r) (B (flip G r))`. If the loop is a boundary segment, row/column `a` vanish
and `gmutate a B = B`.

## 3. Mutation-finiteness (M3)

* **Cor 12.2 (`mutationClass_finite`):** `{gmutateSeq ks (B G) | ks}` is a finite set; together with
  `abs_mutateSeq_B_le_two`: every matrix in the mutation class has entries in {0, ±1, ±2} (the reason FST give).
* **Prop 12.3 ⊆ (`mutateSeq_B_eq_relabel_flipSeq`):** for every `ks` there are a flip sequence `fs` and a
  permutation `π` with `gmutateSeq ks (B G) = grelabel π (B (flipSeq G fs))`.
Proof: the set `{grelabel π (B G') : G' gluing on D with α' = α, π}` is finite and closed under `gmutate` (M2 +
folded-arc trick + `Tang.grelabel_gmutate`). **No flip-connectivity is needed** for Cor 12.2.

## 4. Invariants and tagged triangulations (M4)

* Vertex classes via `ρ d = σ (α d)` on glued darts; punctures; boundary successor `bsucc` on boundary darts
  (rotate around the end vertex); boundary components = `bsucc`-cycles, `c_i` = cycle lengths; rank `n`;
  `F` = number of triangles; `χ = p − n + F` (= V − E + F with V = p + c, E = n + c).
* Flips preserve `α`, `F`, the boundary darts, `bsucc`, the number of punctures (explicit bijection of vertex
  classes). FST Prop 2.10 `n = 6g + 3b + 3p + c − 6` becomes the identity `n = 3p + c − 3χ` with
  `g := (2 − χ − b)/2`; integrality of `g` (parity of `χ − b`) via permutation signs (`sign σ = 1`,
  `sign α = (−1)^n`).
* **Tagged triangulations (FST Def 7.1, 9.2, Lemma 9.3):** by Lemma 9.3, tagged triangulations are exactly
  `τ(T°, ε)` with `T°` ideal and `ε` a sign function on punctures, `τ(T°, ε) = τ(T°, ε')` iff `ε, ε'` agree off
  the punctures enclosed by self-folded triangles of `T°`; changing `ε` at an enclosed puncture swaps the labels
  of its inner arc and its loop. Lean model: `(G, ε)` with this equivalence; `B(T) := B(T°)` (Def 9.6); tagged
  flip at an inner arc = toggle + flip of the loop. **Lemma 9.7** `B(flip T k) = μ_k B(T)` then follows from M2.

## 5. Flip-connectivity modulo isomorphism (M5) — the large part

**Statement chosen.** FST Prop 3.8 (connectivity of the flip graph of ideal triangulations of a fixed (S,M),
cited from Harer/Hatcher/Mosher) concerns isotopy classes on a fixed topological surface. Without topology
libraries we prove its quotient by the mapping class group, which is exactly what Prop 4.10, Prop 12.3 and
Cor 12.2's consumers use (B(T) is MCG-invariant):

> **Conn.** Let `G1`, `G2` be connected gluings with the same number of darts and of punctures, and let
> `φ` be a bijection between their boundary darts commuting with `bsucc`. Then there are flip sequences
> `G1 →* G1'`, `G2 →* G2'` and an isomorphism `G1' ≅ G2'` (bijection of darts commuting with `σ`, `α`)
> extending `φ`.

Since homeomorphism type of (S,M) = (genus, boundary sizes, p), and `|D| = 3F` with `χ = p − n + F`, "same
`|D|`, same `p`, boundary-compatible `φ`" is "same (S,M)" (the strengthening by `φ` is needed for the induction
and is true: every orientation-compatible boundary correspondence extends to a homeomorphism).
Consequences: **Prop 4.10** (`B G1`, `B G2` mutation-equivalent, via the iso-induced arc bijection),
**Prop 12.3 ⊇**, **Prop 7.10** (tagged, mod MCG; via enclosing notched punctures and toggling).

**Proof plan (induction on the rank n; every engine reduces n):**
* *Degree reduction lemmas* (local, proved in the dart model):
  (D1) a puncture `P` of degree ≥ 2 in a gluing with another marked point has an incident flip lowering its
  degree (proof: otherwise every arc at P is a loop whose two opposite corners are P; then all triangles at P
  have all corners P, and by connectedness P is the only marked point);
  (D2) a boundary vertex on a component with ≥ 2 marked points and ≥ 1 incident arc has a lowering flip;
  (D3) a vertex on a 1-marked-point boundary component with ≥ 3 arc ends (and another marked point) has a
  lowering flip. Iterating gives: P enclosed by a self-folded triangle; an ear at Q; a 1-point boundary
  component enclosed by a loop ("holed monogon").
* *Engines* (each = removal + insertion + IH + lifting of flips/isos through insertion):
  E1 remove an enclosed puncture (contract the once-punctured monogon; inverse: insert a once-punctured digon
  at an edge; needs *location independence*: insertions at the two darts of an edge and at two sides of a
  triangle are flip-related inside a once-punctured digon / once-punctured triangle — finite, by `decide` on the
  region, lifted by a region-substitution lemma);
  E2 remove an ear at a boundary vertex `Q` and at `φ(Q)` (no location independence needed);
  E3 remove an enclosed 1-point boundary component (holed monogon; location independence as in E1);
  E4 one marked point only (closed once-punctured, or one boundary component with one marked point, genus ≥ 1):
  cut along a non-separating loop (exists: the dual graph has ≥ F edges so some edge is not a bridge), apply the
  IH to the cut surface with the boundary correspondence on the two new boundary darts (orientability makes the
  cut pattern forced), reglue.
* Base cases: gluings with ≤ 2 triangles (finite enumeration).

Files (planned): `Surfaces/Vertex.lean` (vertex classes, degree), `Surfaces/Iso.lean`, `Surfaces/Region.lean`
(substitution), `Surfaces/Degree.lean` (D1–D3), `Surfaces/Engines*.lean`, `Surfaces/Conn.lean`.

## 6. [FN, Prop 16.10] in general (M6)

"Any quiver arising from a triangulation of a once-punctured annulus is not totally proper." FN's proof:
restrict to a full subquiver coming from a once-punctured annulus with one marked point on each boundary
component. Plan: an explicit triangulation `T0` of the once-punctured annulus with `(n1, n2)` marked points
containing a sub-triangulated once-punctured annulus `(1,1)` whose arcs carry the quiver `quivAnn` of
`COQ2/Exceptional.lean` as a full subquiver (`B(T)|_{arcs inside a subsurface} = B(T|subsurface)`); total
properness is hereditary (`COQ2/SubCOQ.lean`) and a mutation-class property (`not_tp_of_mutEquiv`); M5 makes
every triangulation of that surface mutation-equivalent to `T0`.

## 7. FeST classification (M7, blueprint only)

[FeST, Main Theorem]: a connected skew-symmetric mutation-finite matrix of size ≥ 3 is the adjacency matrix of a
(tagged) triangulation of a bordered surface or mutation-equivalent to one of 11 exceptional classes
(E6, E7, E8, Ẽ6, Ẽ7, Ẽ8, E6^(1,1), E7^(1,1), E8^(1,1), X6, X7). Ingredients:
1. FST §13 Thm 13.3: block-decomposable ⇔ B(T) of a tagged triangulation (needs M1–M4 + a block calculus).
2. FeST Thm 5.2 (minimal non-decomposable quivers have ≤ 7 vertices): long case analysis on block decompositions
   of subquivers (Lemmas 5.3–5.10, "razval" lemmas).
3. FeST Thm 5.11 + §6: enumeration of all mutation-finite classes of order ≤ 10 with certified finiteness /
   infiniteness (the paper uses Keller's applet; in Lean: exhaustive kernel computation, mutation-infinite
   certificates via |b| ≥ 3, cf. `FNPair/`, and finite class enumeration), Derksen–Owen X6, X7 non-decomposable.
4. FeST Lemma 6.4/Cor 6.3 (extension lemma) to stop at order 11.
Estimate: far beyond the current task; depends on M1–M5 and on a large certified computation.

## 8. Risks / decisions
* M5's statement is Prop 3.8 modulo the mapping class group (documented in every docstring); isotopy-level
  Prop 3.8 would need a combinatorial model of arcs up to isotopy (normal coordinates) — not planned.
* The finite identity in M2 is checked by `decide` on a small model; the transfer lemmas are the bulk of M2.

## 9. Status (2026-12-08)
Lean: `lean/QuiverMutation/Surfaces/` (26 files, ~6.6k lines, no sorry, axioms propext/choice/Quot.sound).
* M1–M3 complete; M4 invariants complete (tagged model open).
* M5: engines E2 (ear removal, `ear_step`) and E1 (puncture removal via insertion `insP` + location independence,
  `e1_step`), degree reductions D1 (punctures) and D2 (boundary), base cases (triangle, once-punctured monogon,
  annulus A(1,1), thrice-punctured sphere), class predicate `Genus0B` preserved by the reductions; dispatcher
  `connUpTo_genus0`; headline `flip_connected_genus0` and `prop_4_10_genus0`.
* Open: E3 (remove a 1-point boundary component; needs holed-digon insertion + location independence, analogous to
  E1) for genus 0 with b ≥ 3; E4 (one-vertex cut along a non-separating loop) for genus ≥ 1; tagged model and
  Prop 7.10; FN Prop 16.10 in general (needs an explicit family of triangulations of the once-punctured annulus
  with a (1,1)-sub-annulus and `B` of a subsurface = full subquiver; the mutation-class input is now available
  from `prop_4_10_genus0`); FeST classification (blueprint only).

## Status update (coordinator, 2026-12-08, from SURF2)
E3 (one-marked-point boundary), E4 (one-vertex cut), flip-connectivity for all surface types (`Surfaces2.flip_connected`), Prop 4.10 and Prop 12.3 (iff) for all surfaces, tagged triangulations (`TagTri.tflip_B` = FST Lemma 9.7, `TagTri.prop_7_10`, `prop_7_10_closed`), and FN Prop 16.10 in general (`Surfaces2.fn_prop_16_10`, tagged version) are DONE. Remaining: FST Lemma 9.3 (identification of the tagged model, topological), FeST classification (plan: `docs/formalization-survey/surf2/FEST-PLAN.md`).
