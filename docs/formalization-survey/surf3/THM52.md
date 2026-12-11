# FeST Thm 5.2 — SURF5b proof plan (fibre-system language)

Setting `MND S` (FeST/MND.lean): S skew, non-decomposable, every S∖u decomposable, n = |V| ≥ 8.
Consequences: S connected; every proper full subquiver decomposable (SND: a non-decomposable subquiver on
< n vertices is a contradiction); `MND.cut` (razval1): no vertex b separates a connected A with
3 ≤ |A| ≤ n−3 from the rest; `glue2` (Glue2.lean): gluing along a non-adjacent 2-separator.
Φ_y := a fibre system of S∖y (`MND.fib`).

Goal: `LocCrit S` (FeST/FinalCrit.lean) ⇒ S decomposable ⇒ contradiction.  LocCrit ⇔
 (simple) no double edge; (orient) every pairwise adjacent triple is a cyclic 3-cycle;
 (matching) no "diamond" (edge vw with two common neighbours); (three) no induced claw (⇒ with matching:
 val ≤ 4).

## Tools (FibSys facts, no global hypotheses)
* Twin lemma (Twin.lean): ≥ 3 in-neighbours of a vertex in a FibSys ⇒ two of them are twins (equal rows).
* Crossing (Crossing.lean): u,w in one triangle, Q(u,w)=0 ⇒ same fibre (twins) or u,w in two common
  triangles with opposite orientation ("crossing pair"; rows opposite off {u,w}: anti-twins).
* TL2 (to prove): twins u,u' (N(u) ≠ ∅) in a FibSys either share a fibre, or share no triangle and every
  m ∈ N(u) lies in one triangle with u and one with u'; then the vertex set W of the triangles of u,u' is
  closed (every triangle meeting W is one of them) ⇒ W is a union of components.  [Twins with a common
  triangle in different fibres would be crossing ⇒ rows equal and opposite ⇒ N(u) = ∅.]
* TE (twin extension): u,u' twins in S, Φ_u has u' in exactly one non-degenerate triangle, singleton
  ⇒ add u to that fibre ⇒ S decomposable.
* Refined GlueData: C1 conditions only needed for separator vertices lying on both sides.

## y-twin counting (replaces FeST Lemmas 5.3/5.5 + Cor 5.6, given NT)
NT := no u ≠ u' with S(u,·) = S(u',·).  Fix v, I = in-neighbours, |I| ≥ 3 (|I| ≤ 4 always: FibSys bound
in S∖y).  For y ∈ Y := V ∖ ({v} ∪ I), S∖y is decomposable and v has in-neighbours I there, so (twin lemma)
some pair p ≠ q in I has S(p,z) = S(q,z) for all z ≠ y; by NT they differ exactly at y.  So y ↦ pair is
injective.  |I| = 3: pairs {p,q} (label y1), {q,r} (label y2) force {p,r} to differ at two places ⇒ ≤ 2 labels.
|I| = 4: S∖y has two disjoint fibre pairs (a perfect matching of I) all labelled y; two matchings form a
4-cycle, the third matching's pairs then differ at two places ⇒ ≤ 2 labels.  Hence |Y| ≤ 2, i.e.
n ≤ |I| + 3 ≤ 7.  So for n ≥ 8: |I(v)| ≤ 2, |O(v)| ≤ 2, val ≤ 4.
Claw (three): independent a,b,c ∈ N(v), say a,b ∈ O(v), c ∈ I(v); in Φ_y (y ∉ N[v]) two of them share a
triangle at v: same fibre ⇒ (a,b) y-twins; different fibres ⇒ crossing pair (a,c) or (b,c) ⇒ y-anti-twins.
Given NT + NAT (no exact anti-twins) each relation pins y; (a,b) twin-label and (a,c) anti-label force (b,c)
to differ at two places ⇒ ≤ 2 labels ⇒ |V ∖ N[v]| ≤ 2 ⇒ n ≤ 7.

## Status (SURF5b)
Formalized (std axioms): FinalCrit (`LocCrit.decomposable`), `MND.cut`, TwinFib (TL2), Triple.lean
(`triple`, `MND.in_triple`, `MND.out_triple`, `MND.claw`).  Hence (once NT is proved) **val ≤ 4**
(= FeST Cor 5.6) follows at once from `in_triple`/`out_triple`.

## Status update (end of SURF5b session)
Also DONE (std axioms): K4.lean (`MND.no_K4`, `MND.closed`, `FibSys.share_one`), ND.lean
(**`MND.no_double`** = FeST Cor 5.10, **`MND.simple`** = LocCrit.simple; tools `FibSys.insBefore`
(re-insertion gadget with matrix lemmas), `FibSys.budget`, `MND.cut_or_two`, `MND.closed_small`).
LocCrit status: skew ✓, simple ✓ (`MND.simple`); three ⇐ `MND.claw` + NT + NAT0; matching ⇐ K4 (`MND.no_K4`
with `MND.simple`) + K4−e diamonds (counting over far y: cases (α)/(γ) twice ⇒ `relOff_two` ⇒ exact pair ⇒
NT/NAT0; otherwise (β) hollow for ≥ 3 far y ⇒ HT); orient ⇐ HT (acyclic triangles are hollow in every Φ_y).
Assembly once NT, NAT0, HT exist: build `LocCrit S` field by field, `LocCrit.decomposable` contradicts
`MND.nondec`; Thm 5.2 = `MinNonDec S → card V ≤ 7` by contraposition (n ≥ 8 ⇒ MND).
Template for the remaining lemmas = the ND proof (ND.lean): delete one vertex of the configuration, analyse
its partner's star in that fibre system (singleton/fibre-mate/crossing partner), re-insert via a gadget, or
reach a small closed set (`closed_small`) / a cut vertex with a set closed except through it (`cut_or_two`
+ `budget` in a far fibre system).

## NT (no exact twins) — detailed plan
a ≠ b, S a b = 0, rows equal off {a,b}; C = N(a) ≠ ∅.
1. |C| ≤ 4 (SND): else W = {a,b} ∪ 5 nbrs has 7 < n vertices, S|W decomposable; in a FibSys of S|W,
   (A) a,b share a fibre ⇒ a in one triangle ⇒ ≤ 4 nbrs; (B) no common triangle ⇒ every nbr lies in an
   a-triangle and a b-triangle ⇒ singleton ⇒ ≤ 2 nbrs per a-triangle ⇒ ≤ 4. Contradiction.
2. Far vertices Y = V ∖ ({a,b} ∪ C), |Y| ≥ n − 6 ≥ 2.  For y ∈ Y, TL2 in Φ_y:
   (A_y) a,b dead ends in t_y = ({a,b}, O(a), I(a)) (rigid; all |S a c| = 1);
   (B_y) W_y (vertices of a-/b-triangles) closed in S∖y, connected ⇒ cut at y unless |W_y| ≥ n − 2.
3. (A) for two far y: |O(a)| = 2 ⇒ O(a) dead ends for both ⇒ N_S(r) = {a,b} ∪ I(a) ⇒ closed set
   {a,b} ∪ O(a) separated by I(a) (|I(a)| ≤ 1: cut / component; |I(a)| = 2: component).  Same for I(a).
   |O(a)|,|I(a)| ≤ 1: re-insertion: refined GlueData A = {a,b}, sep = C, A-side t_y, D-side Φ_b; the
   conditions fail only if a has a fibre-mate/crossing partner in Φ_b (third twin / anti-twin), or the
   C×C entries of (a's star in Φ_b + triangles inside C) differ from t_y's (then the edge r→l comes from a
   triangle ({r},{l},{d}) ⇒ r,l saturated ⇒ cut at d), or a dead end of t_y meets D.
   Leaves: twin leaves at r (TE in Φ_b; third twin leaf ⇒ SND: r with three twin in-leaves and another
   neighbour is non-decomposable on 5 vertices; crossing partner = anti-leaf ⇒ SND on 5–6 vertices).
4. (B)-big (|W_y| ≥ n − 2, n ≤ 12): every c ∈ C saturated by one a- and one b-triangle; extra vertices of
   W_y have neighbourhood C (fibre-mates / crossing partners of a, b).  Three pairwise twins with
   neighbourhood C force |C| ≤ 2 (pigeon at c ∈ C ⇒ a pair in case (A) ⇒ dead ends block the third).
   Example n = 8: octahedron ∪ {y, r}, r a leaf at y: killed by TL2 in Φ_r + three-twins.
Experiment: min-non-dec quivers with twins exist at orders 4–6, none at order 7 (scripts5b/twins2.log).

## Still to design in detail
* NT (no twins): via TL2 in Φ_y: (B) ⇒ cut lemma unless |W_y| ≥ n−2; (A) for two far y ⇒ the triangle
  ({u,u'}, O(u), I(u)) is rigid; |O| or |I| = 2 ⇒ more twins / closed sets ⇒ cut lemma; |O|,|I| ≤ 1 ⇒
  re-insertion (refined GlueData A = twins, C = N(u)) or glue2 on the separator O ∪ I.
* NAT (no anti-twins), ND (no double edges: u ⇒ w forces u,w exact anti-twins with S(u,w)=2 and all other
  neighbours common; re-insert u into Φ_u at w's triangles' empty in-fibres; sub-cases fibre-mate /
  crossing partner of w).
* K4: not decomposable with simple edges (FibSys argument) ⇒ SND.
* Diamond / acyclic triangle: "hollow triangles" (FeST Lemma 5.8 Case 2.1.1.2: re-insertion of a vertex).
