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

## Status after SURF5c (2026-12-11)
DONE (std axioms, no sorry): **`MND.no_exact`** (NE.lean: no exact twins and no non-adjacent exact anti-twins),
**`MND.three`** (= LocCrit.three), `MND.in_le_two`/`out_le_two` (FeST Cor 5.6), plus tools: Exact.lean
(ε-TL2 `pair_cases`, `MND.snd` = FibSys of any S|P with |P| < n, crossing/mate lemmas, `two_partners`,
`nonadj_nbrs_le_four`, `cross_where`), GlueX.lean (re-insertion gluing: Φ's A-triangles + Ψ's non-A triangles;
explicit gadget fibre systems `FibSys.one/two`).
REMAINING for LocCrit: `orient` (no acyclic triangle) and `matching` (no diamond; K4 done).

## HT analysis (SURF5c, for the successor)
KEY TOOL that worked for NE: SND with a witness. For any P ⊇ configuration with |P| ≤ 7 < n, `MND.snd` gives a
FibSys Θ of S|P; choose P to contain vertices that break unwanted alternatives; if Θ forces two vertices u,u' to
be mates/crossing for every such P, then u,u' are an exact pair ⇒ `no_exact`.
(O1) Acyclic a→b→c, a→c: via Θ on P={a,b,c,w}: a,b,c hollow (three distinct triangles, all singleton), hence every
  w∉{a,b,c} has (S a w, S b w, S c w) ∈ {(0,0,0), (−1,1,0) "Z_ab", (0,−1,1) "Z_bc", (−1,0,1) "Z_ac"}.
  With in/out_le_two: |Z_ab|,|Z_bc| ≤ 1, |Z_ac| ≤ 2.
(O2) |Z_ac| ≤ 1: if z≠z' ∈ Z_ac then Z_ab = Z_bc = ∅ (in_le_two at a / out_le_two at c), N(b) = {a,c}; for every
  P ⊇ {a,b,c,z,z'} (|P| ≤ 7): z,z' mates in t_ac, or z crosses b (z ∈ t_ab∩t_bc ⇒ N_P(z) = {a,c}), or z' does.
  S z z' = 0; a distinguishing u0 exists (no_exact); P = {a,b,c,z,z',u0,u1} with u1 ∈ N(z)∖{a,c} ⇒ all three
  alternatives fail ⇒ N(z) = {a,c} ⇒ z exact anti-twin of b ⇒ no_exact ✗.
(O3) Mutation route for orient: T := gmutate b S has T a c = 2; T non-decomposable (`Decomposable.gmutate`,
  `gmutate_gmutate`); T∖u decomposable for u ≠ b (`Tang.gmutate_submatrix`). If T∖b decomposable, T is MND ⇒
  `MND.no_double` ✗. Else T' := T∖b is MinNonDec of order n−1: for n ≥ 9 T' is MND and contains a ⇒ c ⇒
  `no_double` ✗. For n = 8 (GAP): in T', N(a) = {c} ∪ Z_ac, N(c) = {a} ∪ Z_ac (T a w = S a w + [S b w]₊,
  T c w = S c w − [S w b]₊ and O1), |Z_ac| ≤ 1 (O2): Z_ac = ∅ ⇒ T' disconnected ✗ (MinNonDec.qconn);
  Z_ac = {z}: pendant {a,c} at cut vertex z; `glue1` on T' works (X1 via the double edge) EXCEPT when z has a
  leaf w in T' (X2 fails: SameNb). Leaves at z need a separate argument (include all leaves into K; or show z
  has a free slot in a FibSys of T'∖{a,c} obtained from T'∖a by deleting the leaf c).
(O4) Mutation route for matching: diamond v→w, w→c→v, w→c'→v (c≁c'; orientation from `orient`). T := gmutate v S
  has a claw {w,c,c'} at v; a copy of `MND.claw` assuming only "T∖y decomposable for y ∉ {v,w,c,c'}" (true:
  μ_v(S∖y)) gives an exact pair in T; (c,c') twins ⇒ twins in S ✗ (mutation at a common neighbour preserves
  exact twins); (w,c) anti-twins in T ⇔ in S: {v,w,c} is a 3-cycle with S v z + S w z + S c z = 0 ∀ z
  ("balanced triangle" = inner triangle of a degree-3 puncture). If T is MND: no_exact(T) ✗. If T∖v is MND
  (n ≥ 9): the anti-twins persist in T∖v (or are isolated ⇒ disconnected) ⇒ no_exact(T∖v) ✗. GAP n = 8.
(O5) Direct route (all n): GlueX with A = triangle (or puncture interior), B = its outer neighbours, Φ = explicit
  hollow/puncture gadget, Ψ ∈ {Φ_a, Φ_b, Φ_c}. All conditions hold except C2 (Ψ's A-triangles must contribute
  nothing on B×B). Failure modes: for Ψ = Φ_b, a crossing partner of a (z ∈ Z_bc with z → Z_ab∪Z_ac) or of c;
  for Ψ = Φ_a, a b-triangle (z_bc, b, z_ab). Each failure is a specific local configuration; not yet closed.
  Diamond analysis in Θ: c,c' mates, or exactly one of them hollow (puncture around {v,w,h} with outer
  vertices: the other of c,c' and the extra neighbours d of v, e of w); h is the same for all far y (else
  c,c' both ~ d,e ⇒ exact twins ✗).
Recommended next step: close the n = 8 gaps of (O3)/(O4) (or refactor `no_double`, `no_exact`, `claw` to
"MND except at one vertex b" with b not in the configuration), then assemble LocCrit.

## Status after SURF5d (2026-12-11): DONE
HT closed without an n = 8 gap, by mutation + gluing at a cut vertex (FeST/Pendant.lean, Orient.lean,
Matching.lean, MainThm.lean; std axioms):
* orient (`MND.no_acyc`/`MND.orient`): T = μ_b S has a ⇒ c. T∖b is decomposable by `pendant_dec` ({a,c} is a
  pendant pair at the unique z ∈ Z_ac; glue1 at z with all leaves of z put on the side of a, c; |Z_ac| ≤ 1 by
  claw + no_K4; Z_ac = ∅ contradicts connectivity of a would-be MinNonDec T∖b). So T is MND ⇒ `no_double` ✗.
* matching (`MND.no_diamond`/`MND.matching`): oriented diamond ⇒ T = μ_v S has a claw; `claw_of` (claw lemma
  needing only deletions outside the claw) ⇒ exact pair in T; twins (c,c') pull back to S ✗; anti-twins (w,c) ⇒
  in T∖v, w and c are leaves at the second in-neighbour of w ⇒ `leaves_dec` (glue1) ⇒ T MND ⇒ `no_exact T` ✗.
* `MND.locCrit`, `fest_thm_5_2` (MinNonDec ⇒ card ≤ 7), `fest_classification`, `fest_classification_iff`,
  `fest_main_theorem` (surface form).
