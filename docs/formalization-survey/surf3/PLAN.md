# SURF3 plan refinement: FeST classification in Lean (refines `surf2/FEST-PLAN.md`)

Sources: [FeST] Felikson–Shapiro–Tumarkin, arXiv 0811.1703 (`docs/papers/fst-mutfinite-0811.1703/src/quivers41.tex`);
[FST] Fomin–Shapiro–Thurston §13 (`docs/papers/fst-math0608367/src/main.tex`, Def 13.1, Thm 13.3, Fig 13.?).
Lean dir `lean/QuiverMutation/FeST/`.

## Exact target statements
* [FeST Thm 6.1] connected, non-decomposable, mutation-finite, order > 2 ⇒ mutation equivalent to one of
  E6, E7, E8, Ẽ6, Ẽ7, Ẽ8, X6, X7, E6^(1,1), E7^(1,1), E8^(1,1).
* [FeST Main Thm] connected skew-symmetric n×n, n ≥ 3, finite mutation class ⇒ B = B(T) of an ideal triangulation
  (dart model: ∃ connected `Gluing D`, `e : Fin n ≃ Arc G.α`, `B i j = G.Bmat (e i) (e j)`) or mutation equivalent
  to one of the eleven.  (iii) of the task prompt: FeST's Main Theorem has no separate n = 2 clause (n ≥ 3 only);
  nothing to add.
* Converse: B(T) mutation-finite (`Surfaces.Gluing.mutationClass_finite`) and the 11 classes are finite.

## Definitions (FeST/Blocks.lean)
* `BType` = I | II | IIIa | IIIb | IV | V | pt (pt = FeST's "single vertex"; its vertex counts as an outlet, which
  does not change the class of decomposable quivers). Vertex orders / matrices (FST Fig. "Blocks of types I–V",
  read off the LaTeX picture coordinates):
  I: 0→1; II: 0→1→2→0; IIIa: 1→0, 2→0 (0 outlet); IIIb: 0→1, 0→2; IV: 0→1, 1→2, 2→0, 1→3, 3→0 (0,1 outlets);
  V: 0→1, 0→2, 1→3, 1→4, 2→3, 2→4, 3→0, 4→0 (0 outlet).
* `BlockEmb V` = type + injective vertex map `Fin size → V` (no two vertices of one block identified).
* `Decomp B` = Fintype-indexed family of `BlockEmb`s with: every vertex covered; two distinct block-vertices with
  the same image are both outlets (of different blocks, by injectivity); no three distinct block-vertices with the
  same image; `B = Σ_k push (f k) (mat (t k))` (summation = cancellation of opposite arrows / weight-2 arrows).
  For connected B this is exactly FeST Def 4.1 (= FST Def 13.1; FST's pre-cancellation connectivity is implied).
* `Decomposable B := Nonempty (Decomp B)`.

## (1) Decomposable ⇔ B(T)   [FST Thm 13.3]
(1a) Every `G.Bmat` is decomposable. Formula: `B(G) a b = Σ_{d ¬SF} ([a∈λd][b∈λσd] − [b∈λd][a∈λσd])`,
  `λ d = {a | chi a d = 1}` (all a with π(a) = arc of d). Per non-self-folded triangle Δ with fibres
  F_i = λ(σ^i d), |F_i| ≤ 2, the contribution is the cyclic tripartite matrix T(F0,F1,F2); a uniform table
  (27 size patterns, `decide`) writes T as a sum of blocks: (1,1,1) II, (1,1,0) I, (2,1,1) IV, (2,1,0) III,
  (2,2,1) V, (2,2,0) four I, (2,2,2) four II (4-punctured sphere), (1,0,0)/(2,0,0) pt's.  Global validity:
  each arc a lies in λ d for ≤ 2 non-SF darts, never two of one triangle, and a 2-element fibre occurs once.
(1b) Decomposable ⇒ ∃ connected gluing with B = B(G) (if B connected).  Pieces: I/II/pt = one triangle,
  III/IV = outer triangle + one self-folded triangle, V = outer + two self-folded; matched outlets glued,
  unmatched outlets get a cap triangle (FST proof of Thm 13.3). B(G) computed by the same λ-formula.
Corollaries: decomposability is mutation invariant (flip = mutation, `Surfaces.flip_Bmat`/`gmutate_Bmat_eq_flip`);
  decomposable ⇒ mutation-finite, |entries| ≤ 2 in the whole class.

## (2) "⇐"
* Surface quivers mutation-finite: transport `mutationClass_finite` along `e`.
* 11 exceptional classes finite: certified closed sets of canonical matrices (mutation at every vertex lands on a
  relabelled member, explicit permutation witness), checked by `decide +kernel`; big ones (Ẽ8, E8^(1,1), E8?) in
  `QuiverMutationHeavy/` if needed.

## (3) "⇒"
(3a) [FeST Thm 2.6] connected, n ≥ 3: some quiver in the class has |b| ≥ 3 ⇒ infinite class.
(3b) Restriction lemma: full subquivers of decomposable quivers are decomposable (per-block-type deletion table,
  `decide`).  Lemma 6.4 (`Tang.gmutate_submatrix`).
(3c) Non-decomposability of E6, X6 [DO Prop 4, 6]: certified search (bounded number of blocks ≤ 2n).
(3d) [FeST §6 enumeration] orders 7..11: every connected mutation-finite quiver containing a subquiver mutation
  equivalent to E6 or X6 is equivalent to one of the 11 (extension certificates: infinite via path to |b| ≥ 3, or
  equivalence path to a listed representative).  Unconditional theorem.
(3e) [FeST Thm 5.2] minimal non-decomposable ⇒ ≤ 7 vertices (§4 razval Props 4.4/4.5, §5 Lemmas 5.3–5.10): the
  bulk (~1700 paper lines, many figure-carried cases).  Needs its own multi-session program.
(3f) [FeST Thm 5.11 / Cor 5.12] enumeration of mutation-finite quivers of order ≤ 7 (+ decomposition certificates,
  + E7/Ẽ6/X7 class members contain E6/X6-equivalent subquivers).  Then Thm 6.1 and the Main Theorem.

## Plan for FeST Thm 5.2 (minimal non-decomposable quivers have ≤ 7 vertices) — §4–§5 case analysis
Setting: S minimal non-decomposable (non-decomposable, every S∖u decomposable; S connected), |S| ≥ 8. Goal: S
decomposable (contradiction). Mutation-finiteness is NOT assumed. Tools available in Lean: `Decomposable`,
`FibSys` (fibre-system view: B = Σ_j T(F_j); a vertex in a 2-element fibre lies in no other triangle, so its row
is determined by that triangle: this is FeST Remark 4.3 "dead-end edges do not cancel"), `Decomposable.submatrix`.
Dependency order (paper labels):
1. Prop 4.4 (razval1): cut vertex b, components with sizes in [3, n−3] ⇒ S decomposable; proof: decompositions of
   S∖a₂ restricted to ⟨S₁,b⟩ and of S∖a₁ restricted to ⟨S₂,b⟩, glued at outlet b; case table "razval1_" (one
   block type per row) showing no block of S∖a₂ meets both S₁ and S₂∖a₂.
2. Prop 4.5 (razval2) + Cor 4.6 (after2): two "cut vertices" b₁, b₂ (S = ⟨S₁,b₁,b₂,S₂⟩, S₁ ⊥ S₂, b₁ b₂ not
   joined): same gluing with two outlets; long case table (razv2_31, razv2_32, razv2_321, e1, e2).
   Lean: state gluing of fibre systems along ≤ 2 outlets: if S∖a₂ has a fibre system whose triangles split into
   those inside ⟨S₁,b's⟩ and inside ⟨S₂,b's⟩∖a₂ with b's in singleton fibres, and similarly for S∖a₁, then S has
   one (take the S₁-side triangles of the first and the S₂-side triangles of the second).
3. Lemma 5.3 (no5): no decomposition of S∖x contains a block V (uses Prop 5.4 (5is5) + razval).
4. Lemma 5.5 (no4): no block IV (case table bl4_, bl4_221, bl4_2222, bl4_321, bl4_422). Cor 5.6: valence ≤ 4.
5. Lemma 5.7 (no3): a valence-4 vertex v lies in no block III of S∖x (x non-neighbour of v).
6. Lemma 5.8 (wrong4): v of valence 4, x non-neighbour: Θ_{S∖x}(v) = two II blocks meeting only at v (tables
   wr4_11, wr4_2111, wr4_2121, wr4_22112, wr4_22122, wr4_222).  Lemma 5.9 (wrong3): valence 3 ⇒ Θ = II + I.
7. Cor 5.10 (nodouble): no double edges.
8. Final assembly (formalizable now, unconditional criterion): if S has no double edges, valence ≤ 4, every
   3-cycle oriented, every edge in ≤ 1 3-cycle, every vertex in ≤ 2 3-cycles and (in 2 3-cycles ⇒ no other edge;
   in 1 3-cycle ⇒ ≤ 1 other edge), black edges form a forest of max degree ≤ 2 ⇒ S decomposable (3-cycles = II,
   remaining edges = I).  [Fibre system: one triangle per 3-cycle with singleton fibres, one 2-fibre triangle per
   black edge.]
Formalization strategy: every lemma is "local": it concerns the ≤ 2 triangles at a vertex and the triangles
meeting its link, plus the razval gluing. Represent local configurations by small explicit fibre systems on
`Fin k` (k ≤ 10) and discharge each figure-case by `decide` on the local picture, after a general lemma
transporting a global fibre system to the local picture around v (rows of dead ends determined; at most two
triangles at each vertex). The razval gluing lemma is the only global step. Estimated 8–15k lines.
Prerequisite also for Thm 5.11 / Cor 5.12: non-decomposability of E6 and X6 (local configuration check, see
journal), enumeration of mutation-finite classes of order ≤ 7 with decomposition certificates.
