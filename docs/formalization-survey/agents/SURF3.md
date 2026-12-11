# SURF3 journal

## Goal
FeST classification (Felikson–Shapiro–Tumarkin 0811.1703, Thm 6.1 + FST Thm 13.3) in Lean, dir
lean/QuiverMutation/FeST/, docs docs/formalization-survey/surf3/. Order: (1) block decompositions <=> surface quivers
(dart model); (2) "<=": surface quivers mut-finite + 11 exceptional classes finite (certified); (3) "=>" FeST §5-6.
Status messages to main after (1) and (2). Rules: COMMON.md.

## Current state
2026-12-08 (end of session): parts (1), (2) complete; (3) pieces 3a/3b/3c/3e + Lemma 6.4 complete; see HANDOFF.
Earlier: PART (1) DONE (all std axioms, CheckAxioms.lean). Files: Blocks (defs), Local (triangle table),
SurfDecomp (`Bmat_decomposable`), Piece (puzzle pieces, decide), BlockSurf (`Build.G`, `Build.e`, `Bmat_e`,
`Build.connected`, `decomposable_iff_gluing`), Mutation (`Decomposable.gmutate(Seq)`, `MutFinite`, `QConn`,
`mutFinite_of_gluing`, `Decomposable.mutFinite`, `decomposable_iff_gluing_conn`).
(2) DONE (std axioms): FeST/Cert.lean (checker), CertX7.lean, CertE6ell.lean, E7ell/ (4 parts), E8ell/
(32 parts; 14 CPU-min, 50 s wall), Exceptional.lean (11 quivers qE6..qX7, `exceptional`, `exceptional_mutFinite`,
`MutEquivTo`, `IsExceptionalType`), Converse.lean (`mutFinite_of_surface_or_exceptional`,
`mutFinite_of_decomposable_or_exceptional`). Mutation.lean also has `MutFinite.submatrix`,
`MutFinite.of_gmutateSeq_eq`, `mutFinite_of_sub`. Generators: scripts/gen_cert.py, scripts/gen_sub.py.
(3a) DONE: FeST/Less3.lean `fest_thm_2_6` (connected, n ≥ 3: MutFinite ↔ all |entries| ≤ 2 in class;
DO max-arrows argument made effective: grow3 / three_not_mutFinite on BBH.cycQ triples).
(3b) DONE: FeST/FibSys.lean (fibre systems ⇔ block decompositions; `FibSys.decomposable`, `FibSys.ofDecomp`,
`FibSys.comap`, `Decomposable.submatrix` = FeST Remark 4.2).
(3c) DONE: FeST/Twin.lean: twin lemma (3 in/out-neighbours of a vertex in a decomposable quiver ⇒ two are
twins), `not_decomposable_of_triple`, `exceptional_not_decomposable` (all 11), `IsExceptionalType.not_decomposable`,
`not_decomposable_of_mutEquivTo`.
(3e) DONE: FeST/Three.lean `do_thm_4` (connected 3-vertex: MutFinite ↔ triple ∈ allowed3, 28 triples),
`tri_allowed_of_mutFinite` (local 3-vertex filter for enumerations).
NEXT: (3) pieces: (3a) less3 DONE (DO Thm 4 / FeST Thm 2.6), restriction lemma, non-decomposability of E6/X6,
(3d) §6 enumeration orders 7..11 (theorem for quivers containing E6/X6 up to mutation).

## Plan
docs/formalization-survey/surf3/PLAN.md. Build: docs/formalization-survey/surf3/scripts/build.sh File

## Thm 5.2 plan
Written in docs/formalization-survey/surf3/PLAN.md, section "Plan for FeST Thm 5.2".

## Log
- 2026-12-08 start.
- (1) done; status message sent to main.
- (2) done; status message sent to main.
- (3a) Thm 2.6, (3b) submatrix, (3c) twin lemma / exceptional non-decomposable, (3e) DO Thm 4, Lemma 6.4 done;
  Thm 5.2 plan written to PLAN.md (coordinator request). Session ended with final report.

## HANDOFF
DONE (all std axioms, FeST/CheckAxioms.lean, build: `lake build QuiverMutation.FeST.CheckAxioms`):
- (1) FST Thm 13.3 dictionary: `Decomposable` (Blocks.lean), `Bmat_decomposable` (SurfDecomp), `decomposable_iff_gluing`
  (+ `_conn`, BlockSurf), mutation invariance `Decomposable.gmutate(Seq)/grelabel`, `Decomposable.mutFinite` (Mutation).
- (2) converse: `exceptional` (11 quivers, Exceptional.lean), `exceptional_mutFinite` (certs CertX7, CertE6ell, E7ell/,
  E8ell/ + subquiver reductions), `mutFinite_of_surface_or_exceptional`, `mutFinite_of_decomposable_or_exceptional`.
- (3) pieces: `fest_thm_2_6` (Less3), `Decomposable.submatrix` (FibSys), twin lemma + `exceptional_not_decomposable`,
  `IsExceptionalType.not_decomposable` (Twin), `do_thm_4` + `tri_allowed_of_mutFinite` (Three), `fest_lemma_6_4`
  (Mutation), `MutFinite.submatrix`, `MutFinite.of_gmutateSeq_eq`, `mutFinite_of_sub`.
NOT DONE (precisely):
- FeST Thm 5.2 (min. non-decomposable ≤ 7 vertices): plan in surf3/PLAN.md §"Plan for FeST Thm 5.2". Useful tools
  now: FibSys view (2-element fibre vertices are in no other triangle; twin lemma style local arguments).
- FeST Thm 5.11 / Cor 5.12 (enumeration orders ≤ 7 + decomposition certificates) and §6 enumeration (orders 7..11).
  Plan: classes reps L_k; extension candidates R + vertex, weights in [-2,2] (fest_thm_2_6), pruned by the 3-vertex
  filter `tri_allowed_of_mutFinite`; survivor counts (scripts/ext_count.py): E6 732, X6 36, E7 2190, Ẽ6 2190, X7 23,
  E8 6564, Ẽ7 6564, E6^(1,1) 1460, Ẽ8 19686, E7^(1,1) 4375, E8^(1,1) 13123 (~57k total). Each survivor needs an
  infiniteness path (to |b| ≥ 3) or an equivalence certificate (use Cert-tree codes: path to a code in the target
  class tree; trees exist for E_k^(1,1), X7; build trees for E7, E8, Ẽ6, Ẽ7, Ẽ8 with gen_cert.py). Kernel-side
  enumeration must be a pruned search with a completeness lemma (no 5^10 brute force). Missing graph lemma: a
  connected quiver with a connected full subquiver on U (|U| < n) has a vertex v ∉ U with S∖v connected (max-distance
  vertex from U).
- FeST Thm 6.1 and the Main Theorem "⇒" depend on all of the above.
Tooling: scripts/quivers.py (mutation, canonical forms, classes), exceptional.py (the 11, labels = Lean),
gen_cert.py (certificates; split mode), gen_sub.py (subquiver embeddings), localcheck.py, ext_count.py.

# SURF4 (continuation of SURF3; same journal)

## SURF4 Goal
"Only if" direction + full FeST classification (Main Theorem / Thm 6.1), complete and unconditional:
graph lemma, FeST Thm 5.2 (min. non-decomposable <= 7 vertices), Thm 5.11/Cor 5.12 (certified enumeration
orders <= 7), §6 extension enumeration (orders 7..11), Thm 6.1, `fest_classification`. Status messages to main
after Thm 5.2 and after the enumerations. Rules: COMMON.md (no subagents, no git writes, no conditional results).

## SURF4 Current state
2026-12-08 (late): certified enumerations done or building; Thm 5.2 = only missing piece.
DONE (build OK): Enum/{Code,Search,Search4,Quad,FibCert,Frame,Two,Glue,Reps,X2..X6,Official,Small,Grow}.lean,
FeST/MinNonDec.lean, FeST/Crossing.lean (`FibSys.crossing`, `crossing_nbrs`).
ALSO DONE: Enum/ExcReps, XE_* (29 files), ExtExc (`extendsExc_all`), Assembly (`exceptional_of_nondec_sub`),
FeST/Glue.lean (`GlueData.glue_mat`), FeST/Razval.lean (`razval1` = FeST Prop 4.4, GConn helpers).
CheckAxioms.lean extended; all std axioms (2026-12-08). Status message sent to main (enumerations).
NEXT: razval2 (Prop 4.5) + Cor 4.6; then Lemmas 5.3-5.10 and the final criterion (see plan).

## SURF4 Plan (overall proof architecture)
Main Thm by: S conn. mut-finite non-dec, order n>=3. Take minimal non-dec full subquiver S0 (well-founded);
S0 connected (union lemma: block-diagonal of decomposables is decomposable); |S0|>=3 (order<=2, |b|<=2 dec.);
|S0|<=7 (Thm 5.2); S0 exceptional type (Enum_k, k<=7); grow S0 inside S: graph lemma gives chain of connected
full subquivers adding one vertex each; Lemma 6.4 + Ext lemma (every conn. mut-finite 1-vertex extension of an
exceptional rep is exceptional type; for E8^(1,1) none) => S exceptional type.
Computational pieces (certificates, decide +kernel):
 (E) Enum_k k=3..7: every conn. mut-finite quiver of order k is MutEquivTo one of reps R_{k,j}
     (3,5,7,13,15 classes; reps tagged decomposable (FibSys cert) or exceptional). Proof: S\v conn (graph
     lemma) ~ R_{k-1,i}; Lemma 6.4: S ~ R_{k-1,i}+v; candidates (entries in [-2,2], 3-vertex filter,
     pruned search with completeness lemma); each: infinite path (to |b|>=3) or path to a rep R_{k,j}
     (order 7: or direct FibSys certificate).
 (X) Ext lemma for the 11 exceptional reps (orders 6..10), ~57k candidates after 3-filter (SURF3 count);
     maybe use any convenient class member as R to cut candidates.
Hard piece: Thm 5.2 (paper §4-5). Strategy under design.

## SURF4 Log
- 2026-12-08 start.
- Python: scripts4/qlib.py, classes.py reproduce FeST class counts 3,5,7,13,15 (orders 3..7); candidates
  (F3-filtered extensions of reps) orders 4..7: 31+213+757+3559. Ext of exceptional: see excsurv_*.log.
- Lean core DONE (builds): FeST/Enum/Code.lean (encode/mutCode on 3-bit codes, infOK/eqOK/Ct path certs,
  sound), Enum/Search.lean (F3 pruned search `iter`, `ext_of_chunks`: chunk certs => every conn. mut-finite
  extension of dec m cR is MutEquiv to a target), Enum/FibCert.lean (`decomposable_of_fibOK`).
- Enum/Frame.lean DONE (graph lemma `exists_perm_init_conn`, `transport` (Lemma 6.4 form), `enum_step`,
  `Classified`, `Extends`, MutEquiv transfer lemmas me_*). Generated Reps.lean, X2..X6.lean build
  (X6: 4 min, ~3300 certs). Python: gen_enum.py -> enum_data.pkl; emit_enum.py -> Lean.
- Finding: 4-vertex "star" filter (v adjacent to a,b,c => subquiver on a,b,c,v mut-finite) cuts E8 ext
  6564 -> 752, E7^(1,1) 4375 -> 572 (logs/f4b.log). Plan: refactor Search.lean generic in the test `ok`,
  add quadMask (closure of the 5 order-4 classes, certified closed under mutation+relabel; soundness via
  Classified 4). Ext min-survivor members: tE6 487, tE7 1458, tE8 4374 (F3 only).
- Enum/Quad.lean (quadMask, closure cert, bit_of_classified), Search4.lean (okNew4, ext4_of_chunks),
  Two.lean (classified2), Glue.lean (small_class), generated Official.lean, Small.lean (glue: extendsK,
  classifiedK, small_classK k=3..7), X2..X6 regenerated with F4 for k>=4 (certs 4:121, 5:284, 6:832).
  Generators: gen_enum2.py -> enum_data2.pkl; emit_enum2.py writes Reps/X*/Official/Small.
- Small.lean BUILDS: `small_class3..7` (conn. mut-finite order k<=7 => Decomposable ∨ IsExceptionalType),
  `classified2..7`. Enum/Grow.lean BUILDS (`grow`: ExtendsExc for all k => conn. mut-finite S with a
  connected full subquiver of type ExcT is ExcT). FeST/MinNonDec.lean BUILDS (`Decomposable.union`,
  `MinNonDec`, `exists_minNonDec`, `MinNonDec.qconn`).
- Ext data (F4): E7 251, tE6 132, X7 15, E8 366, tE7 274, E6_11 263, tE8 505, E7_11 454 (all inf),
  E8_11 1156; emit_ext.py writes ExcReps.lean, XE_*.lean (<=120 certs/file), ExtExc.lean (extendsExc_all).

## SURF4 Thm 5.2 plan (the only missing piece)
Final assembly once Thm 5.2 exists: S conn. mut-finite non-dec. order n>=3 -> `exists_minNonDec` gives U with
`MinNonDec (restr S U)` -> `MinNonDec.qconn` -> |U|>=3 (`decomposable_of_card_le_two`, entries<=2 by
fest_thm_2_6) -> |U|<=7 (**Thm 5.2**) -> `exceptional_of_nondec_sub` (Enum/Assembly.lean) -> exceptional.
Needed statement: `MinNonDec S` (S skew on Fintype V, entries |b|<=2 automatic for |V|>=3) -> card V <= 7.
Mutation-finiteness of S may also be assumed (S is a full subquiver of a mut-finite quiver), as may the
certified classification of orders <= 7 and any further certified enumeration (e.g. order 8).
Tools found (fibre-system language, FibSys = triangles with fibres of size <= 2):
 * Crossing Lemma (proved on paper, SURF4): Phi FibSys of Q, V = A ⊔ C ⊔ D, Q has no A-D edges. If a
   triangle of Phi meets A at u and D at w, then N_Q(u) ⊆ C and N_Q(w) ⊆ C. Proof: same fibre => twins
   (rows equal); different fibres => Q(u,w)=0 forces a second triangle t' with opposite orientation, u,w
   saturated (only t,t', singleton fibres), N(u) ⊆ F3 △ F3' (third fibres; common ones cancel), and each
   z in F3 △ F3' is adjacent to both u and w, so z ∈ C.
 * Gluing Theorem (razval in FibSys form): with a ∈ A, d ∈ D, S\a, S\d decomposable+connected and no
   "C-pendant pairs across", Gamma = (triangles of Phi_{S\d} meeting A) ∪ (triangles of Psi_{S\a} meeting D)
   is a FibSys of S provided the C-conditions hold (|C|=1: automatic from connectivity; |C|=2, C
   non-adjacent: need C×C entries/slots, cf. paper Prop 4.5 (2a)-(2c)).
   => razval1 (Prop 4.4) is short: crossing in Phi_{S\a2} impossible (S1 component, |S1|>=2); choose a1
   with S1\a1 having no b-leaves (max distance from b, paper's choice).
 * Uniqueness idea (not needed for approach A): for connected Q, two distinct FibSys have NO common triangle
   and every vertex is saturated in one of them (slot argument, proved on paper); Gu (arXiv 1112.1008) says
   only finitely many connected quivers have non-unique decompositions (4-punctured-sphere octahedron
   shows K >= 6). With uniqueness, compatible families Phi_x (x in V) glue when n is large; small-diameter
   and n=8 cases remain, so approach A (paper §4-5 via the two FibSys lemmas) is the recommended route.
Recommended order: Crossing Lemma, Gluing Theorem, razval1, razval2 (+Cor 4.6), Lemma 5.3/Prop 5.4 (no V),
Lemma 5.5 (no IV), Cor 5.6 (valence <= 4), Lemmas 5.7-5.9, Cor 5.10, final criterion (PLAN item 8).

## SURF4 HANDOFF
DONE (std axioms; `lake build QuiverMutation.FeST.CheckAxioms`):
- Certified classification orders <= 7: `Enum.small_class3..7` (conn. mut-finite => Decomposable ∨
  IsExceptionalType), `Enum.classified2..7` (up to mutation; reps2..7 = 2,3,5,7,13,15 classes), Enum/Small.lean.
- FeST §6: `Enum.extendsExc_all` (every conn. mut-finite 1-vertex extension of an exceptional rep of order
  6..10 is equivalent to an exceptional rep of the next order; none at order 11), `Enum.grow`,
  `Enum.exceptional_of_nondec_sub`: conn. mut-finite S with a connected non-decomposable full subquiver on
  3..7 vertices is of exceptional type (Enum/Assembly.lean).
- Graph lemma `Enum.exists_perm_init_conn`; Lemma 6.4 form `Enum.transport`; `Decomposable.union`,
  `MinNonDec`, `exists_minNonDec`, `MinNonDec.qconn` (MinNonDec.lean); `decomposable_of_card_le_two`.
- Thm 5.2 tools: `FibSys.crossing` (Crossing.lean), `GlueData.glue_mat` (Glue.lean, razval in FibSys form),
  `razval1` (Razval.lean, FeST Prop 4.4 complete; helpers GConn, exists_noncut, GConn.nbr, exists_fibSys_off,
  FibSys.one_side).
MISSING (only): FeST Thm 5.2: `MinNonDec S → card V ≤ 7` (S skew). Then the Main Theorem is ~40 lines:
  exists_minNonDec + MinNonDec.qconn + decomposable_of_card_le_two + Thm 5.2 + exceptional_of_nondec_sub.
  Plan: section "SURF4 Thm 5.2 plan" above. Next concrete step: razval2 (Prop 4.5, |C| = 2 non-adjacent
  b1,b2) via GlueData: X1/X2 from FibSys.crossing (a crossing vertex has all neighbours in {b1,b2}; paper's
  (2b) excludes it), C1 per b_i as in razval1 (neighbour on the other side; paper's (2c)), C2 for (b1,b2):
  show no triangle of Phi_A or Psi_D contains both b1 and b2 in different fibres (else S(b1,b2) != 0 or a
  cancelling partner crosses). Then Lemmas 5.3-5.10 in FibSys language (block types = fibre patterns:
  I (1,1,0), II (1,1,1), III (2,1,0), IV (1,1,2), V (1,2,2); also (2,2,0)/(2,2,2) = 4 I / 4 II).
Tooling (scripts4/): qlib.py, certlib.py (codes, paths, FibSys finder, F4 test), gen_enum2.py+emit_enum2.py
  (orders 2..7), gen_ext.py+emit_ext.py (orders 7..10), quadmask.py, build.sh. Kernel cost: X6 91 s,
  XE_* files ~1-2 min each (parallel).
- 2026-12-08 end of SURF4 session: enumerations + §6 + assembly pieces + crossing/glue/razval1 done and
  axiom-checked; final report sent. Thm 5.2 open (plan + next step in HANDOFF).

# SURF5 (continuation of SURF4; same journal)

## SURF5 Goal
FeST Thm 5.2 (`MinNonDec S → card V ≤ 7`, faithful: no mut-finiteness assumed) and then the Main Theorem
`fest_classification` + Thm 6.1 iff. Route: razval2 via GlueData + crossing, Lemmas 5.3-5.10 in FibSys form,
final criterion. Status messages to main after razval2 and after Thm 5.2. Rules: COMMON.md.

## SURF5 Current state
2026-12-08: started. Read COMMON, HANDOFF, paper §4-5 (proof style: long case tables, many uses of other
decompositions S\y; paper's razval2 proof is long and even uses Val<=4 from §5).

## SURF5 Plan / design decisions
* razval2 replaced by my own **Glue2** ("razval2-lite"), provable directly from GlueData:
  K ⊔ {b1,b2} ⊔ R = V, no K–R arrows, b1 ≁ b2, a ∈ K, d ∈ R, all S\u decomposable, Φ = FibSys(S\d),
  Ψ = FibSys(S\a). Hypotheses:
  (X1') no u ∈ K, w ∈ R\d with SameNbhd in S\d (crossing_nbrs: vertices of one triangle with S(u,w)=0 have
        equal neighbourhoods outside {u,w});  (X2') no u ∈ K\a, w ∈ R with SameNbhd in S\a;
  (C1') each b_j has a neighbour in R\d and one in K\a;
  (C2') (¬Thr K ∨ ¬Thr (R\d)) ∧ (¬Thr R ∨ ¬Thr (K\a)), where Thr X := b1,b2 have the same nonempty
        neighbourhood in X with uniform "through" orientation (z→b1 & b2→z for all z, or reverse).
  Proof of C2: a Φ-triangle meeting K containing b1,b2 is b_j's only K-side triangle (C1), so it forces Thr K;
  its cancelling partner forces Thr (R\d) (it cannot be pure-C because b_j has an R\d-neighbour).
  Applications choose d case by case (the paper's (2a)-(2c) choices become explicit).
* Twin lemma TW: twins u,u' in S + a FibSys of S\u with u' in one triangle, singleton ⇒ S decomposable.
* Then Lemmas 5.3 (no V), 5.5 (no IV), 5.6, 5.7, 5.8, 5.9, 5.10, final criterion (II per 3-cycle, I per other
  edge; needs: |b|<=1, val<=4, val-4 link = 2 disjoint edges, val-3 link = edge+point, 3-cycles oriented).
* Rejected alternatives (thought through): rigidity/uniqueness (Gu) sheaf gluing (needs Gu's theorem + n=8
  enumeration infeasible); mutation tricks; full local-model search engine (too big).
* Rigidity lemma (true, cheap, maybe useful): two FibSys with equal rows at u sharing a non-degenerate triangle
  at u have the same triangles at u (the other triangle is determined by the row minus the shared one).

## SURF5 Log
- 2026-12-08 start.

# SURF5b (resumes SURF5; same journal)

## SURF5b Goal
Same as SURF5: FeST Thm 5.2 + Main Theorem `fest_classification` + iff. Rules: COMMON.md.

## SURF5b Log
- 2026-12-11 start. Step 1: build CheckAxioms + WIP Glue2.lean (committed in 942aefbd, maybe not building).
- Build check: `QuiverMutation.FeST.CheckAxioms` OK (cached, std axioms). `FeST/Glue2.lean` BUILDS (no sorry;
  `glue1`, `glue2` = SURF5's razval2 replacement, conditions purely on S). Kept in place.
- Design (long deliberation, summary): no shortcut found (Gu's uniqueness/algorithm papers are 45pp; mutation
  route only gives the weaker "hereditarily min-non-dec" statement; computer enumeration of order 8 infeasible).
  Route = paper §5 via LC ("local criterion"): (a) |S|<=1, (b) val<=4, (c) every pairwise-adjacent triple cyclically
  oriented, (d) link of each v is a matching with #edges+#isolated <= 2  ==>  S decomposable (3-cycles = (1,1,1)
  triangles, other edges = arcs). Order: FinalCrit (FeST/FinalCrit.lean) -> generic tools (Closed set => cut
  vertex => razval1; twin extension; SND = small non-dec subquiver via cert) -> 5.3/5.5 (val<=4) -> 5.7-5.10.
  Tool notes: SND certs exist for every small non-dec quiver (mut-infinite path or exceptional, small_class).
- DONE FeST/FinalCrit.lean (compiles via lake env lean): `LocCrit` (skew, simple, orient, matching, three) and
  `LocCrit.decomposable` (fibre system `LocCrit.sys`: 3-cycles + arcs; uniq/exists_tri/three_aux). LC <=> no
  double edge, no acyclic triangle, no "diamond" (two 3-cycles on an edge), no induced claw.
- KEY IDEA (SURF5b, "y-twin counting"): for v with in-nbrs I, |I| >= 3, and every y outside {v} ∪ I, the twin
  lemma in S\y gives a pair in I whose S-rows agree off y; if S has NO exact twins (NT), the rows differ exactly
  at y, so y |-> pair is injective and the pairs form a forest (|I|=3) / at most 2 matchings (|I|=4) => |Y| <= 2
  => n <= 7. Hence NT => every vertex has <= 2 in- and <= 2 out-nbrs (val <= 4) for n >= 8. Same trick with
  crossing pairs (anti-twins, rows opposite) gives claw-freeness from NT + NAT (no exact anti-twins).
  Not covered by counting: "hollow" triangles (three pairwise-adjacent vertices from 3 distinct triangles) =>
  acyclic triangles / diamonds; double edges (u,w in two triangles; u,w exact anti-twins in S): handle by
  re-insertion (delete one vertex, extend its FibSys) + cut lemma.
  TL2 (twin structure in a FibSys): twins u,u' (equal rows, N(u) nonempty) either share a fibre, or the vertices
  of their triangles form a CLOSED set (union of components).
- DONE (compile): FeST/MND.lean (`MND`, `MND.fib`, `MND.conn`, **`MND.cut`** = razval1 in cut form),
  FeST/TwinFib.lean (`FibSys.At`, `nonadj_in_tri`, `cross_anti`, TL2 `twin_fibre_or_disjoint`,
  `twin_nbr_two`, `twin_closed`).
- KEY LEMMA "TRI" (designed, writing FeST/Triple.lean): relation x ~_{ε,y} x' := S x z = ε S x' z for all
  z ∉ {x,x',y}. If for 3 distinct y's (outside {a,b,c}) some pair of {a,b,c} is ~_{±1,y}, a common
  neighbour v of a,b,c exists, and no pair of {a,b,c} is an EXACT (±1)-twin, contradiction. Consequences
  (n >= 7, unconditional): (R1) among any 3 in-nbrs of v two are exact twins; (R2) among any 3 pairwise
  non-adjacent nbrs of v two are exact twins or exact anti-twins.  Hence LC(three)+val<=4 follow from
  NT (no exact twins) + NAT (no exact anti-twins); ND (double edge => exact anti-twins) follows from NAT.
  Remaining core: NT, NAT, hollow triangles (diamonds/acyclic triangles).
- DONE + axiom-checked (CheckAxioms.lean, std axioms): FinalCrit `LocCrit.decomposable`, `MND.cut`,
  TwinFib TL2, Triple.lean: `triple` (triple lemma), `MND.in_triple`, `MND.out_triple` (among 3 in-/out-nbrs two
  are EXACT twins), `MND.claw` (among 3 pairwise non-adjacent nbrs two are exact twins or exact anti-twins).
- Insight: exact ADJACENT anti-twins exist in LC quivers ("ears": 3-cycle with two val-2 vertices), so the
  needed statements are NT (no exact twins; twins are non-adjacent automatically) and NAT0 (no NON-adjacent
  exact anti-twins); both hold in connected LC quivers with n >= 5. Double edges => adjacent exact anti-twins
  with |S(u,w)| = 2 (separate lemma ND).
- SND trick: for exact twins a,b with |N(a)| >= 5, Q = S|{a,b} ∪ (5 nbrs) has 7 < n vertices, is decomposable,
  but TL2 cases (A) (shared fibre => <= 4 nbrs) and (B) (each nbr in one a- and one b-triangle => singleton
  fibres => <= 4 nbrs) both fail => |N(a)| <= 4 for exact twins (same for non-adj. anti-twins).
NEXT: NT, NAT0 (case analysis: dead-end twin blocks ({a,b},R,L) / crossing pairs, via cut / glue2 / TE / SND),
  ND, hollow triangles; then LC => Thm 5.2.
- Refactor: `RelOff`/`Exact` now include non-adjacency (S x x' = 0 = S x' x); Exact pairs from in_triple/claw
  are non-adjacent.
- EXPERIMENT (surf3/scripts5b/twins2.py, log twins2.log): connected decomposable quivers up to iso:
  orders 2..6 = 2, 7, 22, 97, 356 (dec_6.pkl). Min-non-dec quivers WITH EXACT TWINS exist at orders 4, 5, 6
  (3/26/73 raw hits) but NONE at order 7. So NT genuinely needs n >= 7 (proof must use far vertices).
  Running: minnd7.py (all min-non-dec of order 6, 7 -> minnd6.pkl/minnd7.pkl) to test further lemmas.
- DONE (compile) FeST/NT.lean: `FibSys.restrict`, `MND.fib_set` (FibSys of S|P for proper P = SND tool),
  `FibSys.nbr`, `card_nbr_le_four_of_pair` (fibre-mate => <= 4 nbrs), `card_nbr_le_four_of_sat`,
  `MND.exact_row`, `MND.twin_nbr_le_four` (exact twins have <= 4 nbrs) = NT step 1.
- Order-6 min-non-dec: 159 (minnd6.pkl); props: twins 39, non-adj anti-twins 16, double 16, val>=5 33,
  >=3 same-sign nbrs 81, claw 151, acyclic triangle 24, diamond 41 (analyze.py).

## SURF5b HANDOFF (2026-12-11)
Build: `lake build QuiverMutation.FeST.CheckAxioms` (all std axioms). New files (all in FeST/):
 FinalCrit.lean (`LocCrit`, `LocCrit.decomposable` = FeST's final criterion), MND.lean (`MND`, `MND.fib`,
 `MND.conn`, `MND.cut` = razval1 as cut lemma), TwinFib.lean (`FibSys.At`, `nonadj_in_tri`, `cross_anti`,
 `twin_fibre_or_disjoint` (TL2), `twin_nbr_two`, `twin_closed`), Triple.lean (`RelOff`, `Exact` (both include
 non-adjacency), `triple` (triple lemma), `MND.in_triple`, `MND.out_triple`, `MND.claw`), NT.lean
 (`FibSys.restrict`, `MND.fib_set` (FibSys of S|P for proper P: the SND tool), `FibSys.nbr`,
 `card_nbr_le_four_of_pair/_of_sat`, `MND.exact_row`, `MND.twin_nbr_le_four`). Glue2.lean (SURF5) builds.
UPDATE (later in session): also DONE K4.lean (`MND.no_K4`, `MND.closed`) and ND.lean (`MND.no_double` =
 FeST Cor 5.10, `MND.simple`, gadget `FibSys.insBefore`, `FibSys.budget`, `MND.cut_or_two`); 2419 new lines.
NOT DONE: FeST Thm 5.2 and the Main Theorem. Remaining core lemmas (plan: surf3/THM52.md):
 (NT) MND ⇒ no exact twins (⇒ with in/out_triple: val <= 4 = FeST Cor 5.6);
 (NAT0) no non-adjacent exact anti-twins (⇒ with claw: LocCrit.three);
 (ND) DONE (`MND.no_double`); (K4) DONE (`MND.no_K4`);
 (HT) hollow triangles (diamonds K4−e in case (β), acyclic triangles): re-insertion of a hollow vertex.
 Assembly: LocCrit S from the above ⇒ `LocCrit.decomposable` contradicts `MND.nondec` ⇒ Thm 5.2:
 `MinNonDec S → card V ≤ 7`; then fest_classification via exists_minNonDec + MinNonDec.qconn +
 decomposable_of_card_le_two + exceptional_of_nondec_sub (SURF4 HANDOFF).
Recommended tooling for the leaf cases (each lemma is a ~5–15-leaf case tree; leaves are: cut lemma, closed
 component (S disconnected), TE/re-insertion (explicit FibSys surgery), SND on <= 7 vertices): (i) a lemma
 `MND.closed` (closed proper vertex set ⇒ False); (ii) FibSys "leaf" lemmas (a leaf's triangle has an empty
 third fibre or a crossing partner); (iii) for SND leaves, certified non-decomposability of explicit small
 quivers via Enum certificates (mutation-infinite path / MutEquivTo exceptional) after embedding Fin k ↪ V;
 (iv) a refined GlueData (C1 only for separator vertices on both sides) for re-insertions.
Experiments (surf3/scripts5b): dec quivers up to order 6 (dec_6.pkl), all min-non-dec of order 6 (159,
 minnd6.pkl, analyze.py); min-non-dec with twins: orders 4–6 only (twins2.log); minnd7.py (order 7) was
 still running at session end (writes minnd7.pkl/minnd7.log).
- DONE K4.lean (std axioms): `FibSys.share_one` (simple arrow ⇒ exactly one common triangle),
  `FibSys.not_same_of_adj`, `FibSys.no_K4`, `MND.closed` (closed proper set ⇒ False), `MND.no_K4`.
- ND plan (detailed, next): Φ_y: u⇒w ⇒ u,w in exactly two common triangles (u→w), saturated, rows
  opposite off {u,w}; two y's ⇒ exact adjacent anti-twins, C := N(u)∖w, C→u, w→C, |C| <= 4.
  Φ_u: w no triangle ⇒ closed; w with fibre-mate w2 ⇒ s=(∅,{w,w2},C): |C|=2 ⇒ closed {u,w,w2,c1,c2};
  |C|=1 ⇒ c's budget: c lies in one of the two (u,w)-triangles in Φ_y, so its other neighbours fit in ONE
  triangle ⇒ <= 2 pairwise non-adjacent ⇒ S∖c has components {u,w},{w2} and the rest R connected ⇒ cut.
  w singleton, all in-fibres empty ⇒ RE-INSERT u (gadget: put u into the empty in-fibres of w's triangles,
  plus a new arc u→w if w is in one triangle) ⇒ S decomposable. Crossing partner z of w (z in both
  triangles) ⇒ s1=({z},{w},C), s2=arc w→z ⇒ N(z)=C ⇒ same closed / cut / budget argument.
- ND.lean (compiling): `FibSys.double_tris/double_anti/double_sign`, `MND.double_exact`, gadget
  `FibSys.insBefore` (FibSys axioms done). Next: insBefore mat lemmas, budget lemma, component/cut
  dichotomy, then `MND.no_double`.
- ND.lean progress (compiles): insBefore_mat/_row/_uw (re-insertion matrix), `FibSys.budget`,
  `FibSys.double_tri_nbr`, `MND.exists_adj_of_closed`, `MND.cut_or_two` (closed-except-c set: cut or two
  non-adjacent nbrs of c), `MND.no_double_c1`. Writing `MND.no_double` (cases on w in Φ_u: (A) singleton +
  empty pre-fibres ⇒ insBefore; (B) fibre-mate w2 ⇒ P=∅ closed / |P|=2 closed / |P|=1 no_double_c1;
  (C) crossing partner z ⇒ C ⊆ out-fibre of j, same three subcases).
- DONE ND.lean (std axioms, no sorry): **`MND.no_double`** (FeST Cor 5.10: no double arrows) and
  **`MND.simple`** (all entries 0/±1 = LocCrit.simple), plus gadget `FibSys.insBefore` (+ matrix lemmas),
  `FibSys.budget`, `FibSys.double_tris/anti/sign/tri_nbr`, `FibSys.mat_le_two`, `MND.double_exact`,
  `MND.cut_or_two`, `MND.closed_small`, `MND.no_double_c1`.
  Remaining for LocCrit: three (claw ⇒ exact twin / non-adj anti-twin: needs NT, NAT0), matching (K4 done via
  no_K4 + simple; K4−e: (α)/(γ) ⇒ exact pairs ⇒ NT/NAT0, (β) hollow ⇒ HT), orient (acyclic ⇒ hollow ⇒ HT).
- Session end: killed the order-7 min-non-dec enumeration (minnd7.py, >1.5 h on 62 cores, unfinished) to free
  the machine; rerun with `python3 scripts5b/minnd7.py 7` (needs dec_6.pkl) if the data is wanted.

# SURF5c (resumes SURF5b; same journal)

## SURF5c Goal
NT, NAT0, HT, assembly ⇒ FeST Thm 5.2 (`MinNonDec S → card V ≤ 7`); then `fest_classification` + iff.
Rules: COMMON.md (no subagents, no git writes, context economy).

## SURF5c Log
- 2026-12-11 start: read COMMON, THM52.md, SURF5b sections. Surveying FeST Lean API (FibSys, MND, ND, K4).
- Design (SURF5c, after long deliberation). Mutation route rejected: `Decomposable.gmutate` gives "μ_b(S) MND or
  μ_b(S)∖b MND" — kills acyclic triangles (μ_b ⇒ double edge ⇒ no_double) for n ≥ 9 but NOT n = 8 (μ_b(S)∖b
  may be MND of order 7). So direct route. KEY TOOL = SND with a witness: P = E ∪ C ∪ {w(,w2)} (|P| ≤ 7 < n),
  FibSys Ψ of S|P (`fib_set`); in Ψ the exact pair is (A) gadget [twins: one fibre of t = ({x,x'},O,I);
  anti: crossing g1 = ({x},{x'},I), g2 = ({x'},{x},O)] or (B) disjoint stars, C saturated, every nbr of C in P
  is a ±twin of x within P. Choosing w adjacent to C but not a ±twin within P forces (A).
  NE ("no exact pair", ε = ±1) plan: (1) |C| ≤ 4 (ε-version of twin_nbr_le_four); (2) small-C: |O|,|I| ≤ 1
  (witness on a 2-fibre ⇒ dead end ✗; (B) ⇒ third ±twin ⇒ C singletons ✗; no witness ⇒ closed/cut);
  (3) |E| ≤ 2 (3 pairwise exact in a FibSys with all pairs sharing triangles ✗; witness w (+w2) forces it);
  (4) Φ_x: x''s triangles ⊆ {x'} ∪ C; re-insert via GlueX (A = {x,x'}, B = C, Φ = explicit gadget FibSys,
  Ψ = Φ_x; works when C2' holds): twins with o,i in one x'-triangle (TE), anti with one-sided x'-triangles;
  leftover: twins with o,i in different x'-arcs (S(o,i)=1: third triangle q=({o},{i},Z), Z ⊆ C-twins ⇒ SND
  ✗; S(o,i)=0: outer nbrs U of o,i are anti-pattern o→w→i ⇒ saturated ⇒ w ∈ E ✗), anti with two-sided
  x'-triangle ({x'},{i},{o}) (S(i,o)=1: outer nbrs saturated ⇒ w ∈ E ✗; S(i,o)=0: crossing ⇒ z C-twin ⇒ SND ✗).
  GlueX (new, FeST/GlueX.lean): glued system = Φ's A-meeting + Ψ's non-A-meeting triangles; needs Φ-rows of A,
  Ψ-rows of D correct, X1 (Φ A-tri ⊆ A∪B), X2 (Ψ A-tri ∩ D = ∅), C1 only for B-vertices on both sides,
  C2' on B×B. Φ may be an explicit gadget FibSys (FibSys.ofTris).
- DONE (build OK): FeST/Exact.lean (`FibSys.pair_cases` (ε-TL2), `pair_nbr_two`, `card_nbr_le_four_of_cross`,
  `only_of_mate`, `mat_of_only`, `contrib_row`, `contrib_third`, `same_fibre_of_mate/_cross/_nonadj`,
  `MND.snd` (FibSys of S|P, |P| < n), `exact_rowε`, `pair_row_snd`, `MND.pair_nbr_le_four`);
  FeST/GlueX.lean (`GlueX`, `sys`, `glue_mat`, `glue_dec`, `FibSys.one/two`); FeST/NE.lean (`no_outer`,
  **`side_le_one`** = small C: |{c : S x c = σ}| ≤ 1 for an exact pair). NEXT: S3 (no third exact member),
  then Φ_x analysis (S4).
- DONE: `MND.pair_C_le_two`, **`MND.no_third`** (no three pairwise exact vertices; FibSys lemmas `nonadj_rel`,
  `disj_rel`, `two_partners`, `nonadj_in_tri_le_two`, `nonadj_nbrs_le_four` in Exact.lean). NEXT S4 (Φ_x):
  4a x''s Φ_x-triangles ⊆ {x'} ∪ C (else no_third); GlueX with gadget ⇒ done unless residual:
  R1 twins, o,i in different x'-triangles; R2 anti, o,i in one x'-triangle ({x'},{i},{o}). Sub-cases on S o i;
  tools: `share_of_witness` (SND P ⊇ {x,x',o,i,w}(+w2) forces x,x' to share a Θ-triangle), gadget structure.
- DONE (build OK): NE.lean `no_row_twin`, `share_of_witness`, `xtri_sub` (4a), `glue_pair` (GlueX for E={x,x'}),
  `glue_twin`, `glue_anti` (gadget FibSys.one/two), `C2_of_oi`, FibSys `sumA_zero/sumA_eq/contrib_of_pos/
  mat_eq_contrib_of_share`. NEXT: residual lemmas `resid_twin` (R1), `resid_anti` (R2), then `no_exact`.
- DONE (build OK, no sorry): NE.lean `twin_gadget`, `two_tris`, **`resid_twin`** (R1, ~350 lines). NEXT: R2 =
  `resid_anti` (anti, o,i in one x'-triangle r=(x'→i→o)): Case A S o i=-1 ⇒ U-vertices anti-pattern via
  anti-gadget in Θ ⇒ saturated in Φ ⇒ N(w)={o,i} ⇒ no_row_twin; Case B S o i=0 ⇒ q=({o},{i},Z), z C-twin ⇒
  w2 + Θ crossing gadget ⇒ ✗. Then `no_exact` (glue_twin/glue_anti + resid).
- DONE (std axioms): **`MND.no_exact`** (NE.lean): no exact pair (ε = ±1), i.e. NT + NAT0 both done.
  Pieces: `side_le_one`, `no_third`, `glue_twin/anti`, `resid_twin`, `anti_gadget`, `resid_anti`.
  Files: Exact.lean (~560 lines), GlueX.lean (~250), NE.lean (~1700). CheckAxioms imports NE.
  NEXT: HT (orient: no acyclic triangle; matching: no diamond), then LocCrit assembly ⇒ Thm 5.2.
- DONE: Three52.lean: **`MND.three`** (LocCrit.three = claw + no_exact), `MND.in_le_two`, `MND.out_le_two`.
  CheckAxioms prints no_exact, three, in_le_two, out_le_two: std axioms.
- HT not done. Full analysis + routes (mutation route with an n = 8 gap; direct GlueX route) written to
  surf3/THM52.md "HT analysis (SURF5c)".

## SURF5c HANDOFF (2026-12-11)
Build: `lake build QuiverMutation.FeST.CheckAxioms` (imports NE, Three52). New files (FeST/): Exact.lean (561),
GlueX.lean (215), NE.lean (1764), Three52.lean (~60). No sorry, std axioms.
Done: Thm 5.2 steps 1, 2 (`MND.no_exact`), LocCrit.three (`MND.three`), Cor 5.6 (`in_le_two/out_le_two`).
NOT done: step 3 (orient + matching = HT), step 4 (assembly: LocCrit S from skew, `MND.simple`, orient,
matching (`MND.no_K4` + diamonds), `MND.three`; then `LocCrit.decomposable` vs `MND.nondec`; Thm 5.2 by
contraposition), Main Theorem + iff. Plan for HT: surf3/THM52.md "HT analysis (SURF5c)".
- DONE: Acyc.lean **`MND.acyc_types`** (O1 of the HT analysis: neighbour types of an acyclic triangle, via SND).
  Final state: `lake build QuiverMutation.FeST.CheckAxioms` OK; all new headlines std axioms; no sorry.
  Files: Exact (561), GlueX (215), NE (1764), Three52 (51), Acyc (114) = 2705 lines.
  NEXT for successor: O2 (|Z_ac| ≤ 1, sketch in THM52.md), close the n = 8 gaps of the mutation route (or a
  direct proof) for orient/matching, then assembly + Main Theorem.

# SURF5d (resumes SURF5c; same journal)

## SURF5d Goal
HT (LocCrit.orient: no acyclic triangle; LocCrit.matching: no diamond) ⇒ assembly ⇒ Thm 5.2 ⇒
`fest_classification` + iff. Rules: COMMON.md.

## SURF5d Log
- 2026-12-11 start: read COMMON, THM52.md, SURF5c sections. Surveying API (FinalCrit, MND, Acyc, ND, NE).
- PLAN (SURF5d, after analysis; no n = 8 gap):
  (ORIENT) acyclic a→b→c, a→c. T := gmutate b S: T non-dec, T∖u dec (u ≠ b), T a c = 2. Show T∖b dec, then
   T is MND ⇒ `no_double T` ✗. M := T∖b: N_M(a) = {c} ∪ Z_ac, N_M(c) = {a} ∪ Z_ac (T a w = S a w + [S b w]₊,
   T c w = S c w − [S w b]₊, acyc_types), |Z_ac| ≤ 1 (two z,z' ⇒ claw {b,z,z'} at a unless z~z' ⇒ K4 {a,c,z,z'}).
   By contradiction M non-dec ⇒ MinNonDec M (hmin via Decomposable.submatrix) ⇒ QConn M ⇒ Z_ac = {z}.
   glue1 on M at cut vertex z with R = {a,c} ∪ L (L = leaves of M at z), K = rest, d = a,
   a_K ∈ K ∖ {y0,k0} (y0 ∈ K ∩ N(z), k0 ∈ N(y0)∖z); val_M(z) = val_S(z) ≤ 4 ⇒ |L|+|K_z| ≤ 2. X1/X2 hold.
  (MATCHING) diamond v→w, both triangles oriented (by ORIENT): w→c→v, w→c'→v, c≁c' (no_K4).
   T := gmutate v S has claw {w,c,c'} at v. Copy of `MND.claw` needing only T∖y dec for y ∉ {v,w,c,c'}
   (true: μ_v(S∖y)) ⇒ exact pair in T: (c,c') twins in T ⇔ twins in S ✗ no_exact; (w,c) anti in T ⇔
   "balanced": S v z + S w z + S c z = 0 ∀ z ∉ {v,w,c} ⇒ N(c) = {v,w} ∪ D ∪ E (v→d→c, c→e→w).
   Balanced ⇒ ✗: Φ_c (S∖c ∋ 3-cycle v→w→c'→v). t := triangle of v,w.
   (α) c' ∈ t: t = ({v},{w},{c'}) (mates excluded by no_exact using S c ·), t_v ⊆ {v,d} arc, t_w ⊆ {e,w}:
       GlueX A = {c,v,w}, B = {c',d,e}, gadget ({v},{w},{c'}), ({v},D,{c}), (E,{w},{c}), Ψ = Φ_c ⇒ S dec ✗.
   (β) c' ∉ t (hollow): t = arc, t_vc' = ({c'},{v},D), t_wc' = ({w},{c'},E) ⇒ N(c') = {v,w}∪D∪E with same
       signs as c ⇒ c,c' exact twins ✗.
- DONE (std axioms): FeST/Pendant.lean (`QConn.closed`, `gmutate_del`, `gmutate_skew`, `MND.mut_nondec`,
  `MND.mut_del`, `MND.of_mut`, `MND.val_le_four`, **`pendant_dec`** (glue1 at a cut vertex with pendant pair +
  leaves)), FeST/Orient.lean (`MND.zac_unique`, `MND.no_acyc`, **`MND.orient`** = LocCrit.orient).
  NEXT: matching (claw copy for T = μ_v S, exact pair translation, balanced triangle via Φ_c + GlueX).
- MATCHING plan refined (no Φ_c/GlueX needed): T = μ_v S, claw_of ⇒ exact pair in T. (c,c') twins in T ⇒ twins
  in S ✗. (w,c) anti in T ⇒ in M = T∖v: N_M(w) ⊆ {e} (T w y = S w y off {c,c'}; in(w) = {v,e}), N_M(c) = N_M(w)
  (exactness) ⇒ two leaves c, w at e (or isolated) ⇒ new `leaves_dec` (glue1 at e, leaves on one side) ⇒ T∖v dec
  ⇒ T MND ⇒ `no_exact T` ✗.
- DONE (std axioms): Pendant.lean `leaves_dec` (two leaves at a cut vertex ⇒ dec, via glue1); FeST/Matching.lean
  (`claw_of` = claw lemma needing only deletions outside the claw, `MND.diamond_anti`, `MND.no_diamond`,
  **`MND.matching`** = LocCrit.matching). NEXT: assembly ⇒ Thm 5.2, then Main Theorem + iff.
- DONE (std axioms): FeST/MainThm.lean: `MND.locCrit`, `MND.elim`, **`fest_thm_5_2`** (MinNonDec S ⇒ card ≤ 7),
  **`fest_classification`** (conn. skew mut-finite, n ≥ 3 ⇒ Decomposable ∨ IsExceptionalType),
  **`fest_classification_iff`**, **`fest_main_theorem`** (surface form via decomposable_iff_gluing_conn).
  CheckAxioms imports MainThm; all SURF5d headlines print [propext, Classical.choice, Quot.sound].

## SURF5d HANDOFF (2026-12-11): FeST Thm 5.2 and the Main Theorem are DONE.
Build: `lake build QuiverMutation.FeST.CheckAxioms`. New files: Pendant.lean (394), Orient.lean (185),
Matching.lean (277), MainThm.lean (92). No sorry/native_decide. Nothing left in the FeST plan.
