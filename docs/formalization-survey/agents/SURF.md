# SURF journal

## Goal
Quivers from triangulated surfaces (FST Acta Math 2008, math/0608367; FeST JEMS 2012, 0811.1703) in Lean,
standard axioms, unconditional. Parts: (1) combinatorial model of (S,M) + ideal/tagged triangulations;
(2) B(T) (FST Def 4.1), skew-symmetry, flips = mutations (FST Prop 4.8, tagged §9);
(3) flip-connectivity (FST Prop 3.8/7.10), mutation-equivalence, mutation-finiteness |b_ij|<=2, finite class;
(4) blueprint later milestones (FeST classification, FN Prop 16.10).
Lean dir: lean/QuiverMutation/Surfaces/. Docs: docs/formalization-survey/surf/.

## Current state
2026-12-08: Phase 1 DONE (BLUEPRINT.md written, main messaged). Phase 2: M1 (Surfaces/Gluing.lean) next.

## Plan
Phase 1: download papers, read FST defs, blueprint docs/formalization-survey/surf/BLUEPRINT.md, message main.
Phase 2: formalize parts 1-3.

## Log
- 2026-12-08 start.
- Downloaded FST (docs/papers/fst-math0608367/src/main.tex) and FeST (docs/papers/fst-mutfinite-0811.1703/src/quivers41.tex).
  FST numbering verified from LaTeX counters: Def 2.1 surfaces, Def 3.5 flip, Prop 3.8 flips connected (cites Harer/Hatcher/Mosher),
  Def 4.1 B(T) (entries in {0,±1,±2}), Prop 4.8 flip=mutation, Prop 4.10 class indep. of T, Def 7.1 tagged arcs,
  Prop 7.10 tagged flip graph connected (except closed once-punctured: 2 comps), Def 9.2 tau(C,eps)/C°, Lemma 9.3,
  Def 9.6 B(T)=B(T°), Lemma 9.7 tagged flip=mutation, Cor 12.2 mutation class finite, Prop 12.3 class = {B(T) ideal}.
- ENCODING IDEA (key): darts D=Fin N, sigma (order 3, fixed-point-free; triangles = orbits, sigma = clockwise successor),
  alpha (involution; fixed points = boundary segments). FST Remark 2.? ("glue oriented triangles along a partial matching
  of sides") is exactly this. Flip of arc {e1,e2=alpha e1} with e2 not in triangle of e1: keep alpha, change sigma:
  e1->y1->x2->e1, e2->y2->x1->e2 (x=sigma e, y=sigma^2 e). Arcs = alpha-orbits of size 2 are INVARIANT under flips,
  so B(T) and B(f T) live on the same index type {d // d < alpha d}.
- Essential-arc conditions automatic for gluings (Euler count: no triangulated unpunctured monogon/digon).
- Mutation-finiteness does NOT need flip-connectivity: class(B(T)) subset {B(T')∘perm : T' gluing on same darts/alpha};
  folded arc i with loop r: rows/cols i,r of B equal, b_ir=0, so mu_i B = (mu_r B)∘swap(i,r) = B(f_r T)∘swap.
- Prop 4.8 proof plan: B_ij = sum over darts; outside the 6 quadrilateral darts contributions unchanged (pi changes
  only for arcs whose old and new pi-values have all darts inside the quadrilateral). Inside: finite identity over the
  10 gluing patterns of {x1,y1,x2,y2} and local types of i,j -> decide.
- Flip-connectivity (Prop 3.8) is topology (Harer/Hatcher). Combinatorial substitute: same invariants (chi, p,
  boundary cycle lengths) => flip-connected up to isomorphism (= Prop 3.8 modulo mapping class group, which is what
  Prop 4.10 / Prop 12.3 need). Requires a combinatorial classification-of-surfaces-by-flips proof: BIG.
- Phase 1 done: docs/formalization-survey/surf/BLUEPRINT.md; scripts/flip_local_check.py (262 cases, 16 failures = 'pi a folded', excluded by lemma).
- Design: Gluing D with σ α : D → D functions (σ∘σ∘σ=id, σ d≠d, α∘α=id); Arc α := {s : Sym2 D // ∃ d, α d ≠ d ∧ s = s(d, α d)}.
  B a b = Σ_{d, ¬SF d} (χ a d χ b (σd) − χ b d χ a (σd)), χ a d = [arcOf d = some (π a)].
- Coordinator APPROVED plan (2026-12-08). M5 requirements: (1) explicit complete hypotheses: connectedness, orientation
  convention (σ order 3), equal #darts and #punctures, boundary correspondence (components + marked points each); derive
  genus equality from Euler characteristic, so statement = "same surface type ⇒ flip-connected up to iso";
  (2) docs + M5 docstring: precisely FST Prop 3.8 modulo MCG; isotopy-level not formalized; identification of dart
  gluings with topological surfaces (classification) is outside the library; (3) consequences (Prop 4.10, 12.3 ⊇,
  7.10) stated for the combinatorial surface type, unconditionally. Keep HANDOFF section current.

## HANDOFF
- State: M1 DONE (Surfaces/Gluing.lean: Bmat, Bmat_skew, abs_Bmat_le_two). M2 core DONE: Surfaces/Flip.lean
  `Gluing.flipCore_Bmat` = FST Prop 4.8 (axioms: propext, choice, Quot.sound). FlipLocal.lean (finite model, decide +kernel).
  M3 DONE: Surfaces/MutFinite.lean: gmutate_Bmat_eq_flip (folded-arc trick), flipSeq (reset trick keeps α defeq),
  gmutateSeq_Bmat_eq_flipSeq (Prop 12.3 ⊆), mutationClass_finite (Cor 12.2), abs_gmutateSeq_Bmat_le_two. All axioms std.
  Next: M4 (Surfaces/Vertex.lean: vertices, punctures, boundary succ, invariance under flips) then M5.
  M4 progress: Surfaces/Vertex.lean DONE (Iso, Vtx, numV, flip_flip_iso, numV_flip via flipLabel/flipVtxMap).
  Surfaces/Boundary.lean DONE (rotE, Bd, eq_of_bdry_of_vtx, exists_bdry_of_bdry, bsucc, bsucc_eq_iff, Iso.bsucc,
  flipVtxMap_injective, flip_vtx_eq_iff, bsucc_flip). SurfaceType.lean DONE (Bdry, bsuccB, Connected, bdryCount,
  bcomp, numPunct, euler2 (=6χ), genus12 (=12g), SameType + bdryCount_eq/bcomp_eq/numPunct_eq/euler2_eq/genus12_eq;
  Iso.arcMap, Iso.Bmat_arcMap). Axioms checked (CheckAxioms.lean). Tagged model (Def 9.2/Lemma 9.7) NOT done yet.
  M5 stage A: Surfaces/Degree.lean DONE (vsize, vsize_flip formula, eq_of_vtx_of_isolated, ear_of_vsize_one,
  exists_flip_lower_bdry = D2, bsucc_flipSeq, exists_ear). NEXT: Connected.flip (Degree.lean), bsucc injective
  (backward chains BdB, Boundary.lean), then Surfaces/Ear.lean = E2:
   T := {s, σs, σ²s} (ear: s, σ²s boundary, u=σs glued); G'' on {d // d ∉ T}, σ''=σ, α'' d = if α d ∈ T then d else α d.
   class transfer via retraction r (T ↦ α u / σ(α u)), numV'' = numV−1, bsucc'' p = αu (bsucc p = a), bsucc'' αu =
   bsucc s (unless bsucc s = a: then αu), connectivity via r(T)=αu; flips lift (ports are boundary in G'' so never
   flipped); normalize flip sequences to all-flippable; iso extension (T1→T2 explicit).
  First complete target: Conn for genus 0, b = 1, p ≤ 1 (types A, D) with E2 + base F = 1.
  Staged plan: A polygons/E2, B +E1 punctures (needs location independence), C +E3, D +E4 (cut, same dart set).
  M4 design: vertex relation = EqvGen of (α d ≠ d ∧ d' = σ(α d)); V = #classes; p := V − c (c = #boundary darts).
  V(flip) ≥ V via labeling L' (L'(e1)=q y2, L'(e2)=q y1, else q) valid for G'; ≤ via flip∘flip ≅ G (iso = swap e1 e2).
  Iso structure (ψ : D1 ≃ D2, commutes σ, α). Genus: 2g := 2 − χ − b, χ = V − (n + c) + F.
- Build: cd lean && lake build QuiverMutation.Surfaces.<File>; toolchain PATH in COMMON.md.
- Next steps: M1 Gluing.lean (structure, Arc, arcOf, SF, piD/piA, χ, Bmat, skew, |b|≤2) → M2 Flip.lean/FlipLocal.lean → M3.
- M1 done. FlipLocal.lean: model positions 0..5 = e1,x1,y1,e2,x2,y2; Pat (6 bools); local_identity, side_kinds, outer_kinds
  all by `decide +kernel` (plain decide times out). Build helper: docs/formalization-survey/surf/scripts/build.sh <File>.
- Flip.lean plan: sixPos e : Fin 6 → D; pat G e : Pat; R1 alpha_pos_iff (u≠v); σ_pos/flipσ_pos; SF_pos/SF'_pos;
  sum split into six + outside; prof a = filter (arcOf (sixPos u) = piA a); piD_pos = arcOf(sixPos(piOld b u));
  π changes only when rep a on a matched side; trace lemma = traceOfPos.
- 2026-12-08: flipCore_Bmat proved (Flip.lean ~560 lines). CheckAxioms.lean scratch file in Surfaces/.
- M3 done. Gotcha: rewriting a Gluing equation inside `Bmat` fails (motive: Arc depends on α); use Bmat_mk_congr
  (σ-equality with syntactically equal α) instead. flip defined with α := G.α literally; flipCore := G.flip e (abbrev).

### M5 detailed plan (written 2026-12-08, keep updated)
Statement: D1 D2 : Type; G1 G2 connected; T : SameType G1 G2 (card D eq, numV eq, bdry equiv commuting with bsucc)
 ⇒ ∃ es1 es2 (ψ : Iso (G1.flipSeq es1) (G2.flipSeq es2)), ψ = T.bdry on boundary darts. Induction on #arcs.
Vertex class size: size_G(v) = #{d | ⟦d⟧ = v}. After flip at e (e1=e,e2=αe,y1=σ²e,y2=σ²(αe)):
 size'(v') = size(v) − [⟦e1⟧=v] − [⟦e2⟧=v] + [⟦y2⟧=v] + [⟦y1⟧=v]  (via flipLabel bijection).
D2 (ear): boundary vertex Q = end of b_in, Q's component has ≥2 segments, size(Q) ≥ 2 ⇒ flip a := σ²(s) where
 s = bsucc b_in decreases size(Q) unless B=Q∧Y≠Q, then flip y2 (loop at Q) decreases. size 1 ⟺ σ b_in boundary (ear).
D1 (puncture P, size≥2, numV≥2, connected): by contradiction: if no decreasing flip, every triangle at P has all
 corners P (cases: d folded ⇒ flip loop σ²d decreases; d flippable: X≠P ⇒ (Z=P ⇒ flip σ²d) else B=P ⇒ flip x2;
 X=P ⇒ B=Z=P); closure under σ, α + connectivity ⇒ numV = 1.
D3 (1-segment boundary s at Q, size ≥ 4, numV≥2): reduce to size 3 = holed monogon (T1=(s,u1,u2), T2=(αu1,αu2,r)).
Engines: E2 ear removal (no location independence); E1 puncture (insert once-punctured digon at an ARC dart w;
 location independence via moves w↔αw and between arc sides of a triangle; region flips); E3 holed monogon (same);
 E4 one-vertex (numV=1, genus≥1): cut along non-bridge loop (exists since #arcs ≥ #triangles), cut pattern forced
 (closed: two 1-segment comps; one-holed: β with one copy, other copy alone), IH, reglue.
Base: ≤ 2 triangles. Order: c_i≥2 somewhere → E2; else p≥1 ∧ numV≥2 → E1; else b≥2 → E3; else numV=1 → E4.
- Ear.lean so far: flipSeq_append_list, flipSeq_cons (rfl), CStep, Connected.flip/flipSeq, rotB/BdB, bsucc_injective,
  IsEar G s T (T explicit Finset to keep subtype types fixed), earRemove, retr, vtx_remove_iff (class transfer).
  Next in Ear.lean: numV_remove (+1), Connected remove (retraction T ↦ αu), bsucc_remove_iff, flip commutation
  (Gluing.ext; G''.flipσ vals), liftSeq (forward recursion: flippable ↦ e.1 else s), iso extension (sumCompl + tmap),
  then E2 step theorem with FlipIso/Conn(n) predicate (induction on card D).
- Ear.lean DONE (builds, no sorry): + numV_remove, connected_remove, bsucc_remove_iff, Gluing.ext', flippable_of_remove,
  flip_isEar, flip_remove, liftSeq, earRemove_congr, lift_flipSeq, tmap, isoExtend (+ apply lemmas).
  NEXT: Surfaces/Conn.lean: FlipIso, ConnUpTo n (∀ D1 D2 : Type ...), SameType.flipSeq, numV_flipSeq,
  card ≤ 3 if triangle all-boundary & connected, bsucc'' formula, transport φ'' (α u1 ↦ α u2, else φ), ear_step.
- 2026-12-08: EarStep.lean DONE (builds): numV_flipSeq, bsuccB_flipSeq, card_le_three_of_bdry_triangle, card_earT,
  IsEar.bsucc_σσ/bsucc_mem_iff/bsucc_remove_val (explicit bsucc of ear removal), FlipIso, ConnUpTo n,
  SameType.flipSeq, Iso.ofEq, FlipIso.of_flipSeq, earRemove_α_bdry, trB/trBEquiv/trB_bsucc (boundary correspondence
  transport), IsEar.σ_eq, card_compl_finset, **ear_step** (IH : ConnUpTo n → E2 step).
  Remaining for M5: base cases (card = 3), E4 (one-vertex cut, same darts), D1+E1 (punctures, location indep.),
  D3+E3 (1-point boundary), final strong induction `flip_connected`.
- PLAN UPDATE (after ear_step): induction measure must be card D + gluedCount (E4 cut keeps card, drops 2 glued).
  Change ConnUpTo to `card D1 + G1.gluedCount ≤ n`; adapt ear_step (gluedCount earRemove = gluedCount − 2).
  Milestone B = E2 + E1 + bases (card ≤ 6: triangle, once-punct. monogon, annulus A(1,1), thrice-punct. sphere)
  ⇒ all genus-0 surfaces with b ≤ 2 (incl. once-punctured annulus for FN 16.10). Then E4 (+ once-punct. torus base
  or via cut), then E3.
  E1 design (insertion): insP(G'', w) on D'' ⊕ Fin 6: Δ0=(0,1,2) sf (1↔2, 0↔4), Δ=(3,4,5), 3↔inl w, 5↔inl(αw).
   LI(b): flip arc (inl w~3) in insP(G'',w) ≅ insP(G'', α(σ²w)) via iso inl w↦5, inl(σ²w)↦3, 3↦inl(σ²w),
   5↦inl w, rest id (needs w, σ²w arcs). LI(a): flips at 4 then 1 give insP(G'',αw) via iso 5↦3,3↦5,1↦4,2↦0,
   0↦1,4↦2. (Computed by hand 2026-12-08; verify in Lean.)
