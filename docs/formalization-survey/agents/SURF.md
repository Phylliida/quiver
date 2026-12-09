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

## HANDOFF (FINAL for this session, 2026-12-08)
- 26 files in lean/QuiverMutation/Surfaces/, ~6.6k lines, all build, no sorry; CheckAxioms.lean: all headline
  theorems [propext, Classical.choice, Quot.sound]. Headlines: Gluing.Bmat_skew, abs_Bmat_le_two (Def 4.1),
  flipCore_Bmat/flip_Bmat (Prop 4.8), gmutate_Bmat_eq_flip, gmutateSeq_Bmat_eq_flipSeq (Prop 12.3 ⊆),
  mutationClass_finite (Cor 12.2), abs_gmutateSeq_Bmat_le_two, numV_flip, bsucc_flip, SameType.genus12_eq,
  Iso.Bmat_arcMap, ear_step, e1_step, insP_locIndep, connUpTo_genus0, flip_connected_genus0 (Prop 3.8 mod MCG,
  genus 0, b ≤ 2), prop_4_10_genus0.
- To extend to all surfaces: E3 (holed digon insertion; mimic Puncture*.lean files: insH, LI moves, invariants,
  removal iso, degree reduction D3 to class size 3, e3_step; class predicate genus12 = 0 only) and E4 (cut along a
  non-bridge loop when numV = 1; same dart set; IH on the cut; reglue). Then dispatcher over all surfaces.
## HANDOFF (older notes)
- DONE & building (all std axioms, no sorry): Gluing, FlipLocal, Flip, MutFinite (M1–M3); Vertex, Boundary,
  SurfaceType (M4 minus tagged); Degree, Ear, EarStep (E2 engine: ear_step); Puncture, PunctureMove,
  PunctureLift, PunctureLI (insP + location independence), FlipIsoRel (FlipIso symm/trans, undo),
  PunctureInv (insP invariants), PunctureRemove (PData, removeP, removeIso : Iso (insP (removeP hP) wR) G).
- REMAINING for milestone B (genus 0, b ≤ 2): (a) insP: gluedCount +6, bdryCount same, bcomp same, euler2 same;
  ear removal: bcomp/euler2 same (for class predicate Q := genus12 = 0 ∧ bcomp ≤ 2); (b) D1 (puncture degree
  reduction to enclosure) + boundary-side fix to get PData; (c) lifting theorem FlipIso K1 K2 φ ⇒ FlipIso
  (insP K1 w1) (insP K2 w2) (lift φ) [needs: flippable e on insertion arc ⇒ another arc exists (comps size 1)];
  (d) e1_step; (e) bases: triangle, once-punct monogon, A(1,1), thrice-punct sphere; (f) dispatcher theorem
  `flip_connected_genus0` + Prop 4.10 corollary; (g) FN 16.10 general (once-punctured annulus).
- Then: E3 (1-point boundary removal) and E4 (genus cut) for the full theorem; tagged model.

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
- Puncture.lean DONE (builds, ~4 min!): pσ, pα, oα, insP (insertion at arc w), insP_flip4_σ, insP_flip41_σ,
  flip_insP_alpha (LI(a) iso). Slow simp — don't rebuild unnecessarily; new work in PunctureMove.lean.
  ConnUpTo now uses measure card + gluedCount; ear_step takes hn : card + glued ≤ n + 5; IsEar.gluedCount_remove.
- PunctureMove.lean DONE: insP_flippable_inl, insP_sixPos_inl, rotEquiv (+apply lemmas), flip_insP_rot (LI(b) iso,
  needs hy: σ²w glued, hwy: αw ≠ σ²w).
- E1 TODO LIST (in order): (i) Iso.flip transport (Iso H1 H2 ψ ⇒ Iso (H1.flip e) (H2.flip (ψ e)) ψ), sequences;
  (ii) undo flips (∃ es', Iso (H.flipSeq (es++es')) H fixing boundary, via flip_flip_iso);
  (iii) FlipIso.symm/trans (φ composition); (iv) LI connectivity: FlipIso (insP K w) (insP K w') id-on-boundary for
  arc darts of connected K (reachable set closed under α (LI(a)) and within triangles (LI(b) + α when folded));
  (v) (insP K w).flip (inl e) = insP (K.flip e) w for e ∉ {w, αw}; (vi) Iso K1 K2 ψ ⇒ Iso (insP K1 w)(insP K2 (ψ w));
  (vii) removal pR: G with q, α q = σ²q (enclosed puncture), r_out = α(σ q), u = σ r_out, v = σ² r_out glued,
  α u ≠ v ⇒ G ≅ insP(pR, α v) with inr ↦ [σq, σ²q, q, v, r_out, u]; (viii) pR: connected, numV−1, bsucc;
  (ix) D1 enclosure; (x) if Δ has a boundary side (loop at X on 1-segment comp.), flip v first; (xi) e1_step.
- FlipIsoRel.lean DONE: Iso.flippable_iff, Iso.flipσ_map, Iso.flipIso, Iso.flipSeqIso(+_toEquiv), exists_undo,
  FlipIso.symm, FlipIso.trans. (E1 todo items (i)-(iii) done.)
  NOW: PunctureLift.lean: (v) insP_flip_inl commute, (vi) Iso.insPIso, bdryEquivInsP, (iv) LI connectivity via
  equivalence class R and triangle closure.
- PunctureLift.lean DONE: insP_flip_inl (commute), Iso.insPIso, insP_bdry_iff, bdryEquivInsP.
- PunctureLI.lean DONE: insP_move_alpha/insP_move_rot (FlipIso forms), InsRel, InsRel.triangle,
  **insP_locIndep** (connected K, arcs w, d ⇒ FlipIso (insP K w) (insP K d) bdryEquivInsP).
  NEXT: PunctureRemove.lean: (vii) removal pR + iso G ≅ insP(pR, α v); (viii) pR connected/numV/bsucc;
  then (ix) D1, (x) boundary-side fix, (xi) e1_step (lift IH flips via insP_flip_inl + locIndep when the
  flipped arc is the insertion arc; combine with Iso.insPIso).
- MILESTONE B PLAN (genus 0, b ≤ 2): class predicate Q(G) := genus12 = 0 ∧ bcomp ≤ 2, preserved by ear removal
  and E1. Dispatcher: (1) ∃ b, bsucc b ≠ b ∧ card > 3 → ear_step; (2) card = 3 → base (triangle / once-punct.
  monogon, explicit iso); (3) numV ≥ 2 ∧ numPunct ≥ 1 ∧ card ≥ 9 → E1; (4) else card = 6 → A(1,1) (explicit iso,
  φ may swap comps) or thrice-punct. sphere (D1 → double-sf config, explicit iso). Arithmetic: genus12 = 0 ⇔
  card = 6V − 3c + 6b − 12; all comps size 1 ⇒ c = b (lemma). E1 lifting: when IH flips the insertion arc e
  (flippable), K has another arc (else square ⇒ comp of size 4, excluded) → move via insP_locIndep first.
  insP invariants (class transfer via chains inl w~4~1~0~5~inl σαw, inl αw~3~inl σw; P = {inr 2}):
  numV(insP) = numV+1, bsucc(insP)(inl b) = inl(bsucc b), connected; euler2/genus/bcomp preserved.
- PunctureInv.lean DONE: insP_vtx_inl_iff (class transfer), insP_vtx_inr2 (P isolated), insP_vtx_inr, numV_insP,
  bsucc_insP, connected_insP, connected_of_insP. NEXT: PunctureRemove.lean (pR + iso to insP), then gluedCount/
  bdryCount/bcomp for insP, D1 (PunctureDegree.lean), boundary-side fix, insP lifting theorem, e1_step.
- D1 proof plan (PunctureDegree.lean): by contradiction; d at P: (A1) α d = σ²d ⇒ class {d}, vsize 1 ✗;
  (A2) α d = σ d ⇒ flip ℓ = σ²d (loop at P) decreases; (B) d flippable, X=⟦σd⟧, Z=⟦σ²d⟧, B=⟦σ²(αd)⟧:
  X≠P: Z=P ⇒ flip σ²d; else B=P ⇒ flip x2 = σ(αd); X=P ⇒ need B=Z=P (else flip d decreases).
  Representative q after flip: σ(α e) if e at P, σ e if α e at P, else p. Then all darts at P closed under σ, α ⇒
  numV = 1 ✗. Boundary-side fix: u bdry ⇒ flip v (new u' = αv, v' = σ²(αv) glued by bsucc injectivity);
  v bdry ⇒ flip u (new u' = σ(αu), v' = u).
- PunctureDegree.lean: exists_flip_lower_puncture (D1) DONE. NEXT (same file): exists_enclosed (iteration,
  puncture preserved via flip_vtx_eq_iff), card_le_of_closed (S σ,α-closed ⇒ card ≤ |S|), exists_PData
  (enclose + fix: u bdry ⇒ flip v (u' = αv, v' = σ²(αv)); v bdry ⇒ flip u (u' = σ(αu), v' = u)).
- PunctureData.lean: eq_of_vsize_one, Encl (hq, hr), tri_ne/nine, vtx_r_u, Encl.fix_u DONE. NEXT: fix_v,
  exists_PData; then PunctureStep.lean: lifting theorem + e1_step.
- PunctureData.lean DONE: Encl.fix_u, Encl.fix_v, **exists_PData** (hG, puncture, numV ≥ 2, comps size 1, card ≥ 9).
  NEXT PunctureStep.lean: FlipIso.congr (values only), FlipIso.ofIso, exists_other_arc, liftA (one-sided lift
  through insP along es, using locIndep when e on insertion arc), insP_lift, exists_puncture_iff (bdryCount <
  numV), gluedCount_insP, Iso preserves gluedCount/connected, e1_step (measure −12).
- PunctureStep.lean: FlipIso.congr/ofIso/ofEq, Iso.bdryEquiv, exists_other_arc, bdryIdInsP, liftA,
  bdryInsPEquiv, **insP_lift** DONE. NEXT (PunctureE1.lean): puncture ⇔ bdryCount < numV, gluedCount_insP,
  Iso preserves gluedCount/Connected, card removal = card − 6, comps size 1 for K, SameType K1 K2, e1_step.
- PunctureE1.lean DONE: bdryCount_lt_of_puncture, exists_puncture_of_lt, gluedCount_insP, Iso.gluedCount_eq,
  Iso.connected, PData.card_remove, PData.bdryE(+val, bsucc), connected_remove, comps_remove, numV_remove,
  gluedCount_remove, **e1_step**.
- NEXT: refactor to class predicate: ConnUpToP P n (P G1 hypothesis), ear_step/e1_step take hPflip, hPear/hPrem.
  Then preservation for P := genus12 = 0 ∧ bcomp ≤ 2 (bcomp of ear removal via maps b ↦ (αu ↦ s), (s,a ↦ αu)),
  bases (card 3; card 6: A(1,1), thrice-punct sphere), dispatcher.
- REFACTOR DONE: ConnUpTo P n (class predicate); ear_step takes hPflip, hPear, hP; e1_step takes hPflip, hPrem, hPG.
  All builds (Puncture.lean rebuild takes 4 min).
- NEXT: Genus0.lean: bcomp_eq_of_maps (component maps f,g with step/retraction props), SameType.flipSeqSelf,
  preservation of P := genus12 = 0 ∧ bcomp ≤ 2 under flips / earRemove (bdryCount −1, bcomp equal) /
  removeP (bdryE); then bases + dispatcher `flip_connected_genus0`.
- Genus0.lean DONE: bcomp_eq_of_maps, bcomp_eq_of_equiv, IsEar.fB/gB/bdryCount_remove/bcomp_remove/card_T/
  genus12_remove, PData.bcomp_removeP/bdryCount_removeP/genus12_removeP, SameType.selfFlipSeq, Genus0B (+flipSeq,
  ear, remove preservation).
- NEXT Bases.lean: isoOfPos (positions p1 p2 : Fin k → D injective, card = k, same σ/α tables ⇒ Iso);
  base3 (card ≤ 3: triangle all-bdry, or monogon α swaps σb,σσb); baseA11 (card 6, c=b=2, V=2: α(σb) = σb',
  α(σσb) = σσb'; else bsucc b = b'); baseS3 (closed, V=3: exists_enclosed then α q=σ²q, α σq=r, α u=v);
  arithmetic: genus12=0 ⇔ N = 6V − 3c + 6b − 12; comps size 1 ⇒ bcomp = bdryCount; c ≤ V.
  Then Dispatch.lean: flip_connected_genus0 by strong induction on measure.
- Bases.lean: isoOfPos(+apply), surj_of_inj_card, tri_injective, card_ge_three, tri_all, α_eq_of_α_eq,
  exists_bdry_card3, **base_card3** DONE (D1 D2 : Type). NEXT: base_A11 (card 6, comps size 1, c = 2, V = 2) and
  base_S3 (c = 0, card 6, V = 3, via exists_enclosed), then Dispatch.lean.
- Bases.lean DONE: base_card3, two_tri_injective, A11_struct, S3_struct, base_A11, base_S3 (no sorry).
  NEXT Dispatch.lean: bcomp = bdryCount when comps size 1, bdryCount ≤ numV, numV ≥ 1; dispatcher by strong
  induction on n: card ≤ 3 → base_card3; ∃ bsucc b ≠ b → ear_step; comps size 1: (puncture ∧ V ≥ 2 ∧ card ≥ 9)
  → e1_step, else arithmetic N = 6V + 3c − 12 ⇒ A11 (c = 2) or S3 (c = 0, V = 3).
- 2026-12-08: **Dispatch.lean DONE: connUpTo_genus0** (all genus-0 surfaces with b ≤ 2), builds, no sorry.
  NEXT: Prop410.lean: flip_connected_genus0 (user-facing), flipSeq_Bmat (B of flipSeq = gmutateSeq of B),
  prop_4_10_genus0 (∃ e : Arc ≃ Arc, GMutEquiv B1 (B2.submatrix e e)); CheckAxioms; docs; final report.
