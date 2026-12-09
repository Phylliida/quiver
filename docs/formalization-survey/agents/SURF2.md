# SURF2 journal

## Goal
Continue SURF (lean/QuiverMutation/Surfaces/, read-only). Lean dir: lean/QuiverMutation/Surfaces2/.
1. E3 (remove 1-point boundary comp, genus 0 b>=3, holed digon insertion) + E4 (one-vertex cut along non-separating
   loop, genus>=1) => flip-connectivity mod MCG + FST Prop 4.10 for every surface type; FST Prop 12.3 ⊇.
2. Tagged triangulations (FST Def 7.1/9.2, Lemma 9.7, Prop 7.10/9.10) in dart model.
3. FN Prop 16.10 in general (once-punctured annuli; B of subsurface = full subquiver; COQ2/SubCOQ).
4. FeST classification: detailed plan, then formalize complete pieces (block decomposition => surface quiver first).
Rules: COMMON.md (no sorry/axioms/native_decide, no hypotheses, no conjecture-relative results, no git writes,
no subagents, context economy).

## Current state
2026-12-08 (end of session): Parts 1, 2, 3 DONE; Part 4 plan written (no Lean). All 17 files build
(lake build QuiverMutation.Surfaces2.AnnMain), no sorry/native_decide; CheckAxioms.lean: all headlines std axioms.
Part 3 files: AnnEar.lean (attachEar, earIso, NoSF, Bmat_simple, Bmat_attachEar = B of subsurface is full
subquiver), AnnBase.lean (annP11 = FN Fig 16.1 on Fin 12; numV 3, connected, NoSF, annP11_B : B∘annW = quivAnn by
decide +kernel), AnnMain.lean (AnnClass, exists_annP11_ears normal form, inLambda_sub, fn_prop_16_10,
fn_prop_16_10_tagged).

## Plan
### Part 1 (full flip-connectivity)
KEY IDEA E3' (collapse, replaces holed-digon E3): a 1-segment comp {s} (bsucc s = s), card > 3: σs, σ²s are glued,
α σs ≠ σ²s. Remove triangle (s,σs,σ²s), glue α σs ~ α σ²s: K = removeH G s, Q becomes a puncture P.
Inverse: insC K w on D ⊕ Fin 3: σ: inr 0→1→2→0; α: inr0 fixed, inr1↔inl w, inr2↔inl(αw). Hole at END of w
(= ⟦α w⟧ = ⟦σ w⟧). G ≅ insC K (α σ s). Measure drops 5 (card −3, glued −2).
Rotation move (checked by hand incl. coincidences): (insC K w).flip (inr 1) ≅ insC K (α (σ w)) if σw glued;
iso = 4-cycle inl σw→inr1→inr2→inl w→inl σw, rest id. inr 1 always flippable.
Location independence only around P (orbit of ρ=σ∘α via Equiv.Perm.SameCycle.exists_nat_pow_eq).
Vertex-tracking problem (ψ from IH need not map P1↦P2) SOLVED by dispatcher order: E3' only when G has NO punctures
⇒ K has exactly one puncture (numV K = bdryCount K + 1), isos preserve it.
numV(insC K w) = numV K when end of w is a puncture (ρ-cycle at P minus one step stays connected).
E4 (numV = 1, closed: all darts start at P): cut arc {d, αd}: same darts, α' fixes d, αd. Cut has numV 2, two 1-seg
comps (ρ-cycle broken at 2 places). Need connected cut: exists by minimal-side argument (side X of d: σ-closed,
α-closed off d, αd∉X; min |X|; |X|=3 ⇒ folded ⇒ nonbridge; else arc inside X gives smaller side). Flips of cut =
flips of G (filter out d, αd). IH on cuts with bdry d1↦d2, αd1↦αd2; reglue iso.
Dispatcher (class = all connected): card≤3 base_card3; comp≥2 seg → ear_step; puncture∧numV≥2∧card≥9 → e1_step;
no puncture ∧ (b≥1) → E3'; numV=1 closed → E4; card=6, puncture, numV≥2, comps 1 → base_S3 (derive c=0,V=3 via
exists_enclosed structure, no genus bound needed).
Files: Surfaces2/Hole.lean (insC, rot move, commute, Iso.insCIso, bdry), HoleInv.lean (vtx/numV/bsucc/connected/
glued), HoleRemove.lean (HData, removeH, removeIso), HoleStep.lean (locIndep, liftH, insC_lift, e3_step),
Cut.lean / CutStep.lean (E4), Dispatch.lean (flip_connected, prop_4_10, prop_12_3).
### Part 2 plan (tagged, FST Def 9.2/Lemma 9.3 representation; Part 1 committed cdead140)
TagTri D L := {G, ε : D → Bool (notched-switch at vertex of d; const on G-classes; false at bdry), lab : L ≃ Arc G.α}.
B T := G.Bmat.submatrix lab lab (Def 9.6). epsFlip G e ε d := εV (flipLabel e d); epsTog G q ε (toggle at ⟦q⟧).
flipOrd T e h (ordinary flip, ε transported); toggle T q hq lab'. foldQ c (dart with α q = σσ q).
tflip T k: c = lab k; Fold (rep c): piA c = none → toggle (once-punct monogon); piA c = some r → (toggle with lab'
= lab.trans (swap c r)).flipOrd (rep r); else flipOrd (rep c). Lemma 9.7 = tflip_B (folded-arc trick).
Prop 7.10: TReach = ReflTransGen of tflips; TReach_G (∃ es, T'.G = T.G.flipSeq es); P1 plain reduction (induction
on #true vertices; tracked D1 enclosing, needs flip_alpha : G.flip (α e) = G.flip e); P2 lift ordinary flips with
ε ≡ c; exceptional closed numV=1: no folded arcs, ε constant invariant.
Files: Surfaces2/Tagged.lean, Surfaces2/TaggedConn.lean.
### Part 4: FeST plan WRITTEN: docs/formalization-survey/surf2/FEST-PLAN.md (no Lean yet).
### Part 3 plan (FN Prop 16.10 general, invariant statement: G connected, genus12 = 0, bcomp = 2, numPunct = 1)
attachEar K b (b bdry): D ⊕ Fin 3, triangle (0,1,2), inr1 ↔ inl b; IsEar at inr 0; earRemove ≅ K. NoSF K ⇒
B(attachEar).submatrix inlArc = B(K) (simple formula Bmat = Σ_d [arcOf d=a][arcOf σd=b] − ... when no fold).
annP11 explicit on Fin 12 (no self-folded triangle), 5 arcs, B ∘ w0 = COQ2.quivAnn (decide).
Claim by induction on card: ∃ es, ∃ K NoSF with quivAnn full subquiver, Iso (G.flipSeq es) K:
base (all comps size 1 ⇒ card 12, numV 3) SameType with annP11 + flip_connected + exists_undo; step exists_ear,
earRemove, IH, lift flips (Ear.lean lift_flipSeq), isoExtend with attachEar.
COQ side: InLambda restricts to full subquivers (indO, opos_indO_lt_iff); fn_cor_14_10 (TP ⇒ Λ);
TotallyProper.exists_mutateSeq; mutEquiv_reindex_iff for Arc-indexed matrices.
- Part 1 log: CutConn/CutType/CutStep/Dispatch/Prop410All DONE 2026-12-08 (dispatcher: base_card3, ear_step,
  e1_step, base_S3' via small_struct (card 4..8 + enclosed puncture ⇒ S3), e4_step (numV=1 closed), e3_step).

## Log
- 2026-12-08 start.
- Surfaces2/Hole.lean DONE (insC, flip_insC_rot), HoleInv.lean DONE (insC_flip_inl, Iso.insCIso, insC_bdry_iff,
  EndPunct, insC_vtx_iff, numV_insC, bsucc_insC, bsucc_insC_inr0, connected_insC/of_insC, gluedCount_insC),
  HoleRemove.lean DONE (HData, removeH, removeIso), HoleLI.lean DONE (EndPunct.flip/iso/rot, punct_unique,
  insC_locIndep, liftH, insCBdry, liftBdry, insC_lift). Build: docs/formalization-survey/surf2/scripts/build.sh File.
  NEXT: HoleStep.lean (HData.endPunct needs hss : bsucc s = s; numV/bsucc/conn/glued/card/bdryCount of removeH;
  boundary equiv K1.Bdry ≃ K2.Bdry from T; e3_step).
- HoleStep.lean DONE: hdata_of, HData.endPunct/numV_remove/bsucc_val/connected_remove/gluedCount_remove/
  card_remove/bdryCount_remove, remBdry(+bsucc), allClass, **e3_step** (IH : ConnUpTo P n, hPrem; hyps: s1 bdry,
  bsucc s1 = s1, numV = bdryCount (no punctures), card ≥ 4, measure ≤ n+5).
- E4 PLAN (closed G, all darts glued, numV = 1): cutG G d (σ same, α' fixes d, αd). Files Cut.lean:
  (cutG G d).flip e = cutG (G.flip e) d for e ∉ {d,αd}; non-flippable at d (identity) ⇒ ∀ es ∃ es',
  (cutG G d).flipSeq es = cutG (G.flipSeq es') d; reglue: Iso of cuts with ψ d1 = d2, ψ(αd1)=αd2 ⇒ Iso G1 G2.
  CutConn: S d = reach of d in cut(d); if ∀ d, αd ∉ S d: take d with min |S d|, e = σd; d ∉ S e ⇒ S e ⊊ S d,
  else d ∉ S(αe) (cut(αe)=cut(e), reach symmetric) ⇒ S(αe) ⊊ S d. Contradiction. αd ∈ S d ⇒ cut connected.
  CutType: ρ single cycle (numV=1); first-hit path lemma: x ~cut first hit of {d,αd} forward; ⟦σd⟧=⟦d⟧ in cut
  (if first hit from σd = ρ(αd) were αd then ρ^{m+1} fixes αd, orbit lemma ⇒ d hit earlier); numV cut = 2
  (eq_of_bdry_of_vtx separates d, αd); bsucc d = d, bsucc αd = αd (apply to αd; cutG G (αd) = cutG G d).

## HANDOFF
- DONE (all std axioms): Part 1 flip_connected / prop_4_10 / prop_12_3 (all surfaces); Part 2 TagTri.tflip_B
  (FST Lemma 9.7), TagTri.prop_7_10, TagTri.prop_7_10_closed; Part 3 fn_prop_16_10 (+ _tagged).
- Part 4: docs/formalization-survey/surf2/FEST-PLAN.md only. Suggested next Lean target: block calculus (M7.1)
  and "block-decomposable ⇒ B(T)" via puzzle pieces (M7.2); check library for FeST Thm 2.6 (`less3`) first.
- Not done: identification of TagTri with maximal compatible tagged-arc sets (FST Lemma 9.3, topological); tflip
  involution; BLUEPRINT.md §9 (SURF's file, not edited — coordinator may update status from the final report).
