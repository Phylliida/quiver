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
2026-12-08: PART 1 DONE (flip_connected / prop_4_10 / prop_12_3 for ALL surfaces, std axioms). Next: Part 2 (tagged).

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
### Parts 2-4: after Part 1 (tagged; FN 16.10; FeST plan).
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
- Part 1 DONE: Surfaces2/{Hole,HoleInv,HoleRemove,HoleLI,HoleStep,Cut,CutConn,CutType,CutStep,Dispatch,
  Prop410All}.lean all build; CheckAxioms.lean: e3_step, e4_step, exists_connected_cut, insC_locIndep, insC_lift,
  connUpTo_all, flip_connected, prop_4_10, prop_12_3 all [propext, Classical.choice, Quot.sound].
- Next: Part 2 tagged triangulations (plan to be written in Plan section), Part 3 FN 16.10, Part 4 FeST plan.
