# COQ2 — remaining Fomin–Neville (2406.03604, COQ-9.tex) + Neville (2409.17832) results

## Goal
Formalize (faithful, unconditional, std axioms) every FN/Neville result COQ left undone: FN Thm 2.16 (LP
construction), Prop 3.1, Thm 11.17 (sub-COQ form), Props 13.2, 13.5, 13.11, Thm 15.3 (FiniteType/), Thm 15.7,
Cor 15.12, Props 16.10, 16.12 (task said "16.13"), Cor 19.3, Prop 19.5, Thm 19.8, §9–§10 example formulas,
Neville Prop 3.21, Cors 6.2, 6.6–6.8 (task said "7.2, 7.6–7.8"); corrected FN Prop 5.6 + Lean disproof of the
printed statement. Lean dir: lean/QuiverMutation/COQ2/ (new files only; COQ/ read-only). No subagents (the
coordinator already runs 5 agents).

## NUMBERING (verified against paper.pdf; script docs/formalization-survey/coq2/scripts/number.py skips
## \iffalse..\fi and \hide{..}; /tmp/coq2/pdftxt.py extracts labels from the PDF)
FN old (COQ) -> correct: Cor 8.6->8.5, Prop 8.7->8.6, Cor 8.8->8.7, Cor 8.9->8.8, Prop 8.11->8.10,
Prop 8.12->8.11, Lemma 14.10->14.8, Prop 14.11->14.9, Cor 14.12->14.10, Def 14.20->14.18, Def 19.18->19.16,
Prop 19.19->19.17, Obs 19.17->19.15, Conj 12.10->12.9; "Prop 16.13"->16.12 (pr:exceptional-11); §9 "Props 9.9,
9.10" are inside \iffalse (do not exist). Unchanged: 2.6, 2.14, 2.16, 3.1, 4.4, 4.5, 4.8, 5.6, 6.4, 7.1, 7.5,
11.17, 13.2, 13.3, 13.5, 13.11, 14.2, 14.3, 15.3, 15.7, 15.12, 16.5, 16.10, 18.8, 19.1, 19.3, 19.5, 19.8.
Neville old -> correct: Thm 4.5->4.4, Lemma 4.7->4.6, 4.8->4.7, Cor 7.2->6.2, Cor 7.6->6.6, 7.7->6.7,
7.8->6.8 (Prop 3.21, Thm 1.1, Rem 1.2 unchanged). Coordinator informed (2026-12-07); asked for aliases in
COQ2/Numbering.lean; coordinator will fix COQ/ later (COQFIX).
Examples: Ex 9.1 (n=2), 9.2 (n=3), 9.3 (n=4), 9.5 (Q_m), 9.6 (Q_{m,δ}), 10.1 A_n, 10.2 D_n, 10.3 E_n, 10.5-10.7
trees on 6/8/9 vertices.

## Conventions check (Prop 5.6)
FN wind = (1/n)Σθ(σ,u_i,u_{i+1}) − ℓ = #clockwise wraps on forward edges − #ccw wraps on backward edges;
Lean `wind` (Wiggle.lean) = Σ_i [+1 if u_i→u_{i+1}, pos(u_{i+1})<pos(u_i)] − [1 if u_i←u_{i+1},
pos(u_i)<pos(u_{i+1})]: identical. r = #{i: u_i→u_{i+1}}, ℓ = #{i: u_i←u_{i+1}} identical. σ_→=(v_1..v_n) has
wind 1−ℓ, σ_←=(v_n..v_1) has wind r−1 (Prop 3.1 proof). In σ_→ forward-middle vertices (v_{i-1}→v_i→v_{i+1})
are proper, backward-middle ones are not; in σ_← the reverse. So the printed Prop 5.6 is FALSE (both halves);
correct: wind<r−1 ⇒ every v_i with v_{i−1}→v_i proper in class; wind>1−ℓ ⇒ every v_i with v_{i−1}←v_i proper;
wind=r−1 ⇒ v_{i−1}→v_i→v_{i+1} not proper; wind=1−ℓ ⇒ v_{i−1}←v_i←v_{i+1} not proper (= swap the arrows).
Counterexample to printed 2nd half: oriented 3-cycle, own order (FN Ex 6.3 says all 3 vertices proper there).
NOTE for BBH-ERRATA wording: FN Ex 6.3 does not say "every 3-vertex COQ is proper"; it says that for the
labelling with arrows a→b, b→c the order (a,b,c) makes all vertices proper.

## Current state
- 2026-12-08 (end of session): 18 files, 5085 lines in lean/QuiverMutation/COQ2/, all build
  (`lake build QuiverMutation.COQ2.CheckAxioms`), 58 headline `#print axioms`, all ⊆ {propext, Classical.choice,
  Quot.sound}. Details of each file in the Log below.
- NOT DONE: FN Thm 2.16 (LP; plan in Log), Thm 19.8 (n = 3; plan: reversal orbits R, Q(R) invariant under σ_k via
  the fn_prop_19_5 construction — ρ_c B_S is always proper for n = 3 — plus Lemma 19.11 casework on sign
  patterns: proper complete patterns in position coords (+,+,+),(+,−,−),(−,+,−) [product +, pairwise sink/source
  mutations] and (+,+,−) [alone]; forests: orientations connected by sink/source mutations), Prop 16.12 for
  E_k^(1,1) (needs relabel-invariant certificate; E6^(1,1) has 49 iso classes), Prop 16.10 beyond the
  (1,1)-marked-point annulus (surface theory), Ex 9.5/9.6 lattice claims, Ex 10.5–10.7, cosquare matrices of
  Ex 10.1–10.3.
- Proposed upstream edits: (1) COQ/ renames per NUMBERING (coordinator: COQFIX); (2) BBH-ERRATA FN entry: replace
  "contradicting FN's eg:3-vert-always-proper (every 3-vertex COQ is proper)" by "contradicting FN Ex 6.3 (for the
  labelling with arrows a→b, b→c the cyclic ordering (a,b,c) makes all three vertices proper)"; conventions now
  confirmed (NCycle.lean `wind_eq_desc`), corrected version formalized (`fn_prop_5_6`), printed version refuted
  (`fn_prop_5_6_as_printed_false`).

## Plan (priority order) and proof sketches
1. Numbering.lean: aliases with correct numbers. 
2. Prop 3.1 (NCycle.lean): setting IsChordlessCycle B w with w : Fin n → Fin n (bijective). Bounds per edge:
   eta in [?]: use θ-free formulation: n·wind = Σ_i (pos(u_{i+1}) − pos(u_i) + n[wrap]) ... Attainment via
   orders σ_k. (a) NoWiggle o := ∀ a, B (o a) (o (a+1 mod n)) ≠ 0. (c) o = rotation of w or of reversed w.
   Prop 5.6 corrected + `fn_prop_5_6_printed_false`.
3. Prop 13.5 (complete: uniqueness via CycOrd determined by B; VF ⇒ proper via order j, Out(j) by indegree,
   In(j) by indegree; 8-case check, the two mixed cases use vortex-freeness). Prop 13.11 (direct proof for all
   n: L = In(b) b Out(b), L' = In Out b; new arrows only In→Out; two cases give vortex in μ_b Q). Thm 15.7 by
   induction on PMClass.
4. Thm 15.3 via Neville Thm 1.1 (finite type ⇒ mutation-acyclic by IsOrientationOf.mutEquiv_quiver).
5. Neville Prop 3.21, Cor 6.2, 6.6, 6.7, 6.8.
6. Thm 11.17 (restriction machinery + general Lemma 11.16).  7. Prop 13.2.  8. §9-10 formulas.
9. Cor 15.12 (forks, Warkentin Lemma 2.5).  10. Prop 16.12 (E,E^(1) via Neville; X6,X7 via even paving; E^(1,1)
   needs a kernel-checked certificate).  11. Cor 19.3/Prop 19.5/Thm 19.8.  12. Thm 2.16.
13. Prop 16.10 needs surface triangulations (not in library) -> report; do quiver-level core (Cor 16.9).

## Log
- Numbering.lean DONE (aliases fn_cor_8_5 … fn_prop_19_17, neville_thm_4_4), builds.
- NCycle.lean IN PROGRESS: done rCount/lCount/descCount/NoWiggle, wind_eq_desc (wind = #descents − ℓ),
  fn_prop_3_1_bounds, extreme analysis (desc=1 ⇒ o a = w (a+c); desc=n−1 ⇒ o a = w (c−a); converses),
  cyc_of_noWiggle / noWiggle_of_cyc. NEXT: TFAE, family famO k s (key: j=0→n−1, 1≤j≤k→k−j, else j−1;
  desc = k), wEquiv_of_wind_eq (explicit potential along cycle), Prop 5.6 corrected, printed-false.
  Lean gotchas: Fin NatCast is scoped (use Fin.induction + Fin.coeSucc_eq_succ); annotate `a : Fin (m+1)`
  (else weird CategoryTheory instances); `add_comm` w/o args rewrites `m + 1` in types; finRotate_apply.
