# LEAF journal

## Goal
Replace Section 7 (psd.tex) of draft 4 by the "leaf reduction" (B mut-acyclic iff B̂_v mut-acyclic for some v),
with exact citations. Deliverables in docs/dyadic-descent/leaf/: LEAF-PROOF.md, CITE-SURVEY.md, LEAN-ROUTE.md.
Notes only (no Lean, no paper edits).

## Current state
- 2026-12-18: ALL THREE NOTES WRITTEN (leaf/LEAF-PROOF.md, CITE-SURVEY.md, LEAN-ROUTE.md); final report sent.
  Open: Cao-Li published numbering, dlPT/Ringel theorem numbers, FN §17 def numbers, Happel I.5.6 (not on hand).
- 2026-12-18: started. Read COMMON.md.
- DONE: leaf/LEAN-ROUTE.md. KEY NEW IDEA (leaf-row trick): mutating (E + leaf w->i, 3 arrows) along ks gives
  B + leaf row 3*(row i of C-matrix) (C-rows obey the frozen-row rule, positively homogeneous). So if row i
  of C = +-e_v^T (<=> dvec v = +-[P_i] by bil_dvec_cvec; <=> g(x_v)=e_i by NZ12 Thm 1.2 + DWZ Thm 1.7),
  B^_v is mutation-acyclic directly; no avoiding path, no CK06 Cor 3 / Cao-Li. Lean est. 1.1k-1.9k lines.
  Added as "Alternative to step 5" in LEAF-PROOF.md. NEXT: final report to coordinator.
- DONE: leaf/CITE-SURVEY.md (A: Sec 7 -> leaf; B: NZ12 (2.9) for (2.7), Bondal/FN §17 for Prop 2.3;
  C: dlPT/Ringel for Prop 3.1 (numbers unverified); rest keep). NEXT: LEAN-ROUTE.md.
- DONE: leaf/LEAF-PROOF.md (proof + citations + Sec 8 changes). (old NEXT:) CITE-SURVEY.md (read cert, coxeter,
  order, descent, heights, appendix selectively), then LEAN-ROUTE.md (grep Lean lib), then final report.

## Plan
1. Read psd.tex, algorithm.tex (Alg 8.1, Thm 8.3), skim others.
2. Check local papers: BMR full subquiver, BMRRT, BMR cluster mutation, cao-li, hubery.
3. Download BMRT math/0510359, CK II math/0510251, Fu-Geng 1811.04735 if missing.
4. Verify each step; write LEAF-PROOF.md.
5. Survey all tex for citable replacements -> CITE-SURVEY.md.
6. Lean route -> LEAN-ROUTE.md.

## Log
- Read psd.tex (Sec 7: Lemma 7.1 switch, Cor 7.2 psd-facts, Alg 7.3 insertion, Lemma 7.4 rounds, Prop 7.6),
  algorithm.tex (Alg 8.1 step 2 calls Alg insert; Thm 8.3 correct; Thm 8.4 time), intro.tex.
- No pdftotext/pdftoppm: wrote docs/dyadic-descent/leaf/tools/pdftext.py (zlib + Tj/TJ); works on CMH PDF.
- VERIFIED: BMR, Cluster mutation via quiver representations, Comment. Math. Helv. 83 (2008) 143-177,
  **Corollary 5.3** (published): "Let Q be a quiver which can be obtained by repeated mutation from an acyclic
  quiver. Then all full subquivers of Q have the same property." (consequence of Thm 2.13 + Cor 5.2; NOT in
  local arXiv source main.tex). Cor 5.2 = "Q' obtained from acyclic Q by mutation iff Q' quiver of End_C(T)^op".
  Thm 5.1 = Q_{mu_k T} = mu_k(Q_T). Text dump: leaf/tools/bmr-cmh.txt.
- Downloaded: docs/papers/caldero-keller-II-math0510251 (ck2.tex), bmrt-seeds-math0510359 (bmrt.tex),
  fu-geng-1811.04735 (fugeng.tex), buan-reiten-affine-math0507113 (br.tex).
- CK II (arXiv counters global): Thm 4 = main (i) M->X_M bij rigid indec <-> cluster vars, (ii) CT objects <->
  clusters compatible with mutation; proof gives beta(T,Q_T) = ({X_Ti}, B_{Q_T}); Cor 2 seed det. by cluster;
  **Cor 3: seeds containing x form connected subgraph** (acyclic Q) via Thm 5 (reduction C(H,M)/(M) = C_{H'});
  Cor 4: acyclic seeds connected (proof: acyclic seed <-> slice, Keller-Reiten). TODO published numbering.
- Cao-Li corconnected = Thm 6.2 by source counters (Prop 6.1 precedes). TODO published (Math Ann) numbering.
- BMRRT arXiv numbering: Prop 1.1 Happel ZQ (Dynkin), 1.3 AR triangles/tau_C induced, 1.6 ind C = ind H u H[1],
  1.7 Ext_C = Ext+DExt, (d) Hom_C(P,Y)=Hom(P,Y) for P proj; Lemma 3.1, Prop 3.2, Thm 3.3, Prop 3.4, Prop 3.5
  (tilting graph connected).
- KEY SIMPLIFICATION (step 3): in C, F=tau^{-1}[1] ~ id so tau_C X ~ X[1]; transjective indecs = P_i[m];
  P_i[m] is a summand of H[m], CT with End = End_C(H) = H^op (BMRRT 1.7(d)) -> acyclic quiver Q. No slices needed.
- Step 2 (affine): CB lectures §7 Lemma 2 (defect sign <-> preproj/regular/preinj). Linear independence of
  summand classes: options (a) Dehy-Keller §2.5/§2.6 Theorem (indices of CT summands form basis; unnumbered
  in arXiv) + index of module = dim via Cartan iso; (b) tilting module classes basis (classical, no local src).
  Buan-Reiten math/0507113 says (unnumbered, in proof) "[HR2] T has a preproj or preinj summand" (Happel-Ringel
  LNM 903).
- VERIFIED CK II published (numdam PDF, docs/papers/caldero-keller-II-math0510251/published.pdf): Thm 4,
  Cor 2, Cor 3 (§5.3, p.1000), Cor 4 — same numbers as arXiv. Cao-Li arXiv v2 PDF: "Theorem 6.2" (published
  Math. Ann. 377 (2020) 1547-1572 numbering not verified).
- VERIFIED Happel-Ringel, Construction of tilted algebras, LNM 903 (1981) 125-144 (docs/papers/
  happel-ringel-construction-lnm903/paper.pdf, scanned w/ OCR text): §1 p.126 "A hereditary: T tilting iff
  Ext^1(T,T)=0 and #summands = #simples"; **Lemma (3.1)** p.132: "A hereditary tame, T tilting => T has an
  indecomposable summand which is preprojective or preinjective" (proof: dims of summands generate G0 (x) Q,
  regular dims lie in defect-0 hyperplane). -> Step 2 Euclidean case done by citation.
- BMRT Proc AMS 135 (2007), Appendix Thm A.1: alpha, beta inverse bijections cluster vars <-> ind exc C_H,
  clusters <-> tilting objects, seeds <-> tilting seeds. BMR published Thm 6.1(a) seed/tilting-seed diagram.
- S psd => E Dynkin/Euclidean: paper's Prop 2.6 + Prop 4.2 + Lemma 4.3 (S congruent to G_E, order.tex l.88)
  + CB §4 Classification (1)-(3). Dynkin case "all indec = tau^m P_i": BMRRT Prop 1.1 (Happel I.5.6) +
  projectives form a slice (CK II proof of Cor 4); no verified textbook number (ASS VIII.1.13 is about
  injectives preprojective; not on hand).
- Cost: psd branch = n runs on n+1 vertices => Thm 8.3 becomes O(n^27 lambda^4) unless v chosen in advance.
  Idea (unproved, do not use): v avoidable iff summand v transjective iff c_v != 0 iff A\v pos def (Cor 7.2c).
