# TLPSURF4 journal (affine type A) — also the journal of successor TLPSURF5

## Goal
Formalize the TLP criterion for affine type A (annuli) in `lean/QuiverMutation/TLPSurf/` (new files `Ann*.lean`,
`AffineA.lean`; namespace `QuiverMutation.TLP.Annulus`): milestone M3 of `docs/formalization-survey/agents/TLPSURF.md`.
Types A and D are done and committed (`TypeA.lean` `tlp_typeA_iff`; `TypeD.lean` `tlp_typeD_iff`). Read the M3 design in
`TLPSURF.md` ("M2/M3 design and handoff") and the reusable pieces listed at the end of `TLPSURF2.md` ("TLPSURF3
session"): the family lemmas in `Deg.lean` (one-step degree tracking, family ⇒ `TLPOnline`), gauge certificates in
`DGauge.lean` (`GCert`), and the words-avoiding-two-labels technique (`test_by_word`, `test_by_word2`).

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of affine type A" (the cyclic list, the
test, changes of the list, preparing comparisons, necessary bounds between families, sufficiency); status
`P10-RESULTS.md` item 15 (hand-checked; numerical 1,136/1,136, lookahead reruns identical). Reference implementation:
`docs/prover-prompts-2026-12-19/checks/p10_affine_a.py`.

Headline: `tlp_affineA_iff`: for a triangulation of the annulus (choose the model: bridges and the two boundary
families, sectors with bases), TLP ⇔ ∃ heights p with the reference-degree relation on arrows and (1) spread ≤ 1,
(2) every peripheral height ≤ every bridge height, (3) on each boundary with ≥ 4 marked points all peripheral heights
equal. Also `tlpOnline_affineA` and `tlp_iff_tlpOnline_affineA` if the proof gives them. Add to `TLPSurf/Index.lean` and
`TLPSurf/CheckAxioms.lean` (back up the old versions to `lean/old/TLPSurf/` before editing).

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you and
TLP4, which works in `lean/QuiverMutation/TLPRank4/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPSurf.<File>` (background for long builds).
- Do not change committed headline statements in `TLPSurf/` (type A, type D). Never edit `lean/QuiverMutation/Spec/`,
  `lean/QuiverMutation/TLP/`, `lean/QuiverMutation/Surfaces/`; never run `scripts/spec_gate.sh`; do not touch the
  CollatzCycle WIP files or `lean/scratch-*`.
- Context budget: if you approach your limit, stop at a building state, write the exact next step in Current state,
  and send the final report; the coordinator launches a successor from this journal.
- If a statement is false as written, stop and report with evidence.

## Current state
**End of TLPSURF5 session (2026-12-20). M3 COMPLETE.** All files build, no sorry; `#print axioms` =
[propext, Classical.choice, Quot.sound] for all 26 entries of `TLPSurf/CheckAxioms.lean`, including the new
`ASt.nec_outer`, `ASt.nec_inner`, **`tlp_affineA_iff`**, **`tlp_iff_tlpOnline_affineA`** (in `AffineA.lean`).
Build: `lake build QuiverMutation.TLPSurf.Index QuiverMutation.TLPSurf.CheckAxioms`.
Backups: lean/old/TLPSurf/AffineA_v1.lean, Index_v3.lean, CheckAxioms_v2.lean.
New files (TLPSURF5): AnnNec5 (227, staged-comparison framework `ASt.Pos`/`ASt.Rel` + combinators, face
inequalities, flips of a label), AnnNec6 (139, disjoint arcs `relD1`, `relD2`, wrap cores `d2core_out/in`),
AnnNec7 (202, nested local cases `n1a`–`n1e`, `n2a`–`n2e`), AnnNec8 (116, `Rel.recut`, translations
`alignL/R_out/in`), AnnNec9 (191, `relN1`, `relN2`, `relBd`, `nec_bd`, `nec_outer`, `nec_inner`).
Headline statements unchanged: tlp_affineA_iff = tlp_affineA_iff_small without hp3, hq3.
Nothing left for M3. (Earlier session-1 state below in the Log.)

Session-1 summary (TLPSURF4): AnnModel … AnnNec4, AffineA (tlpOnline_affineA, tlp_affineA_nec,
tlp_affineA_iff_small); necessity of consistency + conditions (1), (2) in AnnNec1–4.
## Plan
Model (annulus triangulations, flips, flip = mutation) → gauges → sufficiency → reference order → necessity →
`tlp_affineA_iff`.

**Design (TLPSURF4).** *Cut-polygon model*: labels `Fin (m+1)`, cut bridge `c`, chords `T`; polygon
`N = p+q+2`, vertices `0..p` outer (x0..x0+p), `p+1..p+q+1` inner (y0+q down to y0); `c` sits on the two
sides `s1 = (0, p+q+1)` (= `T c`) and `s2 = (p, p+1)`; `AnnTri p q c T`: `1 ≤ p, 1 ≤ q`, `T c = s1`,
`IsTri N (T ∘ c.succAbove)` (reuse all of type A for labels ≠ c). Matrix `annB` = chord sum
`phi E x y = ind ArrE x y - ind ArrE y x` with `c`'s two chords (explicit cases). Kinds: bridge
`x.1 ≤ p < x.2`, outer `x.2 ≤ p`, inner `p < x.1`. **Reference = paper's g** (label level):
`gP i j = 1` if `i` bridge, `j` peripheral; lex `[(T j).1 < (T i).1]` if both peripheral; else 0.
(Checked: matches A→u→v→A with 1 on v→A for both boundaries; gauge differs from the strip/lex
reference by `q = -[inner peripheral]`.) Weak gauge certificate (composite condition only on pairs
that become arrows) holds for all quad types: ac-flip constants OOOO/IIII/OOOI/OOII: 0, OIII: −1
(a<b<e<d, O = outer vertex ≤ p).
Flip at `k ≠ c` = type A flip (per-chord identity from generalized `arr_*` lemmas + no cancellation
of `c`'s two chords). Flip at `c`: re-cut at another bridge `d=(u,v)` (regions R=[u,v], L=rest;
ψ_R x = x-u (x≤p) / x+N-1-v; ψ_L x = x+p-u (x≤u) / x-v+p+1), then flip.
Sufficiency: own family lemma where the step may assume degrees in {0,1} and no cut-cut; strategy
per quad type. Necessity (paper H): N1 bridge z/peripheral A via cut at z (faces at s1/s2 + type A
insertions); N2 bridges via common neighbour w=(u,N-1) (both arrows into w); spread from N1+N2;
N4 same boundary (disjoint: 2-path B→x→A' + no cut-cut; nested: 4 cases + reflection).

**Sufficiency strategy (checked by hand, TLPSURF4)**, quad a<b<e<d, k = ae (ac) or bd (bd), v = new
height of k, s = v − H k − cst, legal(0) ⟺ all out-degrees of k are 0, legal(1) ⟺ all in-degrees 0;
invariant X = Test ∧ degrees ∈ {0,1} (composite arrows keep {0,1} since a legal s zeroes one side):
- OOOO/IIII (both configs): v = H(ad) (ad is a label; p ≥ 4 const, p = 3 then ab, be, ed are sides).
- OOOI-ac (split, ae O→bd B): v = H(ad). OIII-bd (split, bd I→ae B): v = H(ab).
- OOII-ac (swap): v = max(H be, H ad); OOII-bd: v = min(H be, H ad) (be, ad always labels).
- OOOI-bd (merge → outer): if 4 ≤ p ∧ ∃ outer i ≠ k: v = H i (common value); else
  v = H k − 1 if (legal(0) ∧ H k is max) else H k. OIII-ac (merge → inner): same with q, inner.
Test(H') only needs: |v − H j| ≤ 1, per ≤ bridge for k's new kind, T3 for k's new kind.

## Log
- 2026-12-20 (end of session 1): AnnNec1–4 (necessity of consistency, (1), (2)), AffineA
  (tlpOnline_affineA, tlp_affineA_nec, tlp_affineA_iff_small), Index/CheckAxioms updated.
- 2026-12-20: AnnStrat (211), AnnStrat2 (~420), AnnStrat3 (~300), AnnSuff (~250), AnnRef (~300):
  sufficiency (tlpOnline_of_test) and the reference order (exists_refA) done.
- 2026-12-20: AnnModel (209), AnnArr (286), AnnFlip (213), AnnCut (~720), AnnGauge (~390),
  AnnState (221) build; no sorry.

## TLPSURF5 session
- 2026-12-20: started; reading AnnNec1–4, AffineA, P10-PROOF "All ranks of affine type A".
- TLPSURF5 design (2026-12-20). **Rel framework** (AnnNec5): `Pos y H W` := ∃ o, HasCut y.B o (y.D H) ∧
  (∃ o', LRun y.B o W o' ∧ LinProper (mutateSeq W y.B) o'); `Rel y e f c₀` := ∃ W, ∀ H, Pos y H W → H e − H f ≤ c₀.
  Combinators: Rel.apply (TLP x ⇒ conclusion), Rel.final (degrees + no cut-cut at y), Rel.pre (word avoiding e,f),
  Rel.congr (same B, same gP on arrows: recut), Rel.faceL/faceR (face inequality at y composed), Rel.ins (CPS
  insertion stage via exists_insert). Face facts for peripheral chords of one boundary: ab ≤ ae ≤ be, ab ≤ be.
  **Generic boundary** (lo, s) ∈ {(0,p), (p+1,q)}, hi = lo+s. Boundary-specific: D2 core (X=(lo,x2), Y=(y1,hi):
  X → c → Y; outer faces (0,x2,N−1),(y1,p,p+1); inner faces (p,p+1,x2),(0,y1,N−1)), alignL/alignR (recut at
  bridge (a1,N−1)/(a2,N−1) outer, (0,a1)/(0,a2) inner). Generic: D1 (2 face stages via X'=(x1,y2)), D2 (faces to
  (lo,x2),(y1,hi) + core), N1 (A ⊋ B, H A ≤ H B): (a) b2=a2 face; (b) a2−b2≥2: R=(b2,a2) + D2(B,R);
  (c) a2 ≤ hi−2: R'=(a2,a2+2) + D2(B,R'); (d) a2−b2=1, |B|≥3: B'=(b1,b2−1) ≤ B + (b); (e) a2=hi−1, |B|=2: flip
  trick (F=(a1,hi), flip A→C=(hi−2,hi), D2(B,C)); a2=hi, a1>lo: alignL → (c)/(e); full A: A'=(b1,hi) + alignL.
  N2 (H B ≤ H A) mirror: (a') b1=a1; (b') L=(a1,b1) + D2(L,B); (c') a1 ≥ lo+2: (a1−2,a1); (d') B'=(b1+1,b2);
  (e') a1=lo+1 flip bd→ac; a1=lo: alignR; full: A'=(lo,b2).
- TLPSURF5: AnnNec5 (227, framework Pos/Rel + face/flip/label lemmas) and AnnNec6 (139: relD1, relD2,
  D2Core, d2core_out, d2core_in) BUILD. Next: AnnNec7 nested cases N1 (a)–(e), N2 (a')–(e').
- TLPSURF5: AnnNec7 (202: n1a–n1e, n2a–n2e) BUILDS. Next AnnNec8: Rel.recut, AlignL/AlignR defs (translate
  all chords inside [a1,a2] so a1 ↦ lo, resp. a2 ↦ lo+s) for outer (bridges (a1,N−1)/(a2,N−1)) and inner
  (bridges (0,a1)/(0,a2)); AnnNec9: relN1/relN2 (cases notEnd → n1c/n1a/n1b/n1d/n1e; end → alignL; full →
  A'=(b1,hi)), relBd (disjoint D1/D2, nested N1/N2), nec_outer/nec_inner.
- TLPSURF5: AnnNec8 (116: Rel.recut, recutTo_T, AlignL/AlignR, align_core, alignL/R_out/in) BUILDS.
  Writing AnnNec9 (relN1_ne/relN1_end/relN1, relN2_ns/relN2_start/relN2, relBd, nec_bd, nec_outer, nec_inner).
- TLPSURF5: AnnNec9 (191: relN1, relN2, relBd, nec_bd, **nec_outer**, **nec_inner**) BUILDS, no sorry.
  Next: AffineA (backup to lean/old/TLPSurf/AffineA_v1.lean): tlp_affineA_iff, tlp_iff_tlpOnline_affineA;
  Index/CheckAxioms update.
- TLPSURF5 (end): AffineA extended (tlp_affineA_iff, tlp_iff_tlpOnline_affineA), Index/CheckAxioms updated;
  CheckAxioms builds, all 26 axiom lines = [propext, Classical.choice, Quot.sound].
