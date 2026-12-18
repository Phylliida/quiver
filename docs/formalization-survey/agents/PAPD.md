# PAPD journal

## Goal
Formalize §8 (Alg 8.1, Thm 8.2, Rem 8.4 content; NOT Thm 8.3 bit ops), §1 claims (§1.1 text, Thm 1.1 correctness),
global index `Paper/Main/Index.lean` + `Paper/Main/CheckAxioms.lean`. Directory `lean/QuiverMutation/Paper/Main/`.

Tasks in order:
1. Rename `Qm`/`Qm_skew` in `Paper/Order/Example44.lean` -> `Qm44`/`Qm44_skew`; update uses in Paper/Order; rebuild
   `QuiverMutation.Paper.Order.CheckAxioms`.
2. §1 claims: mu_3(Q_m) relabel of Q_{m-1}; m mutations make Q_m acyclic; no shorter sequence; triangle growth.
3. §8.1 components.
4. Alg 8.1 def + Thm 8.2 (indefinite branch first; PSD branch needs Paper.cor_7_3 from Paper/Leaf).
5. Remark 8.4 content (good-run entry bound) if clean; Thm 8.3 pending.
6. Global index + CheckAxioms.

## Current state (2026-12-18, end of session)
ALL TASKS DONE except Remark 8.4 entry bound (PENDING, reason below) and Thm 8.3 (out of scope).
Build: `lake build QuiverMutation.Paper.Main.CheckAxioms` (also builds Main.Index) — OK, every entry standard axioms.
Files (Paper/Main/): Intro 391, Alg 300, Sound 107, Complete 360, Components 191, Thm82 88, Index 331, CheckAxioms 171.
Headlines: sec_1_1_{mutate,open,no_shorter,triangle,growth}; thm_1_1(_canon); text_8_1(_local,_acyclic,_reach,
_components,_components'); Choices, Choices.canon, exists_linExt, runCore, alg81, alg_8_1; runCore_sound,
runCore_complete, thm_8_2, thm_8_2_canon; algMain.
Remark 8.4 PENDING: needs frame (E',L') of the proof of Thm 6.3 with ψ_i ≥ 𝓗^{2n+3} and |L'^{-1}| ≤ 𝓗^{2n+3};
thm_6_3 does not export it and these bounds are not proved anywhere in Paper/Heights.
Paper imprecision found: step 6 zero-entry rows (fixed in paper by main). §1.1: μ₃(Q_m) claim holds for m ≥ 0, fails m<0
(paper has m ≥ 1: fine); for m = 1 the result Q_0 is not an "oriented triangle" (edge of multiplicity 0) — cosmetic.
Step 3 with no real root: paper silent; formalized as "answer no".

## Plan
Files in `lean/QuiverMutation/Paper/Main/`:
- `Intro.lean` (§1.1): use `Paper.Qm` (m:ℤ, Cert/Intro). (a) `mutate 2 (Qm m) = relabel (swap 1 2) (Qm (m-1))` for m ≥ 0
  (FALSE for m<0, paper has m ≥ 1); (b) alternating seq [2,1,2,1,...] of length m gives relabel σ (Qm 0), acyclic;
  (c) lower bound: ∀ ks, IsAcyclic (mutateSeq ks (Qm m)) → m ≤ ks.length. Proof: reduce ks (mutate_mutate) to a
  reduced word; predicate P(T,l) := oriented triangle, all weights ≥2, weight opposite l strictly largest;
  step lemma: P(T,l), k≠l ⇒ P(μ_k T,k), new weight = product - old > old max. D(T,j,k): weights {2,2j,2j+2}
  with 2j+2 opposite k; μ_k gives D(·,j-1,k'). (d) triangle growth statement as in text.
- `Components.lean` (§8.1): reachability preserved by mutation (adj_path_mutate + mutate_mutate);
  `Comp.mutationAcyclic_iff_split`; `Dyadic.decideCompD`/`decideCompD_iff` for the component driver.
- `Alg.lean`: Algorithm 8.1 as noncomputable Bool function, parametrized by `Choices` (nonzero column of adj,
  linear extension, ρ̂ approximation, rounding) bundling their specs; canonical `Choices.canon`.
  Steps: F monic deg n agreeing with fPen on t≠0; ρ largest real root, >1, simple; z = chosen nonzero column of
  adj(pencilM B (coeff B) ρ), all entries ≠ 0; UstarRel acyclic; o = ext; U = companionAt B o;
  ∀t, det(pen U t) = F(t); K(U)_00 ≠ 0, x entries ≠ 0, ∃η=±1 StOk U (η sgn x); rows w_j (β = max(1,max|b|)),
  j=1..n+1: ∃ W, Outputs U w_j W ∧ V := WᵀUW, connected (Vᵀ-V) ∧ Indefinite (V+Vᵀ).
  IMPRECISION to report: Alg 5.2 requires w with no zero entry; step 6 may produce w_j with a zero entry ->
  formalize "skip rows with a zero entry".
- Soundness: x left eigvec (no rank argument: (U+ρUᵀ)adj = 0) ⇒ PassesSignTest; prop_5_4 frame (V, W⁻¹);
  bridge Paper.IsFrame (Euler E) → Frames.IsFrame U Q L with Q = Eᵀ-E; prop_4_6.
- Completeness: thm_4_8, text_4_f, lemma_6_1 (Setting6), def_4_5_any, thm_6_3, thm_5_11, prop_5_12;
  need lemma: Paper frame (E,L) of U with Uᵀ-U connected ⇒ Eᵀ-E connected (real roots supported in a component);
  G_E indefinite from congruence with G_U ≅ S.
- PSD: cor_7_3, lemma_7_1_a, lemma_7_1_c.

## Log
- exists_linExt added (Alg.lean); Choices.ext_spec now has the paper's hypothesis (acyclic). CheckAxioms rebuilt OK (162 entries). Now: text_8_1_components (MA B ↔ every closed connected part MA) via reindex lemma subM (subM B C) D' ≅ subM B (D'.map emb).
- Global `Paper/Main/Index.lean` (161 #checks, paper order, generated from sub-indices + Main) and `Paper/Main/CheckAxioms.lean` build; all 161 entries standard axioms only. Remark 8.4 entry bound: needs internal frame of thm_6_3 proof (not exported) -> marked PENDING. Next: linear-extension existence lemma so Choices.ext_spec uses the paper's hypothesis (acyclic).
- `Components.lean` (text_8_1_local/acyclic/reach/text_8_1) and `Thm82.lean` (indefinite_of_not_psd, thm_8_2, thm_8_2_canon, algConn, algMain, thm_1_1, thm_1_1_canon) build; axioms standard. Theorem 8.2 DONE incl. PSD branch (Leaf cor_7_3 available). Scratch axiom file retired to lean/old/Paper/Main/.
- `Paper/Main/Complete.lean` compiles: realRoot_side, isConnected_of_frame, indefinite_congr, adjM_ne_zero, HypH.ne_zero, poly_unique, fU_monic, fIsPoly_fU, abs_le_betaB, runCore_complete (indefinite branch DONE). Paper step 6 fix adopted by main. Next: Thm82.lean (PSD branch via Leaf cor_7_3), components, index.
- `Paper/Main/Sound.lean` compiles: det_pen, fU_eq_of_det, xRow_eig, companion_transpose_sub_self, frames_of_isFrame, runCore_sound. Told main about step-6 zero-entry imprecision. Next: Complete.lean (indefinite): need frame-connectivity lemma, indefinite congruence, adj M(ρ) ≠ 0 via gauge.
- `Paper/Main/Alg.lean` compiles: Choices (+canon), FIsPoly, betaB, epsRho, trialRow, GoodV, Step5, Step6, adjM, zCol, ordOf, runCore, alg81, alg_8_1, runCore_eq_true, FIsPoly.unique. Next: Sound.lean.
- Task 2 DONE (compiles with lake env lean): `Paper/Main/Intro.lean`: sec_1_1_mutate (m ≥ 0), sec_1_1_open, sec_1_1_no_shorter, sec_1_1_triangle, sec_1_1_growth (+ Tri.T/mult/maxMult/Oriented/Big/Desc/red machinery).
- 2026-12-18: journal created.
- Task 1 DONE: Example44/49: Qm->Qm44, Qm_skew->Qm44_skew, and also Um->Um49 in Example49 (third clash with Cert/Intro; told main). `lake build QuiverMutation.Paper.Order.CheckAxioms QuiverMutation.Paper.Order.Index` OK.
- Dup-name scan over Paper/: only Qm, Qm_skew, Um clashed (ex35 was a regex artifact).
