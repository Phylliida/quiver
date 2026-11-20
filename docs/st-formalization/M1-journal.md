# M1 journal (Prelim + Rep)

2026-11-19 start. Read BLUEPRINT §1,3,4,5(M1), App A; journals.
Plan: (1) look at repo style + source lemmas to copy (TheoremA, IgusaSchiffler, Weyl, NZ);
(2) write ST/Prelim.lean, build; (3) write ST/Rep.lean incrementally, build; (4) axioms check; PROGRESS.md.
- Read repo style + sources (TheoremA colMat..., IgusaSchiffler reflProd_mul_colMat, Weyl IsW API,
  NZ rowE..., Kac.realRoot_sign). Blueprint scratch files are in this session's scratchpad/lean.
- Design decisions:
  * euler needs hskew too (B0 i i ≤ 0 and B0 i j ≤ 0 for i>j so toNat=0); add `euler_general`
    (no hyps, Σ x_i y_i − Σ (B0 i j).toNat x_i y_j) + `euler (hskew) (hup)`.
  * extDim1_simple needs no hyps; isExc_simpleRep needs only hskew.
  * API for M2: abbrevs C0/C1 (Ringel complex), Arrow sigma type, pre/post composition maps on
    C0/C1 commuting with delta, induced maps on HomSp/ExtSp (mapQ), bilinear comp, id.
  * pow lemmas: Hom via linear equivs C0(X^p,Y) ≃ (Fin p → C0 X Y) etc + ker transport + ker piMap;
    Ext via formula extDim1 = homDim − dim C0 + dim C1.
  * Prelim: also copy Weyl positivity (reflSimple_nonneg_of_ne, realRoot_nonneg_xor) using Kac.
- Next: write ST/Prelim.lean and build.
- Prelim.lean written, builds clean (renamed unused hNM -> _hNM). Rep.lean first draft written (~520 lines); now building/fixing.
- Rep.lean builds clean (3 fix rounds: no dot-notation on HomSp subtype -> HomSp.comp g f; ext on pi-domain linear maps splits domain, use LinearMap.ext/funext; omit before docstring). Next: axioms check, sorry grep, PROGRESS.md.
- Added SES before functoriality; preC*/homPre/extPre now take the fixed target Y explicitly; added Rows section (row exactness of Ringel complexes for SES, for M2 snake lemma). Building.
- Rows section builds. Probe scratchpad/m1/SnakeProbe.lean: SnakeLemma.δ' + exact_δ'_right/left instantiate with M1 API (connPost/connPre). Will paste into PROGRESS.md for M2. Next: review file, PROGRESS.md.
- Added RepIso (homDim_congr/extDim1_congr), SES.dimv_eq. All builds clean, 32 axiom prints standard, Literature not in closure. Next: PROGRESS.md.
- DONE: PROGRESS.md written (M1 section: actual statements, deviations, extra API, M2 notes incl. compiled snake-lemma snippet).
