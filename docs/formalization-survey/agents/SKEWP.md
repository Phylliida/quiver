# SKEWP journal (M3 of the skew-symmetrizable decider)

## Goal
M3 items for skew-symmetrizable B (symmetrizer d), in `lean/QuiverMutation/SkewP/`:
`seedOrderS`, `neville_fnS` (Theorem P via Seven's chordless cycles with signs, generalizing `SevenCycles.lean`),
`spectralDataS_nonempty`, UNIT branch `decideUnitCS` (+ sound/complete, `compSysS_of`), `select_stageS`.
`hST : SpeyerThomasS d B⁰` only as internal staging until SKEW2 lands `speyerThomasS` (check `Skew/ST/`).
Status message to main after Theorem P and after UNIT. Rules: COMMON.md (no subagents, no git writes, zero axioms).

## HANDOFF / Current state
2026-12-08 (end of session). DONE, unconditional, standard axioms (SkewP/CheckAxioms.lean):
- Theorem P: seedOrderS, neville_fnS, thmPS (Final.lean; `_st` versions take STAllS = ST "only if", proved by
  `stAllS := Skew.speyerThomasS_onlyIf`).
- UNIT: decideUnitCS (guard |b|≤4, fuel n^8+1), decideUnitCS_sound, decideUnitCS_complete, compSysS_of,
  decideUnitCS_true, cost_decideUnitCS_le (≤ (n+s+3)^19), cGramS_admissible, abs_mul_le_four.
- Spectral: spectralDataS_nonempty (IsSymz d B, connected, wild; no orientation hypothesis) via unfolding
  (SpecUnfoldS, SpecConnS, SpectralS).
NOT DONE: select_stageS. Its library chain needs the ST **"if"** half: select_stage → perronNO_cls (SelectExists)
→ select_pass_cls (SelectPass) → seed_of_frame (Lemma seedframe, `(speyerThomas ..).2`); also SelectMinus uses
seed_of_frame. The "if" half for species is blocked (coordinator: needs a new descent argument). Besides, the
SELECT port needs the chamber/caps layer (AxisFactsProof, Comb/TauShift, Comb/PerronSign, SignStable,
OracleData, CertStage; blueprint rows 14+18-20, ~10k lines). Sign-only parts (fn_wiggle, Sel.lambdaOrder,
winding) can be transferred from the skew matrix D·B as done for UNIT.

## Plan
Staging: `SkewP/IgusaS.lean` defines `STAllS : Prop := ∀ m d B, IsSymz d B → UpperLabelled B → SpeyerThomasS d B`
(full M1 statement; needed for `bigQ B⁰ w` with symmetrizer (d,d) in seedGram, not only for B⁰). Staged theorems
carry `(hST : STAllS)` and have suffix `_st`; the headline names (`seedOrderS`, `neville_fnS`, ...) are introduced
only once SKEW2's `speyerThomasS` exists (wrappers in `SkewP/Final.lean`).
Theorem P port (order):
1. `IgusaS.lean`: `bigQ` IsSymz (d,d), det(cartan bigQ)≠0 w/o skew, `igusaSchiffler_nondegS` (T diag = rootLen,
   c_G = reflProd G' simple with G'_ab = G_ab/ℓ_a, `mul_reflProd_simple_gen`), `seedGramS_st`.
2. `SeedOrderS.lean`: rootLen c_a = d_a by induction along ks jointly with `cvec_mutate_memS`; `seedOrderS_st`
   (gram = companionAtS d B^t σ, StOk, positives first, roots).
3. `SevenS.lean`: `aTS = bil (symz d Q0) c_v c_w`, key: a_vw = ∓ d_v b_vw by order; cores with d-factors
   (|a_vw| = d_v|b_vw|; mcoef red case = -b_kp, not b_pk); copy Cycles section; `neville_fnS_st`, `thmPS_st`.
Then UNIT (Unit*.lean, ~3.4k), spectral (unfolding vs Ringel port: decide), select_stage.

## Log
- 2026-12-08: created dirs `lean/QuiverMutation/SkewP/`, `docs/formalization-survey/skew-p/`.
- IgusaS.lean built (igusaSchiffler_nondegS, isSymz_bigQ, cartan_bigQ_det_neS, seedGramS_st).
- SeedOrderS.lean built (cvec_mutate_memS_st, cvec_rootLen_st, cvec_generateS_st, seedOrderS_st).
- Theorem P design: Cycles section of SevenCycles works over any SKEW matrix with the right sign pattern, so use
  `BT d Q0 ks := Om d (seedOf Q0 ks).B` (skew, same signs as B^t) and `aTS = (c_v,c_w)` in `symz` form;
  key: aTS v w = ∓ BT v w by order. `SevenCoreS.lean` = Section Seven analog (hand-written); `SevenS.lean` = Cycles
  section copied by substitution ((seedOf Q0 ks).B -> BT d Q0 ks, aT Q0 -> aTS d Q0, hskew hup -> hST h hup) + patches
  (reduce_core 1st conjunct now `0 < BT'`; mutate uses -> BT_mutate_row/col, BT_mutate_srcpair).
- SevenCoreS + SevenS built; neville_fnS_st, thmPS_st axioms clean.
- UnitAdmS.lean built: cGramS, AdmissibleS, cGramS_admissible_st, cGramS_psd, abs_mul_le_four_st, abs_le_four_st, rad_mutateS, rad_baseS (latter unconditional via rootSC).
- UnitBlockS.lean built.
- UnitPivotS, UnitPivotGameS (dform_mutateS, game2_noblockS), UnitSourceS (source_game_countS ≤ n^8 via SkewUG.NS) built.
- UnitRestrictS, UnitCompSysS (CompSysS, compSysS_of_st) built.
- UnitAlgoRunS, UnitGlueS, UnitAlgoDefsS (guard ≤4, fuel n^8+1), UnitAlgoGameS built (script docs/formalization-survey/skew-p/scripts/port_unit.py; namespace QuiverMutation.SkewP.UnitAlgoS opens QuiverMutation.UnitAlgo inside; own names shadow).
- UNIT branch complete (staged parts on STAllS); CheckAxioms clean.
- Discharged staging with SKEW2's speyerThomasS_onlyIf; Final.lean wrappers; all axioms clean.
- Coordinator: STAllS discharge committed; continue spectral + select (flag if select needs the ST "if" half).
- Spectral detail: avoid rotation entirely: orbit-SUM σ intertwines Φ̃ with coxeter of Aᵀ = DΦD⁻¹ (σ s̃_{O_i} = r_{Aᵀ,i} σ),
  so y± := D⁻¹ σ(ỹ±) > 0 are Perron vectors of Φ. P (lift) gives eigenvalue inclusion + simplicity. File SpecUnfoldS.lean.
- SpecUnfoldS.lean built: LL/eL/ob, Bt (skew, upper, cartan_Bt), blk, coxeter_Bt_eq, coxeter_Bt_Pv (ΦP=PΦ), Sv_coxeter_Bt (σΦ̃=coxT σ), coxT_diag (coxT D = D Φ). NEXT: connectivity of Bt (gcd d = 1) + SpectralS transfer.
- SpecConnS.lean built: isConnected_Bt (gcd d = 1). NEXT: SpectralS.lean (normalize d via Finset.extract_gcd; transfer SpectralData).
- SpectralS.lean built: spectralDataS_nonempty (h : IsSymz d B) (hconn) (hwild) — no upper-labelled needed; axioms clean.
- Session end: select_stageS not started; needs ST 'if' half (seed_of_frame) — flagged.
