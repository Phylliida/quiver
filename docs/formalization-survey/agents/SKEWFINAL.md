# SKEWFINAL journal (M5: `mutationAcyclic_in_P_S`, skew-symmetrizable mutation-acyclicity in P)

## Goal
Computable `decidePolyS` (B alone if cheap, else (d,B)) with `mutationAcyclic_in_P_S : IsSymz d B →
(val = true ↔ MutationAcyclic B) ∧ cost ≤ (n + size(maxAbs B) + size(max d) + 3)^k`. Lean dir
`lean/QuiverMutation/SkewFinal/`. Pieces: (1) exact Oracle ψ_j (species grid functional), (2) normPosC start,
(3) wild-branch decider (candidatesS × j ≤ 2n × signs → accelVS → certStageCS), (4) UNIT branch + PSD/wild dispatch +
components/glue + final theorem. Status msgs after (1), (3), end.

## Current state
2026-12-11: started; read COMMON, BLUEPRINT (M5 + errata), SKEWAFF5 / SKEWCAPS2 handoffs, SKEWP.

## Plan
Template: the 272 chain (DecideFinal → DecideP → DecideTop/DecideComp/DecideConn → decidePW' (DecideWildRoot)).
Version first with (d, B) inputs (d enters `companionAtS d`, `certStageCS d`, `D = maxD d`); B-alone later if cheap.
Files (namespace `QuiverMutation.SkewFinal`):
1. `OracleS.lean`: SbS n β = n(1+β)^n+1, ePhiS, betaBS; rowS(coxeterAtS) ≤ SbS (coxUnitS_rowsum_le); adjC entries
   (LinAlg.abs_adjCoeff_le_nat); oracle existence = seed_oracle_inputsS + Exact.mkOracle + DecideW.exists_oracle;
   cost of `DecideW.rawO` lin/quad on Small (VaccS n (aS β D) (BnCS n β D)) via Exact.signCost_le/Gv_lnorm/
   Gquad_lnorm; closed bound (own sigBq with q; PB calculus Z = n+size β+size D+3).
2. `SelectCS.lean`: costed `candidatesCS` (lambdaOrderC/perronExtC on signMatrixS, copy of perronSignC with
   coxeterAtS), val = candidatesS, cost bound.
3. `WildS.lean`: runOneS/runSeedS/decidePWS d B'; sound (certStageCS_sound), complete (select_stageS +
   accel_cert_stageS + oracle); `WildCostS.lean`: cost (cost_accel_goodS_poly, cCertS_le, berkC/adjC poly costs).
4. `WildPsdS.lean`: isWild_of_not_psdS (WildPSD.exists_root_gt_one with U = companionS d Q = D·companion Q).
5. `CompS.lean`: components/closure/split for IsSymz (port DecideComp/DecideTop/DecideConn).
6. `FinalS.lean`: decidePolyS, mutationAcyclic_in_P_S; CheckAxioms.lean.

## Log
- DONE `SkewFinal/OracleS.lean` (builds): ePhiS/SbS/betaBS/VS/lamWS/CoWS, abs_coxeterAtS_le, rowS_coxeterAtS_le,
  abs_adjC_leS, **exists_oracleS** (seed_oracle_inputsS + Exact.mkOracle + DecideW.exists_oracle: exact oracle of
  σs·ψ_j with raw part `DecideW.rawO (berk Φ) (SbS n β) (adjC Φ) ..`), **cost_rawO_linS/quadS** (≤ CoWS on
  Small (VS n β D)), sigBq/signCostB_le_sigBq (general q), SbS_le, betaBS_le, VS_le, lamWS_le, **CoWS_le**
  (CoWS ≤ 10^15 Z^30, Z = n+size β+size D+3). Status message 1 sent.
  NEXT: SelectCS.lean (costed candidatesS), then WildS.lean.
- DONE `SkewFinal/SelectCS.lean` (builds): cPreS, sgnCS, perronSignCS (template SelC.perronSignC with
  Φ = coxeterAtS), val_perronSignCS, cost_perronSignCS_le(_psPS), candidatesCS (lambdaOrderC/perronExtC on
  signMatrixS), **val_candidatesCS** (= candidatesS), **cost_candidatesCS_le** (≤ 10^16 Z^32, any
  Z ≥ n+size(maxAbs B')+3). OracleS got `sigBq_le_of` (generic closed bound, reused).
  NEXT: WildS.lean: maxD, cParamS, runOneS/runSeedS/decidePWS d B', sound + complete; then WildCostS.lean.
- DONE `SkewFinal/WildS.lean` (builds): maxD/le_maxD, cParamS, accelRunS, runOneS, runSeedS, **decidePWS d B'**,
  **decidePWS_sound** (no hyps, certStageCS_sound), runOneS_complete, **decidePWS_complete** (IsSymz d B', B'
  connected, mutateSeq ks B0 = relabel π B', B0 upper/conn/wild + sd; select_stageS + accel_cert_stageS +
  exists_oracleS).
- DONE `SkewFinal/WildCostS.lean` (builds): one_le_VS, cRunS, cost_runOneS_le, cSeedS, cost_runSeedS_le,
  cost_decidePWS_le' (SELECT + seed), cRunS_le (≤ 3·10^65 Z^110), cSeedS_le (≤ 4·10^66 Z^113),
  **cost_decidePWS_le** (IsSymz d B' ⇒ ≤ 10^67 Z^113, any Z ≥ n+size β+size D+3). Status message 2 sent.
  NEXT: WildPsdS.lean (isWild_of_not_psdS), CompS.lean (components), FinalS.lean.
