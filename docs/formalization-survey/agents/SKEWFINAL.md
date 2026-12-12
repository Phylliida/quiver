# SKEWFINAL journal (M5: `mutationAcyclic_in_P_S`, skew-symmetrizable mutation-acyclicity in P)

## Goal
Computable `decidePolyS` (B alone if cheap, else (d,B)) with `mutationAcyclic_in_P_S : IsSymz d B →
(val = true ↔ MutationAcyclic B) ∧ cost ≤ (n + size(maxAbs B) + size(max d) + 3)^k`. Lean dir
`lean/QuiverMutation/SkewFinal/`. Pieces: (1) exact Oracle ψ_j (species grid functional), (2) normPosC start,
(3) wild-branch decider (candidatesS × j ≤ 2n × signs → accelVS → certStageCS), (4) UNIT branch + PSD/wild dispatch +
components/glue + final theorem. Status msgs after (1), (3), end.

## Current state (2026-12-11, DONE)
`lake build QuiverMutation.SkewFinal.CheckAxioms` builds; 19 `#print axioms`, all [propext, Classical.choice,
Quot.sound]; no sorry/native_decide/axiom/implemented_by. 10 files in `lean/QuiverMutation/SkewFinal/` (~2040 lines).
Headlines:
* `mutationAcyclic_in_P_S (hB : IsSymz d B)`: `(decidePolyS d B).val = true ↔ MutationAcyclic B` and
  cost ≤ (n + size(maxAbs B) + size(maxD d) + 3)^256; `_sharp`: ≤ 2·10^67·(…)^114.
* `mutationAcyclic_in_P_SB (hB : IsSymz d B)`: `decidePolySB B` reads B only (computes `symzAt` per component);
  cost ≤ (n + size(maxAbs B) + 3)^482; `_sharp`: ≤ 2·10^67·(n+s+3)^340.
Sanity `#eval` (scratch outside repo): B2 (d=(2,1)), cyclic A3 triangle, 3-Kronecker (wild branch, 6 s) → true.
No upstream edits; nothing retired.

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
- DONE `WildPsdS.lean` (**isWild_of_not_psdS**: IsSymz d Q, upper ⇒ ¬PSD(symz d Q) ⇒ IsWild Q; WildPSD sweep with
  U = companionS d Q), `CompS.lean` (sign-skew lemmas, heights, mutationAcyclic_iff_splitS, closed_closureS,
  isConnected_subM_closureS, decideConnCS(_iff), decideCompCS(_iff), cost_decideCompCS_le), `FinalS.lean`
  (decidePolyS, decidePolyS_iff, cost_decidePolyS_le ≤ 2·10^67 Z^114, **mutationAcyclic_in_P_S** (Z^256),
  mutationAcyclic_in_P_S_sharp), `CheckAxioms.lean` (14 checks, all [propext, Classical.choice, Quot.sound]).
  MAIN TARGET DONE (d-input version). NEXT (optional): B-alone version (computed symmetrizer per component).
- DONE `SymzOfS.lean` (builds): chainProd, wP/wM (BFS walk weights, Sel.walk), **symzAt B r** (computable
  symmetrizer from B alone), chain_identity, **symzAt_isSymz** (connected + ∃ symmetrizer ⇒ symzAt is one),
  symzAt_le (≤ max(1,β)^((n+1)²)), size_maxD_symzAt (≤ (n+1)²(s+1)+1).
  NEXT: FinalB.lean: decideConnB (tick cSymz, decideConnCS (symzAt ..)), decideCompB, decidePolySB,
  mutationAcyclic_in_P_SB (expected: 2·10^67 Y^340 / Y^482, Y = n+size(maxAbs B)+3).
- WIP `FinalB.lean` (B-alone): decideConnB/decideCompB/decidePolySB, iff + cost, cube_bound, final_arithB,
  cSymz_le, mutationAcyclic_in_P_SB (Y^482) / _sharp (2·10^67 Y^340). First build hung >10 min (a false nlinarith
  goal without Y ≥ 3 — fixed by cSymz_le); killed lean PID; re-elaborating with `lake env lean` to locate slow parts.
- DONE `FinalB.lean` (builds after fix): decideConnB, PDB, decideCompB(_iff), cost_decideCompB_le, decidePolySB,
  cube_bound, final_arithB, cSymz_le, cost_decidePolySB_le, **mutationAcyclic_in_P_SB**, _sharp. CheckAxioms extended
  (19 checks clean). Lint cleanup in CompS/FinalB/OracleS.
