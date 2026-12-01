# E2E LinN journal

## 2026-11-30 session 1
- Task: end-to-end Lean statement for mutation-acyclicity with LinN n^5 descent.
- Step 1 survey: reading DecideFinal, DecideWildRoot, AccelPoly, AccelCaps, LinN/FinalN, EveryRun.
- Survey notes: decidePW_complete (DecideWild.lean) = select_stage -> cert_stage_alg (DecideWildCert.lean:452)
  -> exact oracle -> runOne_complete + certStageC_complete. cert_stage_alg internals: rows_facts, psiF_phiU,
  exists_good_grid, Caps.caps_closed, Accel.caps_height (H = eta*sqrt u*g*Bn), gstar (w0 chamber), then
  accel_input_affineF_at; CertFactsAlg proved from hpi only (chamber_order + gset_core + lamP dominance).
- Soundness of decidePW is certificate-only (certStageC_sound -> Certificate.mutationAcyclic_of_check).
- LinN strategy depends on Gamma only via bil(cartan B), ev phi, hmin (bins). Plan: generic copy of the
  LinN step relation over (A, phi, hmin) on raw tuples; bridge at A = cartan B (defeq); transport along L with
  eta = 1 by using target functional eta • phiU. hmin_U := (sum_a |psi e_a|)/(n*BnC) is intrinsic.
- Acceptance: certStageC on the run's end state (reaching acyclic Gram alone is not a certificate).
- Blueprint written (docs/lean-ug/E2E-LINN-BLUEPRINT.md). Committing blueprint+journal, then messaging main.
- Step 3 start: writing E2E/Strategy.lean (generic GStep, bridge raw, lift).
- Coordinator: (A) is final target; design GStep for deterministic implementations (step-function interface); message main with exact names/types when stable. A_* files belong to another agent.
- Strategy.lean compiles (generic GStep, bridge, gstep_lift, gtrace interface). Sent names/types to main. Next: Transport.lean.
- Transport.lean compiles (gstep_tr_iff, gcounted_tr_iff). Committing. Next: Wild.lean core (copy of cert_stage_alg with LinN).
- Writing Wild.lean via script (segments copied from cert_stage_alg).
- Wild.lean compiles (wild_core, WildRunFacts; maxHeartbeats 1.6M for the one big proof). Next: Decide.lean.
- Decide.lean written (YesN, yesN_iff, wild_every_run, le_NN, certStage_of_facts, rhoU_eq). Compiling.
- (B) complete: all E2E files build, axioms OK (part 5), strict closure OK. Blueprint status updated. Committing.
