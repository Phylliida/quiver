# RawO refactor notes (2026-11-29)

Goal: computable ACCEL-R defs take a spec-free `RawO n` (lin, quad) instead of `Oracle φ`.

## Plan
- `RawO n` structure in AccelImpl; `Oracle φ extends RawO n`; `CoeOut (Oracle φ) (RawO n)`.
- Defs taking `O` and using only lin/quad: binder `(O : RawO n)`, keeping argument order
  (explicit full signatures where a shared `variable (O : Oracle φ)` fixed the order).
- Lemmas needing specs keep `O : Oracle φ` (statements elaborate via coercion to `O.toRawO`).
- Spec-free cost lemmas take `O : RawO n`.
- `Exact.rawOracle`, `mkOracle_toRawO` (rfl), `RawO.neg`, `Oracle.neg_toRawO`.

## Progress
- started: surveyed 37 files referencing Oracle.
- AccelImpl: RawO + `Oracle extends RawO` + CoeOut done; normPosC/ltC/divKC/macroNewC/thickC take RawO.
- AccelReduce, AccelLoop: file variable switched to `(O : RawO n)`. Play: flagC, simP take RawO. Builds.
- Gotcha: `rcases h : (tposC O ...).val` with `O : Oracle φ` leaves the coercion postponed (target `RawO ?n`),
  so the generalization misses the goal term. Fix: write `O.toRawO` in such tactic terms.
- Note: `Affine.heightExpC` uses `Nat.find (exists_expOK O ..)`, whose existence proof needs `lin_spec`;
  so heightExpC (and the unfueled fastC/compRun/phase1/naiveFinish/affMacro) must keep `Oracle φ`.
- Macro: ExpOK (+ its Decidable instance), blockC, endC take RawO (explicit full signatures, recursive call of
  blockC now passes `A O S y`). MacroF: file variable switched to RawO (no lemmas there).
- Cost files: AccelCost, AccelCostF (cost_accelC_affF), Affine/CostF, Affine/CostPoly switched to RawO.
  Affine/Cost split into `section Raw` (cTp, cFl, cost_tposC_le', cost_flagC_le, cost_simP_le, cost_blockC_le,
  moved above cost_heightExpC_le) and an Oracle part (heightExpC/fastC/compRun/phase1/naiveFinish/affMacro).
- CorrectF: new `flagX_false_fired (O : RawO n)` (budget half of flagX_false); CostF uses it.
- Full `lake build QuiverMutation` succeeds at this point.
- accelV (AccelLoopProof) takes RawO (explicit signature, same order). Added Exact.rawOracle + mkOracle_toRawO (rfl),
  RawO.neg + Oracle.neg_toRawO (rfl; needs `omit hF in`, since AccelTransport has `include hF`).
- Verification plan: build the original sources in a scratch copy and diff pretty-printed statements.

## Final state (2026-11-29)
- `lake build QuiverMutation`: success (8576 jobs). No sorry/admit/native_decide/axiom in sources.
- `lake env lean Tests/Axioms.lean`: every line standard; final scan:
  "11561 QuiverMutation constants; axioms used by any of them: [propext, Classical.choice, Quot.sound]",
  "no line starts with `axiom` in the 253 files under QuiverMutation/".
- Mechanical statement check: built the pre-refactor sources in a scratch copy and diffed the pretty-printed
  types of all QuiverMutation constants. 77 theorems differ only by `O` ↦ `O.toRawO` (e.g. accelC_tr,
  accel_input_affineF_at, affMacroF_affSpecH_le, cert_stage, seed_run); select_stage is identical;
  59 decls differ only by the binder `{φ} (O : Oracle φ)` ↦ `(O : RawO n)` (the computable defs, and the
  spec-free lemmas: all cost lemmas of the RawO defs incl. cost_accelC_le, cost_accelC_affF,
  cost_affMacroF_le(_poly), plus divKC_mem, simBlock_cap, small_macroNewC, posV_bound, WB.flagC_le/tposC_le);
  Oracle.mk now takes `toRawO`. No other statement changed.
- Still on `Oracle φ` (need the spec): Affine.heightExpC (Nat.find over `exists_expOK`, which uses lin_spec),
  hence fastC, compRun, phase1, naiveFinish, affMacro, fastBound (the unfueled macro) and their cost lemmas.
  The fueled affMacroF chain is fully raw.
