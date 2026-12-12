# DEDUP journal

## Goal
Hygiene pass, no new math, no headline statement changes.
1. Merge duplicates CKFin/ vs CKWild/ (and upstream) listed in CKA.md (keep most general / upstream; delete
   + redirect, or `@[deprecated] alias`).
2. Parametrize CertStage.CertFacts/cert_stage by threshold; recover old `cert_stage` with identical statement;
   make `cert_stage_E`/`least_cert_exp`/`cert_exp` short corollaries; move obsolete duplicated part of
   SpecBounds/CertStageE.lean to lean/old/SpecBounds/.
Acceptance: lake build CKFin/CKWild/CK/SpecBounds CheckAxioms + QuiverMutation.E2E.A_XN6 +
QuiverMutation.SkewFinal.CheckAxioms; axioms standard; `bash scripts/spec_gate.sh` PASS. Report lines removed.
Do NOT touch Spec/Spec.lean, CompMA/SpecComp.lean, CollatzCycle/.

## Current state
DONE 2026-12-11. Final build of 24 targets (21 leaf dependents of CKFin/CKWild incl. CK/CKFin/CKWild
CheckAxioms and Spec.Check, + SpecBounds.CheckAxioms, E2E.A_XN6, SkewFinal.CheckAxioms): 0 errors, 468 axiom
lines all standard. `bash scripts/spec_gate.sh`: PASS. Final line counts: CKFin 2546->2544, CKWild
1257->1142, CK 2043->2043, CertStage 1204->1279, CertStageE 498->216 (net -324).

## Plan
- Task 2 first (self-contained), then Task 1.

## Task 2 design
- CertStage.lean: `CertFactsT U hU ρ Rb (Thr : ℕ → Prop) lamP lamM Γ`; `CertFacts ... := CertFactsT ...
  (fun m => C^n ρ² < ρ^{2m})` (defeq, statement text unchanged). `cert_stage_gen` = old proof with
  `(Thr) (hThr : ∀ rp rm, rowP≠0 → rowM≠0 → ∀ m, Thr m → ∀ k, |λ₋k| < ρ^{2m}|λ₊k| ∧ ρ²|λ₊k| < ρ^{2m}|λ₋k|)`.
  `cert_stage` := cert_stage_gen + `sep_of_bounds` (scalar lemma) + rows_facts. New `one_le_cC`.
- CertStageE: `CertFactsE := CertFactsT ... (fun m => H^{3n} < ρ^{2m})`; `cert_stage_E` := cert_stage_gen +
  endpoint_ratio. cert_exp/least_cert_exp already short (unchanged). Old full file -> lean/old/SpecBounds/.
- Not in scope but noted: DecideWildCert.lean:448 `cert_stage` algorithmic copy (CertFactsAlg) — another copy.

## Task 1 plan (canonical home = CKFin; CKWild/Refl will import CKFin.Transport (+249..3211 lines closure))
Name clash rule: no deprecated aliases in CKFin/CKWild namespaces if a same-named lemma remains visible
(ambiguity with `open CKFin` in GIUp/*); redirect call sites instead.
- R: delete CKWild.reflEquiv_symm/trans/of_reflTrans -> CKFin.reflEquiv_symm/trans/of_reflTransGen;
  CKWild.reflEquiv_relabel_right (special) -> new CKFin.reflEquiv_relabel_self (Flip) (also used by
  CKFin.reflEquiv_relabel_left).
- M: move CKFin.mutEquiv_of_reflTransGen/of_reflEquiv (Atilde) + mutEquiv_relabel_left/right (Main) to Flip;
  CKWild.mutEquiv_relabel_right (special) -> CKFin.mutEquiv_relabel_self (new name, Flip);
  CKWild.isSkew_of_mutEquiv -> CKFin.isSkew_of_mutEquiv (Transport; use in exists_transport).
- C: CKWild.cartan_relabel, bil_relabel_comp, isPSD_cartan_relabel_iff move to CKFin/Transport (general);
  delete CKFin.cartan_relabel, bil_relabel_self, psd_relabel (Main) -> redirect.
- isSkew_relabel' -> upstream isSkew_relabel (SmallSeed).
- bil simple: CKWild.ck_bil_simple, CKFin.bil_simple_simple'', CKFin.bilss -> upstream bil_simple_simple_U
  (BraidCompanion; adds 189 lines to CKFin closure). CKFin.bil_simple_simple' (diag) -> same.
- isUnit_det_of_transport -> upstream det_isUnit_of_gram (companion_isUnitri _).
- gram_cartan_of_transport, isWgen_neg: move Frame -> Transport; use in CKWild.isTransport_frame/isTransport_neg.
- inLambda_refl_of_upper (CKWild headline) := one-liner from CKFin.inLambda_of_upper; delete lt_of_pos_upper.
- 11/12 (exists_transport vs calderoKeller_wild; CK gen vs CKWild.isConnected_of_transport /
  braidOrbit_theoremA_wild): evaluate after the above.

## Log
- 2026-12-11 start; read COMMON.md, CKA.md.
- Task 2 implemented: CertStage.lean (CertFactsT, one_le_cC, sep_of_bounds, cert_stage_gen, cert_stage
  instance); SpecBounds/CertStageE.lean 498 -> 216 lines (CertFactsE := CertFactsT, sep_of_ratio, short
  cert_stage_E). Original kept at lean/old/SpecBounds/CertStageE.lean. Both modules build, no warnings.
  Background build of SpecBounds.CheckAxioms + E2E.A_XN6 + SkewFinal.CheckAxioms -> /tmp/dedup_build1.log.
- Task 1, CKFin side done (snapshot of originals in /tmp/dedup_orig/): Flip gained reflEquiv_relabel_self,
  mutEquiv_of_reflTransGen/of_reflEquiv (from Atilde), mutEquiv_relabel_left/right (from Main),
  mutEquiv_relabel_self; Transport gained bil_relabel_comp, cartan_relabel, isPSD_cartan_relabel_iff,
  isSkew_of_mutEquiv (from CKWild/Main), gram_cartan_of_transport, isWgen_neg (from Frame); removed
  CKFin.cartan_relabel/bil_relabel_self/psd_relabel/isSkew_relabel'/isUnit_det_of_transport/
  bil_simple_simple''/bilss/bil_simple_simple' (-> upstream isSkew_relabel, det_isUnit_of_gram,
  bil_simple_simple_U; Frame/Graph/Finite import BraidCompanion). CK/ call sites of isSkew_relabel',
  isUnit_det_of_transport redirected. Building CKFin.CheckAxioms -> /tmp/dedup_build_ckfin.log.
- Task 2 acceptance: SpecBounds.CheckAxioms, E2E.A_XN6, SkewFinal.CheckAxioms build OK (all 48 axiom lines
  standard, incl. cert_stage_E/cert_exp/least_cert_exp).
- CKFin.CheckAxioms builds (7 headlines standard). CKWild side done: Refl imports CKFin.Transport;
  inLambda_refl_of_upper = one-liner of CKFin.inLambda_of_upper (lt_of_pos_upper deleted); deleted CKWild
  reflEquiv_symm/trans/relabel_right/of_reflTrans, bil_relabel_comp/cartan_relabel/isPSD iff/
  mutEquiv_relabel_right/isSkew_of_mutEquiv (Main), ck_bil_simple (Core; imports BraidCompanion);
  isTransport_neg uses CKFin.isWgen_neg; isTransport_frame uses CKFin.gram_cartan_of_transport.
  CK/Canon, CanonTau redirected. CKWild.CheckAxioms builds (7 standard).
- Building all 21 leaf dependents (165 dependents) -> /tmp/dedup_build_leaves.log.
- Items 11/12 analysed, left as is: (11) exists_transport / calderoKeller_wild / Core:209 are now one-line
  calls of isTransport_of_inLambda' + CKFin.inLambda_of_upper (resp. its o=1 case); exists_transport is
  stated for `relabel o Q'` on `Fin (m+1)`, using it would add relabel_one rewriting, no gain.
  (12) CK.isConnected_of_transport_gen needs `UpperLabelled X`, CKWild.isConnected_of_transport needs
  `IsWild B` instead: neither implies the other (CKA's "generalizes" is inaccurate). CK.braidOrbit_theoremA
  is built from CK.theoremA_transport (needs CK.Full ⊇ CKWild), so CKWild.braidOrbit_theoremA_wild (a CKWild
  headline) cannot be a corollary without an import cycle.
- Doc headers updated (CertStage, CKFin Flip/Transport) -> final rebuild needed after leaves build.
- Leaves build (21 leaf dependents incl. CK.CheckAxioms, Spec.Check) OK: 0 errors, 422 axiom lines standard.
- Final build after doc edits (leaves + SpecBounds/E2E.A_XN6/SkewFinal) -> /tmp/dedup_build_final.log; then
  spec_gate.
- Line counts: CKFin 2546->2540, CKWild 1257->1142, CK 2043->2043, CertStage 1204->1276,
  CertStageE 498->216 (net -331).
