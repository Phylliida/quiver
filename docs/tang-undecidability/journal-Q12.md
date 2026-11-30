# Journal Q12 (Tang/InstanceIff.lean, Tang/Main.lean)

- 2026-11-29: start. Checking Membership.lean signatures (isTrivial_iff_refl, LT_mul_inv, LT_inv_mul).
- No name clashes between Membership and Computability. Writing InstanceIff.lean and Main.lean.
- InstanceIff builds. Writing Main.lean.
- Fix beta-redex in mutEquiv_reComplete (show). Rebuilding.
- Tang/Main builds. Running axioms + INTERFACE verbatim check (scratch-Q12/Axioms.lean).
- Axioms OK; comment appended. Final check: lake build Tang.Main + WordProblem.Main, grep sorry/axiom/admit/native_decide.
- DONE (2026-11-29). InstanceIff.lean (36 lines) and Tang/Main.lean (79 lines) build clean.
  `lake build QuiverMutation.Tang.Main QuiverMutation.WordProblem.Main` succeeds; no warnings from Tang/ or
  WordProblem/. grep for sorry|axiom|admit|native_decide over Tang/ and WordProblem/: no hits.
  All six INTERFACE theorems + isTrivial_iff_mutEquiv: [propext, Classical.choice, Quot.sound];
  INTERFACE statements restated verbatim in scratch-Q12/Axioms.lean and accepted.
  Deviation: tangN/tangB0/tangQuiver are noncomputable defs (accepted refinement; via nbRels/nbWord).
