# Journal: milestone K3 (KDesc/Compute.lean)

- 2026-11-29: start K3. Plan: Compute.lean (defs from kit Part 3 minus AllEven/IsStrictSource; kdSourceV via Option.bind; specs: firstDesc_some/none, descend_spec, firstDesc_smul/descend_smul, kerCol_some/none, posKer_sound/complete, kdSource_eq_some, kdMem/kdDecide iff). Tests in separate module KDesc/ComputeTests.lean (#guard + IO timing). Check lean/Tests layout first.
- Compute.lean draft written; targeted build
- fix posKer_complete: ℤ annotations on a b, explicit if_neg/if_pos
- Compute.lean builds; check warnings; then write ComputeTests.lean (#guard + IO timing)
- writing KDesc/ComputeTests.lean
- tests pass: rank3 3ms, Markov 1ms, S4 8ms, T7 kdSource 1.7s, kdDecide 3.4s. Check build success/warnings + axioms
- DONE K3: Compute.lean 310 lines + ComputeTests.lean 69 lines; targeted builds OK; axioms standard.
