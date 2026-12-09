# MISC agent journal

## Goal
C-matrix dichotomy (DECIDABILITY.md, "queued for Lean"; source FLAT-DECIDABILITY.md §Queue item 1:
"For klrSource: ¬(seed membership decidable ∧ C-matrices computably bounded)"). Prove in Lean, unconditional.
Lean dir: lean/QuiverMutation/CMatDichotomy/. Docs: docs/formalization-survey/misc/.

## Current state
- 2026-12-08: PLAN.md written (docs/formalization-survey/misc/PLAN.md), main messaged. Now formalizing.
- Files planned: CMatDichotomy/Search.lean (boxList primrec, computablePred_exists_mem, computablePred_exists_fintype,
  primrec relabel), CMatDichotomy/Dichotomy.lean (defs IsPrincipalSeed, IsPrincipalSeedUpTo, CMatBoundedBy,
  CMatBoundedUpTo; generic thm + instances), CMatDichotomy/CheckAxioms.lean.
- Library facts: Seeds.lean (Seed, seedOf, seedOf_B), KDesc/BusyBeaver (InBox, matSize, primrec_exists_fintype,
  template), Tang/REMutEquiv (instPrimcodableMat, primrec_mat_entry/of_entry, primrec_mutate(Seq)),
  KLR/Explicit/Datum klrSource_undecidable, NormRoute/KLRN klrSourceN_undecidable, NormRoute/InstancesN3
  klrSourceN3_undecidable, Ren/QuiverN ren_undecidable_quiver38.

## Plan
1. Explore library: Basic (mutate, mutateSeq, relabel), ReflClass MutEquiv, Tang mutEquiv_undecidable (Primcodable Mat?),
   KLR klrSource_undecidable, KDesc/BusyBeaver computablePred_within, principal-coefficient seeds (seedOf, FK, ClusterAlg).
2. Write misc/PLAN.md, message main.
3. Formalize.

## HANDOFF
(see Current state)

## Log
