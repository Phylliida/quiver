# COMPMA journal

## Goal
1. `computablePred_mutationAcyclic (n) : ComputablePred fun B : Mat n => IsSkew B ∧ MutationAcyclic B` (Mathlib ComputablePred, instance Primcodable (Mat N) from Tang/REMutEquiv.lean).
2. If feasible: ComputablePred for IsSkew p.1 ∧ MutationAcyclic p.1 ∧ MutEquiv p.1 p.2.
3. CompMA/SpecComp.lean (Mathlib only) + CompMA/CheckComp.lean.

## Current state
ALL THREE TARGETS DONE (2026-12-11). Build: `lake build QuiverMutation.CompMA.CheckComp QuiverMutation.CompMA.CheckAxioms`
(no warnings in CompMA; no sorry/axiom/native_decide). Axioms of every headline: [propext, Classical.choice, Quot.sound].
Files (lean/QuiverMutation/CompMA/): Prim.lean 303 (primrec building blocks + `primrec_check`), MA.lean 164
(`primrecPred_mutationAcyclic`, `computablePred_mutationAcyclic`, `mutationAcyclic_iff_maSearch`), ME.lean 190
(`primrecPred_mutEquiv_mutationAcyclic`, `computablePred_mutEquiv_mutationAcyclic`,
`mutationAcyclic_mutEquiv_iff_meSearch`), SpecComp.lean 105 (Mathlib-only: specMutationAcyclicPrimrec/Decidable,
specMutEquivAcyclicPrimrec/Decidable, specMutationClassDecidable), CheckComp.lean 79 (bridges + checks + #print axioms),
CheckAxioms.lean 15 (axioms of library-named theorems; instance check = Tang.instPrimcodableMat).
Proposed upstream (not done, not mine): DecideExp.lean docstring of decideMA'_iff says "same literature axioms as
decideMA_iff" — stale, it is axiom-free; optionally add CompMA/CheckComp to scripts/spec_gate.sh.

## Plan
Route: decideMA' (DecideExp.lean; axiom-free, checked). Work with Mathlib PrimrecPred (stronger), then
`PrimrecPred.computablePred`.
  IsSkew B ∧ MA B  ⟺  IsSkew B ∧ ∃ l ∈ wordsUpTo n (Rb s), ∃ B0 ∈ boxList n (Xb s), ∃ r ∈ boxList n (Xb s), ∃ σ,
                        (Certificate.mk B0 r σ).check (mutateSeq l B) = true,   s = matSize B (primrec, ≥ maxAbs B)
  Rb s = (2s+5)^(n*n)+1 (BFS iterations bound, needs length lemma for reach), Xb s = (n+s+2)^(5(n+3)^4)
  (certBound'_le, + monotonicity of certSearch in the box).
Pieces: PrimrecPred finite ∀/∃ over Fintype; int ≤/<; mulVec/dotProduct/cartan/reflMat/reflProd primrec;
rootDescent via Primrec.nat_iterate on Vec n ⊕ Bool; Certificate.check primrec per fixed σ.
Infra: CMatDichotomy/Search.lean (boxList, primrec_boxList, mem_boxList ↔ InBox), KDesc/BusyBeaver (wordsUpTo,
matSize), CMatDichotomy/COnly (primrec_matMul), Tang/IntPrimrec, Tang/REMutEquiv (primrec_mutateSeq).

## Log
- 2026-12-11: started; read COMMON.md.
- Prim.lean done (≈300 lines), all compile.
- MA.lean done; target 1 builds, axioms clean. Status sent to main.
- ME.lean done; target 2 builds, axioms clean.
- SpecComp/CheckComp/CheckAxioms done; full build OK; final report sent.
