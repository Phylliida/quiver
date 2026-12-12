# COMPMA journal

## Goal
1. `computablePred_mutationAcyclic (n) : ComputablePred fun B : Mat n => IsSkew B ∧ MutationAcyclic B` (Mathlib ComputablePred, instance Primcodable (Mat N) from Tang/REMutEquiv.lean).
2. If feasible: ComputablePred for IsSkew p.1 ∧ MutationAcyclic p.1 ∧ MutEquiv p.1 p.2.
3. CompMA/SpecComp.lean (Mathlib only) + CompMA/CheckComp.lean.

## Current state
CompMA/Prim.lean compiles (lake env lean): finite quantifiers, int comparisons, matrix ops, rootDescent as
nat_iterate (rdStep on Vec n ⊕ Bool), isRealRootB, `primrec_check σ` (Certificate.check primrec for fixed σ).
TARGET 1 DONE: CompMA/MA.lean builds (`lake build QuiverMutation.CompMA.MA`): `CompMA.primrecPred_mutationAcyclic`,
`CompMA.computablePred_mutationAcyclic`; axioms [propext, Classical.choice, Quot.sound].
Bounds: words ≤ Rb n s = (2s+5)^{n²}+1, certificate entries ≤ Xb n s = (n+s+2)^{5(n+3)^4}, s = matSize B.
Next: target 2 (decideME), then SpecComp/CheckComp.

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
