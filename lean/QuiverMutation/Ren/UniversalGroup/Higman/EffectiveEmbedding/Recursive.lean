/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Higman/EffectiveEmbedding/Recursive.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Higman.EffectiveEmbedding.Presentation
public import QuiverMutation.Ren.UniversalGroup.Computability.Enumerable

@[expose] public section

set_option autoImplicit true

namespace Ren

/-! Recursive enumerability is preserved by the explicit countable HNN embedding. -/
namespace UniversalGroup.EffectiveEmbeddingRecursive
noncomputable section
open EffectiveEmbeddingWords EffectiveEmbeddingPresentation

theorem relations_enumerable (R : RecursivePresentation ℕ) :
    REPred (fun w=>w∈relations R) := by
  have hs : REPred (fun p : RawWord × RawWord => p.2∈R.relators ∧ shiftWord p.2=p.1) :=
    RecursiveEnumerable.and
      (RecursiveEnumerable.comp R.enumerable Computable.snd)
      (Primrec.eq.comp (shiftWord_primrec.comp Primrec.snd) Primrec.fst).computablePred.to_re
  have ht : PrimrecPred (fun p : RawWord × ℕ => hnnWord p.2=p.1) :=
    Primrec.eq.comp (hnnWord_primrec.comp Primrec.snd) Primrec.fst
  exact RecursiveEnumerable.or (RecursiveEnumerable.exists_re hs)
    (RecursiveEnumerable.exists_of_primrec ht)

def presentation (R : RecursivePresentation ℕ) : RecursivePresentation ℕ :=
  ⟨relations R,relations_enumerable R⟩

def equiv (R : RecursivePresentation ℕ) : (presentation R).Group ≃* EffectiveEmbeddingHNN.Host R :=
  EffectiveEmbeddingPresentation.equiv R

def embedding (R : RecursivePresentation ℕ) : GroupEmbedding R.Group (presentation R).Group where
  hom := (equiv R).symm.toMonoidHom.comp (EffectiveEmbeddingHNN.embedding R)
  injective := (equiv R).symm.injective.comp (EffectiveEmbeddingHNN.embedding_injective R)

def generators (R : RecursivePresentation ℕ) : FreeGroup (Fin 2) →* (presentation R).Group :=
  (equiv R).symm.toMonoidHom.comp (EffectiveEmbeddingHNN.generators R)

theorem generators_surjective (R : RecursivePresentation ℕ) : Function.Surjective (generators R) :=
  (equiv R).symm.surjective.comp (EffectiveEmbeddingHNN.generators_surjective R)

end
end UniversalGroup.EffectiveEmbeddingRecursive

end Ren
