/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Embedding/Universality.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Embedding.AttachingMaps
public import QuiverMutation.Ren.UniversalGroup.Embedding.ProtectedInput.Theorem
public import QuiverMutation.Ren.UniversalGroup.Coding.Valiev
public import QuiverMutation.Ren.UniversalGroup.Simulator.Intersections
public import QuiverMutation.Ren.UniversalGroup.Higman.Theorem

@[expose] public section

set_option autoImplicit true

namespace Ren

/-!
# Assembly of the thirteen-relator universal group

The protected preparation, faithful host, and five-equation factor swap
combine to embed any finite presentation in a two-generator presentation
with thirteen relators. Applying this to Higman's universal input proves
the unconditional universal-group theorem.
-/

namespace UniversalGroup.Embedding

/-- The presentations and embeddings used in the final composition. -/
structure Construction (Q : FP n m) where
  prepared : PreparedInput
  inputEmbedding : GroupEmbedding Q.Group prepared.presentation.Group
  datum : ValievDatum prepared
  hostEmbedding : GroupEmbedding prepared.presentation.Group
    (positiveBasePresentation datum.toCodeWords).Group
  factorSwap : FactorSwapData datum.toCodeWords

/-- Assemble the main construction from its explicitly isolated upstream steps. -/
theorem exists_construction (Q : FP n m) : Nonempty (Construction Q) := by
  obtain ⟨G, ⟨inputEmbedding⟩, hp⟩ := prepare_protected_input Q
  obtain ⟨D⟩ := exists_valievDatum G
  have hi := valiev_intersections G D
  let hostEmbedding := PositiveHost.InputEmbedding.embedding G D hi
  obtain ⟨data⟩ := positive_factorSwapData G D hi hp
  exact ⟨⟨G, inputEmbedding, D, hostEmbedding, data⟩⟩

namespace Construction

variable {Q : FP n m} (C : Construction Q)

def presentation : FP 2 13 := thirteenPresentation C.datum.toCodeWords

/-- Given the construction data, the input embeds in the literal
two-generator thirteen-relator presentation. -/
noncomputable def embedding : GroupEmbedding Q.Group C.presentation.Group :=
  (C.inputEmbedding.trans C.hostEmbedding).trans
    (factorSwapEmbedding C.datum.toCodeWords C.factorSwap)

theorem universal (hQ : IsUniversal Q.Group) : IsUniversal C.presentation.Group :=
  hQ.of_embedding C.embedding

end Construction

/-- Choose one finitely presented universal input before constructing the host;
the final presentation consequently works for every finite presentation. -/
theorem exists_universal_datum :
    ∃ D : CodeWords, IsUniversal (thirteenPresentation D).Group := by
  obtain ⟨n, m, Q, hQ⟩ := exists_finitely_presented_universal_group
  obtain ⟨C⟩ := exists_construction Q
  exact ⟨C.datum.toCodeWords, C.universal hQ⟩

end UniversalGroup.Embedding

end Ren
