/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Embedding/PositiveHost/InputEmbedding.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Embedding.PositiveHost.InputRelators
public import QuiverMutation.Ren.UniversalGroup.Embedding.PositiveHost.ModelComparison

@[expose] public section

set_option autoImplicit true

namespace Ren

/-! The specified input map, independent of its later injectivity proof. -/

namespace UniversalGroup.Embedding.PositiveHost

/-- The concrete map from the prepared input, sending its generators to
`u₁ = b²cb⁻²` and `u₂ = b⁻¹cb`. -/
def baseInputHom (G : PreparedInput) (D : ValievDatum G)
    (hintersections : ValievIntersections G D) :
    G.presentation.Group →* (positiveBasePresentation D.toCodeWords).Group :=
  G.presentation.homOfRelators (baseInputValues D.toCodeWords)
    (base_input_relators G D hintersections)

@[simp]
theorem baseInputHom_generator (G : PreparedInput) (D : ValievDatum G)
    (hintersections : ValievIntersections G D) (i : Fin 2) :
    baseInputHom G D hintersections (generators G.presentation i) =
      baseInputValues D.toCodeWords i :=
  FP.homOfRelators_of _ _ _ _


namespace InputEmbedding
noncomputable section
variable (G : PreparedInput) (D : ValievDatum G) (hi : ValievIntersections G D)

theorem comp_model : (BaseModel.hom G D hi).comp (baseInputHom G D hi) =
    BaseModel.input G D hi := by
  apply PresentedGroup.ext
  intro i
  change BaseModel.hom G D hi (baseInputHom G D hi (generators G.presentation i)) = _
  rw [baseInputHom_generator]
  exact BaseModel.hom_input_word G D hi i

theorem injective : Function.Injective (baseInputHom G D hi) := by
  intro x y h
  apply BaseModel.input_injective G D hi
  have hh := congrArg (BaseModel.hom G D hi) h
  simpa only [← MonoidHom.comp_apply, comp_model] using hh

def embedding : GroupEmbedding G.presentation.Group
    (positiveBasePresentation D.toCodeWords).Group :=
  ⟨baseInputHom G D hi, injective G D hi⟩
end
end InputEmbedding

end UniversalGroup.Embedding.PositiveHost

end Ren
