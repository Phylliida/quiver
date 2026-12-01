/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/AdianRabin/Machine/TM1BinaryAdapter.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Computability.Machine.TM1BinaryAdapter
public import QuiverMutation.Ren.AdianRabin.Computability

/-! Computability of binary input encoding, extending the shared machine adapter. -/

@[expose] public section

set_option autoImplicit true

namespace Ren

variable {Γ : Type*} [Inhabited Γ]

namespace UniversalGroup.TM1BinaryAdapter

theorem encodeInput_computable [Primcodable Γ] [Finite Γ] (B : Code Γ) :
    Computable (encodeInput B) :=
  (list_flatMap_primrec_of_finite (fun a : Γ => (B.enc a).toList)).to_comp

end UniversalGroup.TM1BinaryAdapter

end Ren
