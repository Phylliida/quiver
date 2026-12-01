/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/AdianRabin/Thue/Core.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Coding.Thue.Core
public import QuiverMutation.Ren.AdianRabin.Computability

/-! The fixed three rows used by the undecidable Thue specialization. -/

@[expose] public section

set_option autoImplicit true

namespace Ren

namespace UniversalGroup.Thue

def baseF (U₃ : List (Fin 2)) : Fin 3 → List (Fin 2) :=
  ![
    [(0 : Fin 2), 0, 1, 0, 1],
    [(0 : Fin 2), 0, 1, 1],
    U₃
  ]

def baseE (V₃ : List (Fin 2)) : Fin 3 → List (Fin 2) :=
  ![
    [(1 : Fin 2), 0, 0],
    [(1 : Fin 2), 0, 0],
    V₃
  ]

def baseSystem (U₃ V₃ : List (Fin 2)) : ThueSystem (Fin 2) :=
  Set.range fun i => (baseF U₃ i, baseE V₃ i)

end UniversalGroup.Thue

end Ren
