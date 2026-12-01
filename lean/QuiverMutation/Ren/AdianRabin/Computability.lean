/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/AdianRabin/Computability.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

/-
Ported from `GroupUndecidability/Computability.lean` in 32805433/Adian-Rabin,
commit fb4a401e8fbdba36e7b35c11fde2baa15592e185.
Port: Rewrite local import prefix; Convert to module/public-import/exposed-public-section format.
See `provenance/AdianRabin.json` for original and local source hashes.
-/

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.AdianRabin.Presentation
public import Mathlib.Computability.Reduce

@[expose] public section

set_option autoImplicit true

namespace Ren

namespace UniversalGroup

/-- A letterwise map from a finite alphabet is primitive recursive. -/
theorem list_map_primrec_of_finite
    {α β : Type*} [Primcodable α] [Primcodable β] [Finite α] (f : α → β) :
    Primrec (List.map f) :=
  Primrec.list_map Primrec.id ((Primrec.dom_finite f).comp₂ Primrec₂.right)

/-- Substituting a fixed word for each letter of a finite alphabet is primitive recursive. -/
theorem list_flatMap_primrec_of_finite
    {α β : Type*} [Primcodable α] [Primcodable β] [Finite α] (f : α → List β) :
    Primrec (List.flatMap f) :=
  Primrec.list_flatten.comp (list_map_primrec_of_finite f)

/-- Undecidability transfers forward along a computable many-one reduction. -/
theorem not_computablePred_of_manyOneReducible
    {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop}
    (hp : ¬ ComputablePred p) (hred : p ≤₀ q) :
    ¬ ComputablePred q := by
  intro hq
  exact hp (ComputablePred.computable_of_manyOneReducible hred hq)

end UniversalGroup

end Ren
