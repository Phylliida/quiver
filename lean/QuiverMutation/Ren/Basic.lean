/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/Basic.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Shared statement definitions

These definitions reproduce the contract in `SmallPresentationStatements.lean`.
This module deliberately does not import that file or its unfinished theorems.
-/
@[expose] public section

set_option autoImplicit true

namespace Ren

namespace SmallPresentationStatements

abbrev SignedGenerator (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (SignedGenerator n)

structure FP (n m : ℕ) where
  relator : Fin m → Word n

namespace FP

variable {n m : ℕ}

def relSet (P : FP n m) : Set (FreeGroup (Fin n)) :=
  Set.range fun i ↦ FreeGroup.mk (P.relator i)

abbrev Group (P : FP n m) := PresentedGroup P.relSet

def wordProblem (P : FP n m) (w : Word n) : Prop :=
  PresentedGroup.mk P.relSet (FreeGroup.mk w) = 1

def presentsTrivial (P : FP n m) : Prop :=
  Subsingleton P.Group

def Effective (A : ℕ → FP n m) : Prop :=
  Computable₂ fun j i ↦ (A j).relator i

def IsAdianRabinFamily (A : ℕ → FP n m) : Prop :=
  Effective A ∧ ¬ ComputablePred fun j ↦ (A j).presentsTrivial

end FP

def IsUniversal (G : Type*) [Group G] : Prop :=
  ∀ (n m : ℕ) (Q : FP n m),
    ∃ f : Q.Group →* G, Function.Injective f

def HasDisplayedNormalGenerator {n m : ℕ} (P : FP n m) : Prop :=
  ∃ k : Fin n,
    Subgroup.normalClosure
      ({PresentedGroup.of (rels := P.relSet) k} : Set P.Group) = ⊤

end SmallPresentationStatements

end Ren
