import Mathlib

namespace WPProbe
abbrev Word (k : ℕ) := List (Fin k × Bool)
def IsTrivial {k : ℕ} (rels : List (Word k)) (w : Word k) : Prop :=
  FreeGroup.mk w ∈ Subgroup.normalClosure {g | ∃ r ∈ rels, FreeGroup.mk r = g}

def relSet {k : ℕ} (rels : List (Word k)) : Set (FreeGroup (Fin k)) := {g | ∃ r ∈ rels, FreeGroup.mk r = g}

theorem isTrivial_iff {k : ℕ} (rels : List (Word k)) (w : Word k) :
    IsTrivial rels w ↔ PresentedGroup.mk (relSet rels) (FreeGroup.mk w) = 1 := by
  unfold IsTrivial PresentedGroup.mk
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; rfl

#check @PresentedGroup.mk_eq_one_iff
#check @Int.units_eq_one_or
#check @Subgroup.coe_equivMapOfInjective_apply
#check @List.isChain_cons_cons
#check @Turing.TM0.Stmt.move
#check @Function.update
example : Primcodable Nat.Partrec.Code := inferInstance
end WPProbe
