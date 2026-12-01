/-
New file of the Ren backport (not in https://github.com/32805433/Small-Groups).

Additive counterpart of `QuiverMutation/Ren/Compat/Torsion.lean`: upstream Mathlib (≥ 2026-09) `IsAddTorsionFree`
says that commuting elements with equal nonzero multiples are equal, and the old meaning (`a ↦ n • a` injective)
is `HasUniqueDiv`. This file defines the new class as `Ren.IsAddTorsionFree` and `Ren.HasUniqueDiv` as this
Mathlib's `IsAddTorsionFree`, with the transfer lemmas the backported files use. Copied from Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Nov 2026, Apache 2.0) with minimal edits.
-/
module

public import QuiverMutation.Ren.Compat.Imports

@[expose] public section

namespace Ren

open Function

/-- An additive monoid is torsion-free if commuting elements with equal nonzero multiples are equal
(Mathlib ≥ 2026-09 meaning of `IsAddTorsionFree`). -/
class IsAddTorsionFree (M : Type*) [AddMonoid M] : Prop where
  eq_of_nsmul_eq_nsmul_of_addCommute ⦃n : ℕ⦄ (hn : n ≠ 0) ⦃a b : M⦄ (hab : AddCommute a b)
    (hn : n • a = n • b) : a = b

/-- An additive monoid has unique division if `a ↦ n • a` is injective for every `n ≠ 0` (Mathlib ≥ 2026-09
`HasUniqueDiv`; this is `IsAddTorsionFree` in the Mathlib of this repository). -/
abbrev HasUniqueDiv (M : Type*) [AddMonoid M] : Prop := _root_.IsAddTorsionFree M

/-- Copied from Mathlib: unique division implies torsion-freeness. -/
instance (priority := 100) instIsAddTorsionFreeOfHasUniqueDiv (M : Type*) [AddMonoid M]
    [_root_.IsAddTorsionFree M] : IsAddTorsionFree M where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hn _ _ _ hab :=
    _root_.IsAddTorsionFree.nsmul_right_injective hn hab

/-- Copied from Mathlib `Function.Injective.isAddTorsionFree` (renamed: a namespace `Ren.Function` would
shadow `open Function` in the `Ren`-wrapped files). -/
theorem isAddTorsionFree_of_injective {M N : Type*} [AddMonoid M] [AddMonoid N] [IsAddTorsionFree N]
    (f : M →+ N) (hf : Injective f) : IsAddTorsionFree M where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn x y h hxy :=
    hf <| IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn
      (by simpa [addCommute_iff_eq] using congrArg f h) (by simpa using congrArg f hxy)

/-- Copied from Mathlib `Mathlib/Algebra/Module/Torsion/Free.lean`. -/
theorem HasUniqueDiv.of_isTorsionFree (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] [IsCancelMulZero R] [CharZero R] : HasUniqueDiv M :=
  _root_.IsAddTorsionFree.of_isTorsionFree R M

/-- Copied from Mathlib (`Additive` of a torsion-free monoid, for the new classes). -/
instance instIsAddTorsionFreeAdditive {α : Type*} [Monoid α] [IsMulTorsionFree α] :
    IsAddTorsionFree (Additive α) where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b hab h :=
    Additive.toMul.injective <| IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (M := α) hn hab h

/-- Copied from Mathlib (`Multiplicative` of a torsion-free additive monoid, for the new classes). -/
instance instIsMulTorsionFreeMultiplicative {α : Type*} [AddMonoid α] [IsAddTorsionFree α] :
    IsMulTorsionFree (Multiplicative α) where
  eq_of_pow_eq_pow_of_commute n hn a b hab h :=
    Multiplicative.toAdd.injective <| IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (M := α) hn hab h

end Ren
