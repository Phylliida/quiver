/-
New file of the Ren backport (not in https://github.com/32805433/Small-Groups).

Mathlib changed the meaning of `IsMulTorsionFree` (deprecation date 2026-09-29): in the Mathlib used upstream
(v4.35.0) it says that commuting elements with equal nonzero powers are equal (for groups: no nontrivial
torsion), and the old meaning (`a ↦ a ^ n` injective) was renamed `HasUniqueRoots`. The Mathlib of this
repository only has the old class, under the old name `IsMulTorsionFree`. To keep the backported statements
unchanged, this file defines the new class as `Ren.IsMulTorsionFree` (which the backported files, all wrapped in
`namespace Ren`, resolve `IsMulTorsionFree` to) and `Ren.HasUniqueRoots` as this Mathlib's `IsMulTorsionFree`.
Definitions and proofs are copied from Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Nov 2026,
Apache 2.0: `Mathlib/Algebra/Group/Monoid.lean`, `Mathlib/Algebra/Group/Hom/Defs.lean`,
`Mathlib/GroupTheory/OrderOfElement.lean`) with minimal edits.
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Torsion

@[expose] public section

namespace Ren

open Function

/-- A monoid is torsion-free if commuting elements with equal nonzero powers are equal
(Mathlib ≥ 2026-09 meaning of `IsMulTorsionFree`). -/
@[mk_iff]
class IsMulTorsionFree (M : Type*) [Monoid M] : Prop where
  eq_of_pow_eq_pow_of_commute ⦃n : ℕ⦄ (hn : n ≠ 0) ⦃a b : M⦄ (hab : Commute a b)
    (hn : a ^ n = b ^ n) : a = b

/-- A monoid has unique roots if `a ↦ a ^ n` is injective for every `n ≠ 0` (Mathlib ≥ 2026-09
`HasUniqueRoots`; this is `IsMulTorsionFree` in the Mathlib of this repository). -/
abbrev HasUniqueRoots (M : Type*) [Monoid M] : Prop := _root_.IsMulTorsionFree M

/-- Copied from Mathlib: unique roots imply torsion-freeness. -/
instance (priority := 100) instIsMulTorsionFreeOfHasUniqueRoots (M : Type*) [Monoid M]
    [_root_.IsMulTorsionFree M] : IsMulTorsionFree M where
  eq_of_pow_eq_pow_of_commute _ hn _ _ _ hab := _root_.IsMulTorsionFree.pow_left_injective hn hab

/-- Copied from Mathlib `Function.Injective.isMulTorsionFree` (renamed: a namespace `Ren.Function` would
shadow `open Function` in the `Ren`-wrapped files). -/
theorem isMulTorsionFree_of_injective {M N : Type*} [Monoid M] [Monoid N] [IsMulTorsionFree N]
    (f : M →* N) (hf : Injective f) : IsMulTorsionFree M where
  eq_of_pow_eq_pow_of_commute n hn x y h hxy :=
    hf <| IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn
      (by simpa [commute_iff_eq] using congrArg f h) (by simpa using congrArg f hxy)

/-- Copied from Mathlib (the instance for products, for the new `IsMulTorsionFree`). -/
instance instIsMulTorsionFreeProd {M N : Type*} [Monoid M] [Monoid N] [IsMulTorsionFree M]
    [IsMulTorsionFree N] : IsMulTorsionFree (M × N) where
  eq_of_pow_eq_pow_of_commute n hn a b hab h := Prod.ext
    (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (congrArg Prod.fst hab)
      (by simpa using congrArg Prod.fst h))
    (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (congrArg Prod.snd hab)
      (by simpa using congrArg Prod.snd h))

/-- Copied from Mathlib (the instance for pi types, for the new `IsMulTorsionFree`). -/
instance instIsMulTorsionFreePi {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, IsMulTorsionFree (M i)] : IsMulTorsionFree (∀ i, M i) where
  eq_of_pow_eq_pow_of_commute n hn a b hab h := funext fun i ↦
    IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (congrFun hab i)
      (by simpa using congrFun h i)

/-- Copied from Mathlib (the instance for subgroups, for the new `IsMulTorsionFree`). -/
instance instIsMulTorsionFreeSubgroup {G : Type*} [Group G] [IsMulTorsionFree G] (H : Subgroup G) :
    IsMulTorsionFree H where
  eq_of_pow_eq_pow_of_commute n hn a b hab h := Subtype.ext
    (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (congrArg Subtype.val hab)
      (by simpa using congrArg Subtype.val h))

section Group

variable {G : Type*} [Group G]

/-- Copied from Mathlib. -/
theorem not_isOfFinOrder_of_isMulTorsionFree [IsMulTorsionFree G] {a : G} (ha : a ≠ 1) :
    ¬ IsOfFinOrder a := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, han⟩
  exact ha (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right a)
    (by rw [han, one_pow]))

/-- Copied from Mathlib. -/
theorem isMulTorsionFree_iff_not_isOfFinOrder :
    IsMulTorsionFree G ↔ ∀ ⦃a : G⦄, a ≠ 1 → ¬ IsOfFinOrder a where
  mp _ _ := not_isOfFinOrder_of_isMulTorsionFree
  mpr hG := by
    refine ⟨fun n hn a b (h : Commute a b) hab ↦ ?_⟩
    rw [← div_eq_one] at hab ⊢
    contrapose! hG
    refine ⟨a / b, hG, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, ?_⟩⟩
    -- port: `Commute.div_pow` is missing here
    rw [div_eq_mul_inv, h.inv_right.mul_pow, inv_pow, ← div_eq_mul_inv]
    exact hab

/-- Copied from Mathlib. -/
theorem IsMulTorsionFree.of_not_isOfFinOrder (hG : ∀ ⦃a : G⦄, a ≠ 1 → ¬ IsOfFinOrder a) :
    IsMulTorsionFree G :=
  isMulTorsionFree_iff_not_isOfFinOrder.2 hG

/-- Copied from Mathlib (`pow_eq_one_iff_left` for the new `IsMulTorsionFree`). -/
theorem pow_eq_one_iff_left {M : Type*} [Monoid M] [IsMulTorsionFree M] {a : M} {n : ℕ} (hn : n ≠ 0) :
    a ^ n = 1 ↔ a = 1 := by
  refine ⟨fun h ↦ IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (Commute.one_right a) ?_, ?_⟩
  · rw [h, one_pow]
  · rintro rfl; exact one_pow n

end Group

end Ren

/-- Copied from Mathlib (`Commute.eq_of_pow_eq_pow`, for the new `IsMulTorsionFree`, here `Ren.IsMulTorsionFree`);
root namespace since it is used through generalized field notation. -/
theorem Commute.eq_of_pow_eq_pow {M : Type*} [Monoid M] [Ren.IsMulTorsionFree M] {a b : M} (h : Commute a b)
    {n : ℕ} (hn : n ≠ 0) (hab : a ^ n = b ^ n) : a = b :=
  Ren.IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn h hab
