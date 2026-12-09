import Mathlib

/-!
# A table-tennis criterion for free groups

A variant of Mathlib's `FreeGroup.injective_lift_of_ping_pong` in which the generators only have to
act correctly on the union `W` of the ping-pong sets (not on their full complements).  This is the
form needed when the ambient set contains points outside all ping-pong sets that are not mapped
into them (e.g. the kernel coordinates of the five-vertex register `P₅`, `FinChecks/Register5.lean`).

Hypotheses: sets `P i` (attracting set of `a i`) and `N i` (attracting set of `(a i)⁻¹`), all pairwise
disjoint, `P i` nonempty; `a i` maps `W \ N i` into `P i` and `(a i)⁻¹` maps `W \ P i` into `N i`.
-/

namespace FinChecks

open Pointwise

section TableTennis

variable {ι G α : Type*} [Group G] [MulAction G α]

/-- Positive powers: `a ^ n` maps `W \ N` into `P` for `n ≥ 1`. -/
lemma tt_pos_pow (a : G) (W P N : Set α) (hPW : P ⊆ W) (hPN : Disjoint P N)
    (h : ∀ x ∈ W, x ∉ N → a • x ∈ P) (n : ℤ) (hn : 1 ≤ n) :
    ∀ x ∈ W, x ∉ N → a ^ n • x ∈ P := by
  induction n, hn using Int.le_induction with
  | base => intro x hx hxN; rw [zpow_one]; exact h x hx hxN
  | succ n _ ih =>
    intro x hx hxN
    rw [zpow_add_one, mul_smul]
    have hax := h x hx hxN
    exact ih _ (hPW hax) (Set.disjoint_left.mp hPN hax)

/-- Negative powers: `a ^ n` maps `W \ P` into `N` for `n ≤ -1`. -/
lemma tt_neg_pow (a : G) (W P N : Set α) (hNW : N ⊆ W) (hPN : Disjoint P N)
    (h : ∀ x ∈ W, x ∉ P → a⁻¹ • x ∈ N) (n : ℤ) (hn : n ≤ -1) :
    ∀ x ∈ W, x ∉ P → a ^ n • x ∈ N := by
  induction n, hn using Int.le_induction_down with
  | base => intro x hx hxP; rw [zpow_neg, zpow_one]; exact h x hx hxP
  | pred n _ ih =>
    intro x hx hxP
    rw [zpow_sub_one, mul_smul]
    have hax := h x hx hxP
    exact ih _ (hNW hax) (Set.disjoint_right.mp hPN hax)

/-- **Table-tennis lemma for free groups.** -/
theorem injective_lift_of_table_tennis [Nontrivial ι] (a : ι → G) (P N : ι → Set α)
    (hPne : ∀ i, (P i).Nonempty) (hPdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hNdisj : Pairwise fun i j => Disjoint (N i) (N j)) (hPN : ∀ i j, Disjoint (P i) (N j))
    (hP : ∀ i, ∀ x ∈ ⋃ j, (P j ∪ N j), x ∉ N i → a i • x ∈ P i)
    (hN : ∀ i, ∀ x ∈ ⋃ j, (P j ∪ N j), x ∉ P i → (a i)⁻¹ • x ∈ N i) :
    Function.Injective (FreeGroup.lift a) := by
  set W : Set α := ⋃ j, (P j ∪ N j) with hW
  have hPW : ∀ i, P i ⊆ W := fun i x hx => Set.mem_iUnion.mpr ⟨i, Or.inl hx⟩
  have hNW : ∀ i, N i ⊆ W := fun i x hx => Set.mem_iUnion.mpr ⟨i, Or.inr hx⟩
  have : FreeGroup.lift a =
      (Monoid.CoprodI.lift fun i => FreeGroup.lift fun _ => a i).comp
        (@freeGroupEquivCoprodI ι).toMonoidHom := by
    ext i
    simp
  rw [this, MonoidHom.coe_comp]
  clear this
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  let H : ι → Type _ := fun _i => FreeGroup Unit
  let f : ∀ i, H i →* G := fun i => FreeGroup.lift fun _ => a i
  let X' : ι → Set α := fun i => P i ∪ N i
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ X'
  · exact fun i => Set.Nonempty.inl (hPne i)
  · intro i j hij
    simp only [X']
    apply Disjoint.union_left <;> apply Disjoint.union_right
    · exact hPdisj hij
    · exact hPN i j
    · exact (hPN j i).symm
    · exact hNdisj hij
  · rintro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hne1
    change FreeGroup.lift (fun _ => a i) (FreeGroup.of () ^ n) • X' j ⊆ X' i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    have hnne0 : n ≠ 0 := by
      rintro rfl
      apply hne1
      simp [H, FreeGroup.freeGroupUnitEquivInt]
    clear hne1
    rintro _ ⟨x, hx, rfl⟩
    have hxW : x ∈ W := Or.elim hx (fun h => hPW j h) (fun h => hNW j h)
    rcases (lt_or_gt_of_ne hnne0).symm with hlt | hgt
    · left
      refine tt_pos_pow (a i) W (P i) (N i) (hPW i) (hPN i i) (hP i) n hlt x hxW ?_
      rcases hx with hx | hx
      · exact Set.disjoint_left.mp (hPN j i) hx
      · exact Set.disjoint_right.mp (hNdisj hij) hx
    · right
      refine tt_neg_pow (a i) W (P i) (N i) (hNW i) (hPN i i) (hN i) n (by omega) x hxW ?_
      rcases hx with hx | hx
      · exact Set.disjoint_right.mp (hPdisj hij) hx
      · exact Set.disjoint_right.mp (hPN i j) hx
  · right
    inhabit ι
    use Inhabited.default
    simp only [H]
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0

end TableTennis

end FinChecks
