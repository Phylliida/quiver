import QuiverMutation.Tang.QuiverReduction

namespace Tang
open QuiverMutation Matrix

section Gen
variable {α β : Type*}

/-- Scales: `1` on active, `2 p_f` on frozen. -/
def lamG (p : β → ℕ) : α ⊕ β → ℤ := fun x => match x with
  | Sum.inl _ => 1
  | Sum.inr f => 2 * (p f : ℤ)

variable [DecidableEq α] [DecidableEq β]
/-- The generic final matrix. -/
def M7G (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (p : β → ℕ) : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ :=
  attach (scale (lamG p) B) (fun f => 4 * (p f : ℤ) ^ 2)

def MutEquivFixG (B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ) : Prop :=
  ∃ (ks : List α) (π : Equiv.Perm α), gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'

structure RowHyp (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (Kst : ℕ) : Prop where
  skew : GIsSkew B
  even : ∀ x y, Even (B x y)
  act : ∀ x, ∃ y, B (Sum.inl x) (Sum.inl y) ≠ 0 ∧ |B (Sum.inl x) (Sum.inl y)| ≤ Kst
  fr : ∀ f, ∃ y, |B (Sum.inr f) (Sum.inl y)| = 2
end Gen

variable {K R : Type*} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
example (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d : R → K → ℤ) : M7 E p d = M7G (M6 E d) p := by
  unfold M7 M7G M6s Gw
  congr 1
  ext x y; rcases x with x | x <;> rcases y with y | y <;> rfl
example (B B' : Matrix (I6 K R) (I6 K R) ℤ) : MutEquivFix B B' ↔ MutEquivFixG B B' := by unfold MutEquivFix MutEquivFixG; rfl
end Tang
