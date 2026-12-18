import QuiverMutation.Seven.Patterns

/-! # Local negative certificates

No enumeration of a mutation class is needed. Reduction is only used
on a handful of entries of the stated small matrices after an explicit word. -/
namespace QuiverMutation.Seven.Patterns
variable {n : ℕ}

structure Cert (n : ℕ) where
  word : List (Fin n)
  x : Fin n
  y : Fin n
  z : Fin n
  i : Fin n
  j : Fin n
  extra : Option (Fin n)

def valid (Q : Mat n) (w : Cert n) : Prop :=
  let A := mutateSeq w.word Q
  (0 < A w.x w.y ∧ 0 < A w.y w.z ∧ 0 < A w.x w.z) ∧
    match w.extra with
    | none => 1 < |A w.i w.j|
    | some k => (0 < A w.i w.j ∧ 0 < A w.j k ∧ 0 < A w.i k) ∧
      ((w.i ≠ w.x ∧ w.i ≠ w.y ∧ w.i ≠ w.z) ∨ (w.x ≠ w.i ∧ w.x ≠ w.j ∧ w.x ≠ k))

instance (Q : Mat n) (w : Cert n) : Decidable (valid Q w) := by
  unfold valid; dsimp only; cases w.extra <;> infer_instance

theorem valid.outside {Q : Mat n} {w : Cert n} (v : valid Q w) (sq : IsSkew Q) : Outside Q := by
  apply Outside.pull (B' := mutateSeq w.word Q) _ w.word rfl
  have sk := mutateSeq_isSkew w.word sq
  unfold valid at v;dsimp only at v
  cases e : w.extra with
  | none => rw [e] at v;exact outside_double_triangle sk v.1 v.2
  | some k => rw [e] at v;exact split_triangles sk v.1 v.2.1 v.2.2

lemma twin_bad : Outside twin := by
  exact valid.outside (w := ⟨[2,0,1],2,3,0,4,3,some 1⟩) (by decide +kernel) (by decide +kernel)
end QuiverMutation.Seven.Patterns
