import QuiverMutation.SmallCancel.Corridor.Split

/-!
# Face tokens (corridor layer, part 3)

`docs/collatz/BAND-BLUEPRINT.md`, §8. To count faces through van Kampen, folding, cutting and the converse van
Kampen lemma, every inner face carries a **token** (the index of the derivation entry it comes from):
`TokInv D m tok Fc` says that `tok` is constant on inner faces, distinct inner faces have distinct tokens, and the
reading of an inner face with token `i` satisfies `Fc i`. (Inner = not a ghost, not the outer face, not the face of
the exempt dart `m`.)
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*}

/-- Inner darts: not a ghost, not on the outer face, not on the face of `m`. -/
def Inner (D : Diag E A) (m z : E × Bool) : Prop :=
  ¬ ghost D.φ z ∧ ¬ D.φ.SameCycle D.o z ∧ ¬ D.φ.SameCycle m z

/-- The token invariant. -/
structure TokInv (D : Diag E A) (m : E × Bool) (tok : E × Bool → ℕ) (Fc : ℕ → List A → Prop) : Prop where
  const : ∀ z w, Inner D m z → D.φ.SameCycle z w → tok w = tok z
  face : ∀ z C, Cyc D.φ z C → Inner D m z → Fc (tok z) ((z :: C).map D.lab)
  inj : ∀ z z', Inner D m z → Inner D m z' → tok z = tok z' → D.φ.SameCycle z z'

theorem Inner.of_sameCycle {D : Diag E A} {m z w : E × Bool} (hz : Inner D m z) (h : D.φ.SameCycle z w) :
    Inner D m w :=
  ⟨fun hg => hz.1 ((ghost_comp (compSetoid_of_sameCycle h)).2 hg), fun h' => hz.2.1 (h'.trans h.symm),
    fun h' => hz.2.2 (h'.trans h.symm)⟩

open Classical in
/-- The tokens of the inner faces inside a set of darts. -/
noncomputable def tokSet (D : Diag E A) (m : E × Bool) (tok : E × Bool → ℕ) (S : E × Bool → Prop) : Finset ℕ :=
  (Finset.univ.filter fun z => Inner D m z ∧ S z).image tok

end SmallCancel.Diagram
