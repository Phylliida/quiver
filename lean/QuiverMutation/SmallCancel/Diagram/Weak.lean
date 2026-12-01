import QuiverMutation.SmallCancel.Diagram.Segments

/-!
# The weak Greendlinger statement (diagram layer, part 7)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §1. **`no_monogon`**: under the small cancellation hypotheses
`SCHyp`, there is no diagram whose outer face is a single dart. By induction on the number of live darts: a
cancelling pair is removed by `cancel_reduce`; otherwise the diagram is `Final` (no vertex of degree one, since
relators are cyclically reduced), every inner face has `≥ 7` corners (`corners_seven`), and `count_false` applies.
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*} {inv : A → A} {R : Set (List A)}

/-- No vertex of degree one: a spur would put `x⁻¹ x` into a relator. -/
theorem no_leaf (hR : SCHyp inv R) {D : Diag E A} (hI : Inv inv (· ∈ R) D D.o) (hO : Cyc D.φ D.o [])
    (d : E × Bool) (hd : ¬ ghost D.φ d) : (D.φ * rev : Perm (E × Bool)) d ≠ d := by
  intro h
  have h1 : D.φ (rev d) = d := h
  obtain ⟨W, hW⟩ := exists_cyc D.φ (rev d)
  have hrl : ¬ ghost D.φ (rev d) := fun g => hd ((ghost_iff_rev d).2 g)
  by_cases ho : D.φ.SameCycle D.o (rev d)
  · have : rev d = D.o := by
      have := (hO.sameCycle_iff).1 ho; simpa [eq_comm] using this
    have h2 := hO.apply_self
    rw [← this, h1] at h2
    exact rev_ne d h2.symm
  · have hr := hI.2.2 (rev d) W hW hrl ho ho
    cases W with
    | nil => rw [hW.apply_self] at h1; exact rev_ne d h1
    | cons w W' =>
      have hw : w = d := by rw [← hW.apply_head, h1]
      subst hw
      have := hR.red _ hr 0 (by simp)
      simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero] at this
      exact this (by rw [hI.2.1, hR.inv_inv])

/-- **The weak Greendlinger statement**: no diagram has a single dart as its outer face. -/
theorem no_monogon (hR : SCHyp inv R) :
    ∀ (n : ℕ) (D : Diag E A), live D.φ = n → Inv inv (· ∈ R) D D.o → Cyc D.φ D.o [] → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hI hO
    by_cases hred : ∀ a X Y, Cyc D.φ a X → Cyc D.φ (rev a) Y → ¬ D.φ.SameCycle a (rev a) →
        ¬ D.φ.SameCycle D.o a → ¬ D.φ.SameCycle D.o (rev a) → ¬ ghost D.φ a →
        Y.map D.lab ≠ rinv inv (X.map D.lab)
    · have hF : Final inv R D := ⟨hI, hO, no_leaf hR hI hO, hred⟩
      have hog : ¬ ghost D.φ D.o := fun g => rev_ne D.o (g.1.symm.trans hO.apply_self)
      exact count_false D.φ D.o hI.1 hog (no_leaf hR hI hO) fun d hd hdo => corners_seven hR hF hd hdo
    · push_neg at hred
      obtain ⟨a, X, Y, hX, hY, hne, hoa, hoa', hla, hc⟩ := hred
      have hXne : X ≠ [] := by
        rintro rfl
        have := hR.len _ (hI.2.2 a [] hX hla hoa hoa)
        simp at this
      obtain ⟨D', -, hI', hlive, hout⟩ := cancel_reduce hR.inv_inv hI hX hY hne hoa hoa' hla hc hXne
      obtain ⟨Ω', hΩ', hmap⟩ := hout [] hO
      have : Ω' = [] := List.map_eq_nil_iff.1 hmap
      subst this
      exact ih _ (hn ▸ hlive) D' rfl hI' hΩ'

end SmallCancel.Diagram
