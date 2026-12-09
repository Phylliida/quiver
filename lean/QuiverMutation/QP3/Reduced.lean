import QuiverMutation.QP.DWZ
import QuiverMutation.QP.Casals

/-!
# DWZ I, Proposition 4.15 (first part): when is the reduced part 2-acyclic?

DWZ Prop. 4.15 characterizes 2-acyclicity of the reduced part `(A_red, S_red)` of a QP by the non-vanishing of a
determinant `D(S)` attached to a maximal collection of 2-cycles. The literal "if" direction is false (see
`QP3/Prop415Counter.lean`); the correct content, proved here, is the rank form:

* `reduced_twoAcyclic_iff`: for an (ungraded) QP `(A, S)` with splitting `(A, S) ≅ (A_triv, S_triv) ⊕ (A_red, S_red)`
  (DWZ Thm 4.6), `A_red` is 2-acyclic iff for all vertices `i ≠ j` the block `i → j` of the trivial arrow span
  `A_triv = ∂S⁽²⁾` (DWZ (4.6)) has dimension `min(#arrows i → j, #arrows j → i)`.

Ungraded QPs are graded QPs with grading group `Unit`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

/-- The number of arrows `i → j` (source `i`, target `j`). -/
def narr (Q : Quiv V) (i j : V) : ℕ := (univ.filter fun a => Q.tl a = i ∧ Q.hd a = j).card

omit [Fintype V] in
lemma card_gArrows {G : Type} (Q : Quiv V) (d : Q.Arr → G) (i j : V) :
    (gArrows Q d i j).card = narr Q i j := by
  rw [gArrows, Multiset.card_map]; rfl

omit [Fintype V] in
/-- A quiver without loops is 2-acyclic iff no two vertices are joined by arrows in both directions. -/
lemma twoAcyclic_iff_narr (Q : Quiv V) (hQ : Q.NoLoops) :
    Q.TwoAcyclic ↔ ∀ i j, i ≠ j → narr Q i j = 0 ∨ narr Q j i = 0 := by
  constructor
  · intro h i j _
    by_contra hne
    rw [not_or] at hne
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.1)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne.2)
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact h a b (by rw [ha.1, hb.2]) (by rw [ha.2, hb.1])
  · intro h a b h1 h2
    have hij : Q.tl a ≠ Q.hd a := fun e => hQ a e.symm
    rcases h (Q.tl a) (Q.hd a) hij with h0 | h0
    · have : a ∈ univ.filter fun a' => Q.tl a' = Q.tl a ∧ Q.hd a' = Q.hd a := by simp
      rw [narr, Finset.card_eq_zero] at h0
      rw [h0] at this; simp at this
    · have : b ∈ univ.filter fun b' => Q.tl b' = Q.hd a ∧ Q.hd b' = Q.tl a := by simp [h1, h2]
      rw [narr, Finset.card_eq_zero] at h0
      rw [h0] at this; simp at this

lemma count_unit_eq_card (s : Multiset Unit) : s.count 0 = Multiset.card s :=
  Multiset.count_eq_card.2 fun _ _ => rfl

/-- In an ungraded trivial QP there are as many arrows `i → j` as `j → i`. -/
lemma narr_trivial_symm {T : GQP V k Unit 0} (hT : T.IsTrivial) (i j : V) : narr T.Q i j = narr T.Q j i := by
  have h := card_trivial_block hT i j 0
  have e : ∀ x y : V, (univ.filter fun a => (T.Q.tl a, T.Q.hd a, T.d a) = (x, y, (0 : Unit))) =
      univ.filter fun a => T.Q.tl a = x ∧ T.Q.hd a = y := by
    intro x y; ext a; simp
  rw [sub_zero, e, e] at h
  exact h

/-- **DWZ Prop. 4.15, rank form** (corrected first part). Let `(A, S)` be a QP (ungraded) and
`(A, S) ≅ (A_triv, S_triv) ⊕ (A_red, S_red)` a splitting as in DWZ Thm 4.6 (trivial ⊕ reduced; it exists by
`GQP.splitting_theorem`). Then the reduced part is 2-acyclic iff for all vertices `i ≠ j` the block `e_j A_triv e_i`
(arrows `i → j`) of the trivial arrow span `A_triv = ∂S⁽²⁾` has dimension `min(#(i → j), #(j → i))`. -/
theorem reduced_twoAcyclic_iff (P : GQP V k Unit 0) {Pt Pr : GQP V k Unit 0} (hPt : Pt.IsTrivial)
    (hPr : Pr.IsReduced) (e : GRightEquiv P (Pt.sum Pr)) :
    Pr.Q.TwoAcyclic ↔ ∀ i j, i ≠ j →
      Module.finrank k ((trivSpan P.S).map (blkLin P.d i j 0)) = min (narr P.Q i j) (narr P.Q j i) := by
  have ht : ∀ i j, Module.finrank k ((trivSpan P.S).map (blkLin P.d i j 0)) = narr Pt.Q i j := by
    intro i j
    rw [← tdim_eq_finrank_trivSpan, tdim_eq_of_rightEquiv e, tdim_sum hPt hPr, count_unit_eq_card,
      card_gArrows]
  have hn : ∀ i j, narr P.Q i j = narr Pt.Q i j + narr Pr.Q i j := by
    intro i j
    rw [← card_gArrows P.Q P.d, gArrows_eq_of_rightEquiv e, gArrows_sum, Multiset.card_add, card_gArrows,
      card_gArrows]
  rw [twoAcyclic_iff_narr Pr.Q Pr.noLoops]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [ht, hn, hn, narr_trivial_symm hPt j i]
  omega

end QuiverMutation.QP
