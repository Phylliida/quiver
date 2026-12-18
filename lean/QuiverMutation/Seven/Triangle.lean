import QuiverMutation.Seven.TwoSpokes

/-! # Three-vertex rims

If a triangle off the pivot has a missing spoke and the edge across the
other two spokes did not exist, insert the pivot to recover the old square.
Together with `triangle_survives` this dispatches the two-spoke case.
A straddling three-spoke triangle is impossible by `Thin.no_triple`. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n : ℕ} {B S : Mat n} {k x y z : Fin n}

lemma via_square (sk : IsSkew B) (t : Thin B S) (xk : x ≠ k) (yk : y ≠ k) (zk : z ≠ k)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (no : B k z = 0) (e : B z x ≠ 0) (f : B y z ≠ 0)
    (old : B x y = 0) (opp : EastWest B k x y) :
    Rule (compMut S B k) (mutate k B) ![z,x,y] := by
  have ew := opp; unfold EastWest at ew
  have ex := flat sk t.adm t.sym zk xk (by omega)
  have ey := flat sk t.adm t.sym yk zk (by omega)
  let p : ℕ → Fin n := fun i => if i = 0 then x else if i = 1 then k else y
  have arc : Arc B z p 2 := by
    refine ⟨by decide,?_,?_,?_,?_,e,?_,?_⟩
    · intro i h; interval_cases i <;> first | exact zx.symm | exact zk.symm | exact zy.symm
    · intro i j u v;have l : i ≤ 1 := by omega
      interval_cases i <;> interval_cases j <;> first | omega | exact xk | exact xy | exact yk.symm
    · intro i h; interval_cases i
      · change B x k ≠ 0;rw [sk k x];omega
      · change B k y ≠ 0;omega
    · intro i j u v;have g : i = 0 := by omega
      have h : j = 2 := by omega
      rw [g,h];exact old
    · change B z y ≠ 0;rw [sk y z];exact neg_ne_zero.mpr f
    · intro i l h;obtain rfl : i = 1 := by omega
      change B z k = 0;rw [sk k z,no,neg_zero]
  have orient : (IsFwd B (rim z p 2) ∨ IsBwd B (rim z p 2)) ↔ triFace (mutate k B) z x y := by
    have eq : mutate k B x y = pos (B x k)*pos (B k y)-pos (-B x k)*pos (-B k y) := by
      rw [mutate,if_neg (not_or_intro xk yk),old,zero_add]
    unfold triFace IsFwd IsBwd
    rw [rim_edges (0 < ·),rim_edges (· < 0),ex.1,ey.1,eq]
    have steps (R : ℤ → Prop) : (∀ i, i < 2 → R (B (p i) (p (i+1)))) ↔ R (B x k) ∧ R (B k y) := by
      refine ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩,?_⟩
      intro h i hi;interval_cases i;exact h.1;exact h.2
    rw [steps (0 < ·),steps (· < 0)]
    change (0 < B z x ∧ (0 < B x k ∧ 0 < B k y) ∧ 0 < B y z ∨
      B z x < 0 ∧ (B x k < 0 ∧ B k y < 0) ∧ B y z < 0) ↔ _
    have r := sk k x
    rcases ew with g|g
    · have u : 0 < B x k := by omega
      have v := mul_pos u g.2
      simp [pos,max_eq_left u.le,max_eq_left g.2.le,max_eq_right (neg_nonpos.mpr u.le),
        max_eq_right (neg_nonpos.mpr g.2.le),u,g.2,v,u.not_gt,v.not_gt]
    · have u : B x k < 0 := by omega
      have v := mul_pos_of_neg_of_neg u g.2
      simp [pos,max_eq_right u.le,max_eq_right g.2.le,max_eq_left (neg_pos.mpr u).le,
        max_eq_left (neg_pos.mpr g.2).le,u,g.2,u.not_gt,v,v.not_gt]
  have nz := spoke_ne t.adm xk (show B k x ≠ 0 from by omega)
  have ny := spoke_ne t.adm yk (show B k y ≠ 0 from by omega)
  have cp := (comp_through sk t.adm t.sym xk yk opp).1
  have a0 : S x y = 0 := by rw [←abs_eq_zero,t.adm.2.1 x y xy,old,abs_zero]
  rw [a0,zero_sub] at cp
  have m := ind_two (neg_ne_zero.mpr (mul_ne_zero nz ny)) (neg_neg (S k x*S k y)).symm
  have q : Odd (count S (rim z p 2)) ↔ _ := t.adm.2.2 _ _ (arc.cycle sk)
  rw [tri_rule,ex.2,ey.2,cp,← orient,← q,rim_count]
  have sum : edgeSum S p 2 = ind (S x k) + ind (S k y) := by
    simp [edgeSum,Finset.sum_range_succ,p]
  rw [sum,t.sym x k,Nat.odd_iff,Nat.odd_iff,show p 0 = x from rfl,show p 2 = y from rfl];omega

theorem triangle_missing (sk : IsSkew B) (t : Thin B S) (cy : IsChordlessCycle (mutate k B) ![z,x,y])
    (xk : x ≠ k) (yk : y ≠ k) (zk : z ≠ k) (no : B k z = 0) (opp : EastWest B k x y) :
    Rule (compMut S B k) (mutate k B) ![z,x,y] := by
  have xy : x ≠ y := cy.inj.ne (by decide : (1:Fin 3) ≠ 2)
  have zx : z ≠ x := cy.inj.ne (by decide : (0:Fin 3) ≠ 1)
  have zy : z ≠ y := cy.inj.ne (by decide : (0:Fin 3) ≠ 2)
  have e : B z x ≠ 0 := by rw [←(flat sk t.adm t.sym zk xk (by omega)).1];exact cy.adj 0
  have f : B y z ≠ 0 := by rw [←(flat sk t.adm t.sym yk zk (by omega)).1];exact cy.adj 2
  by_cases old : B x y = 0
  · exact via_square sk t xk yk zk xy zx zy no e f old opp
  exact triangle_survives sk t xk yk zk xy zx zy no e f (cy.adj 1) old opp
end QuiverMutation.Seven
