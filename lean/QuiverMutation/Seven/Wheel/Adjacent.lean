import QuiverMutation.Seven.Wheel.Closing

namespace QuiverMutation.Seven.Wheel
open FiniteType
variable {n r d : ℕ} {B S : Mat n} {k : Fin n} {f : ℕ → Fin n}

namespace Before
variable (w : Before B S k f r)
include w
lemma old_edge (old : B (f 0) (f r) ≠ 0) : False := by
  have b := w.bound;have h := w.thin; have s := w.sk
  have u := w.first;have v := w.last
  have x := one_of_different_neighbors s h (w.cut.away 0 (by omega)) (w.cut.away 1 (by omega))
    (w.ij 0 1 (by omega) (by omega)).symm (w.inside 1 (by omega) (by omega)) (w.edge _ (by omega)) u.ne
  have y := one_of_different_neighbors s h (w.cut.away r (by omega)) (w.cut.away (r-1) (by omega))
    (w.ij (r-1) r (by omega) le_rfl) (w.inside _ (by omega) (by omega))
    (by have q := w.edge (r-1) (by omega);rw [show r-1+1=r by omega] at q; rw [s,neg_ne_zero];exact q) v.ne'
  obtain ⟨a,c⟩ := small_delta s h (w.cut.away r (by omega)) (w.cut.away 0 (by omega)) y x (.inr ⟨v,u⟩)
  have cur := w.cut.edge r (by omega);rw [w.cut.close] at cur
  have prev : B (f r) (f 0) ≠ 0 := by rw [s];exact neg_ne_zero.mpr old
  have ne := (w.ij 0 r (by omega) le_rfl).symm
  have qc := compMut_quasi s h.adm h.sym k
  have now : compMut S B k (f r) (f 0) ≠ 0 := by
    rw [←abs_ne_zero,qc.2.2 _ _ ne];exact abs_ne_zero.mpr cur
  have j := (sign_small c now (spoke_ne h.adm ne.symm prev)).2.2
  obtain ⟨l,t,_⟩ := sign_small a cur prev
  apply w.reject;rw [j,l,t];exact tight s h.adm (by omega) w.ij w.edge w.gap old

lemma absent (old : B (f 0) (f r) = 0) : False := by
  have b := w.bound;have h := w.thin;have s := w.sk
  have u := w.first;have v := w.last
  have x := w.cut.away 0 (by omega);have y := w.cut.away r (by omega)
  have z := w.ij 0 r (by omega) le_rfl
  have arc : Arc B k f r := by
    refine ⟨by omega,fun i l => w.cut.away i (by omega),w.ij,w.edge,?_,u.ne,v.ne',w.inside⟩
    intro i j l a;by_cases t : i ≠ 0 ∨ j ≠ r
    · exact w.gap _ _ l a t
    push Not at t;rw [t.1,t.2,old]
  have cv := h.adm.2.2 _ _ (arc.cycle s)
  change Odd (count S _) ↔ _ at cv
  unfold IsFwd IsBwd at cv
  rw [rim_count,rim_edges (0 < ·),rim_edges (· < 0),s k (f r),h.sym (f r) k] at cv
  have d : mutate k B (f r) (f 0) < 0 := by
    have pos : 0 < B (f 0) k := by rw [s];omega
    rw [mutate_isSkew s (f 0),mutate,if_neg (not_or_intro x y),old]
    simp [QuiverMutation.pos,max_eq_left pos.le,max_eq_left v.le,max_eq_right (neg_nonpos.mpr pos.le),
      max_eq_right (neg_nonpos.mpr v.le),mul_pos pos v]
  have cp := (comp_through s h.adm h.sym y x (.inr ⟨v,u⟩)).1
  rw [h.sym (f r) (f 0),show S (f 0) (f r) = 0 by rw [←abs_eq_zero,h.adm.2.1 _ _ z,old,abs_zero],zero_sub] at cp
  have e := ind_two (neg_ne_zero.mpr (mul_ne_zero (spoke_ne h.adm y v.ne') (spoke_ne h.adm x u.ne)))
    (neg_neg (S k (f r) * S k (f 0))).symm
  apply w.reject;rw [cp,Nat.odd_iff];rw [Nat.odd_iff] at cv
  simp only [d,d.not_gt,u,u.not_gt,neg_neg_of_pos v,not_lt.mpr (neg_nonpos.mpr v.le),
    and_true,and_false,false_or,true_and] at cv ⊢
  rw [←cv];omega
end Before

theorem Cut.short (a : Cut (mutate k B) (compMut S B k) k f d r) (sk : IsSkew B) (s : Thin B S) :
    r+2 ≤ d := by
  have l := a.lt
  by_contra h
  obtain rfl : d = r+1 := by omega
  have t : Before B S k f r := ⟨sk,s,a⟩
  by_cases b : B (f 0) (f r) = 0
  · exact t.absent b
  exact t.old_edge b
end QuiverMutation.Seven.Wheel
