import QuiverMutation.Seven.Turn

/-! # Long cycles through the pivot

Cut the new cycle at the pivot. If it is a through vertex, the old
cycle omits that vertex and joins the ends of the cut. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n d : ℕ} {B S : Mat n} {k : Fin n} {f : ℕ → Fin n}

lemma ind_two {a b c : ℤ} (hc : c ≠ 0) (z : a * b = -c) :
    (ind a + ind b) % 2 = ind c % 2 := by
  have ha : a ≠ 0 := fun e => by simp [e,hc] at z
  have hb : b ≠ 0 := fun e => by simp [e,hc] at z
  have t : 0 < a * b ↔ c < 0 := by rw [z];omega
  rw [Int.mul_pos_iff] at t;unfold ind; split_ifs <;> norm_num <;> omega

lemma shortcut_dir (sk : IsSkew B) {x y} (xk : x ≠ k) (yk : y ≠ k)
    (gap : mutate k B x y = 0)
    (opp : B k x < 0 ∧ 0 < B k y ∨ 0 < B k x ∧ B k y < 0) :
    (B k x < 0 ∧ 0 < B k y ∧ 0 < B y x) ∨ (0 < B k x ∧ B k y < 0 ∧ B y x < 0) := by
  rw [mutate,if_neg (not_or_intro xk yk),sk k x] at gap
  rw [sk x y]
  rcases opp with h|h
  · refine .inl ⟨h.1,h.2,?_⟩
    have m := mul_pos (neg_pos.mpr h.1) h.2
    simp [pos,max_eq_left (neg_pos.mpr h.1).le,max_eq_left h.2.le,max_eq_right h.1.le] at gap
    linarith
  · refine .inr ⟨h.1,h.2,?_⟩
    have m := mul_pos h.1 (neg_pos.mpr h.2)
    simp [pos,max_eq_right (neg_nonpos.mpr h.1.le),max_eq_left h.1.le,
      max_eq_left (neg_pos.mpr h.2).le] at gap
    linarith

namespace Arc
variable (ar : Arc (mutate k B) k f (d+1)) (sk : IsSkew B) (a : Admissible S B)
  (sy : ∀ i j, S i j = S j i) (len : 0 < d)
  (opp : B k (f 0) < 0 ∧ 0 < B k (f (d+1)) ∨ 0 < B k (f 0) ∧ B k (f (d+1)) < 0)
include ar sk a sy len

lemma spine (i) (l : i < d+1) :
    mutate k B (f i) (f (i+1)) = B (f i) (f (i+1)) ∧
    compMut S B k (f i) (f (i+1)) = S (f i) (f (i+1)) :=
  ar.common sk a sy i (i+1) (by omega) l (by omega)

include opp
lemma short_cycle : Arc B (f 0) (fun i => f (i+1)) d := by
  have side := shortcut_dir sk (ar.off 0 (by omega)) (ar.off (d+1) le_rfl)
    (ar.chord 0 (d+1) (by omega) le_rfl) opp
  refine ⟨len,fun i h => Ne.symm (ar.inj 0 _ (by omega) (by omega)),
    fun i j l h => ar.inj _ _ (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · intro i l;rw [←(ar.spine sk a sy len (i+1) (by omega)).1];exact ar.edge _ (by omega)
  · intro i j l h
    rw [←(ar.common sk a sy (i+1) (j+1) (by omega) (by omega) (by omega)).1]
    exact ar.chord _ _ (by omega) (by omega)
  · exact fun e => ar.edge 0 (by omega) ((ar.spine sk a sy len 0 (by omega)).1.trans e)
  · rw [sk];omega
  · intro i l h;rw [←(ar.common sk a sy 0 (i+1) (by omega) (by omega) (by omega)).1]
    exact ar.chord _ _ (by omega) (by omega)

lemma short_count : Odd (count (compMut S B k) (rim k f (d+1))) ↔
    Odd (count S (rim (f 0) (fun i => f (i+1)) d)) := by
  have old := ar.short_cycle sk a sy len opp
  obtain ⟨u,v⟩ := comp_through sk a sy (ar.off 0 (by omega)) (ar.off (d+1) le_rfl) opp
  have ne := ar.inj 0 (d+1) (by omega) le_rfl
  have z : compMut S B k (f 0) (f (d+1)) = 0 := by
    rw [←abs_eq_zero,(compMut_quasi sk a sy k).2.2 _ _ ne,ar.chord 0 (d+1) (by omega) le_rfl,abs_zero]
  rw [←sub_eq_zero.mp (u.symm.trans z),sy (f 0) (f (d+1))] at v
  have p := ind_two (a := compMut S B k k (f 0)) (b := compMut S B k k (f (d+1))) (c := S (f (d+1)) (f 0)) (by rw [sy];exact spoke_ne a ne.symm old.right) v
  have q : edgeSum (compMut S B k) f (d+1) = edgeSum S f (d+1) := by
    refine Finset.sum_congr rfl fun i h => ?_
    rw [(ar.spine sk a sy len i (Finset.mem_range.mp h)).2]
  rw [rim_count,rim_count,q,compMut_symm sy k (f (d+1)),Nat.odd_iff,Nat.odd_iff]
  unfold edgeSum; rw [Finset.sum_range_succ'];simp only [zero_add];omega

lemma short_oriented : (IsFwd (mutate k B) (rim k f (d+1)) ∨ IsBwd (mutate k B) (rim k f (d+1))) ↔
    IsFwd B (rim (f 0) (fun i => f (i+1)) d) ∨ IsBwd B (rim (f 0) (fun i => f (i+1)) d) := by
  have side := shortcut_dir sk (ar.off 0 (by omega)) (ar.off (d+1) le_rfl)
    (ar.chord 0 (d+1) (by omega) le_rfl) opp
  have seq (R : ℤ → Prop) :
      (∀ i, i < d+1 → R (mutate k B (f i) (f (i+1)))) ↔
        R (B (f 0) (f 1)) ∧ ∀ i, i < d → R (B (f (i+1)) (f (i+1+1))) := by
    constructor
    · intro h;refine ⟨?_,?_⟩
      · rw [←(ar.spine sk a sy len 0 (by omega)).1]; exact h _ (by omega)
      intro i l; rw [←(ar.spine sk a sy len (i+1) (by omega)).1]; exact h _ (by omega)
    · rintro ⟨u,v⟩ i l;rw [(ar.spine sk a sy len i l).1]
      cases i with
      | zero => exact u
      | succ i => exact v i (by omega)
  unfold IsFwd IsBwd
  rw [rim_edges (0 < ·),rim_edges (· < 0),rim_edges (0 < ·),rim_edges (· < 0),seq (0 < ·),seq (· < 0),
    mutate_apply_k_left,mutate_isSkew sk k (f (d+1)),mutate_apply_k_left]
  simp only [zero_add,neg_neg]
  rcases side with ⟨u,v,w⟩|⟨u,v,w⟩
  · simp only [neg_pos.mpr u,not_lt.mpr (neg_nonneg.mpr u.le),v,not_lt.mpr v.le,w,not_lt.mpr w.le]
    tauto
  · simp only [neg_neg_of_pos u,not_lt.mpr (neg_nonpos.mpr u.le),v,not_lt.mpr v.le,w,not_lt.mpr w.le]
    tauto
end Arc
end QuiverMutation.Seven
