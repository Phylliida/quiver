import QuiverMutation.Seven.Incident

/-! # Cycles at the pivot: turns and triangles -/
namespace QuiverMutation.Seven
open FiniteType
variable {n d : ℕ} {B S : Mat n} {k : Fin n} {f : ℕ → Fin n}

def Rule (S B : Mat n) {l} (w : Fin l → Fin n) : Prop :=
  Odd (count S w) ↔ (IsFwd B w ∨ IsBwd B w)

lemma ind_flip (x : ℤ) (h : x ≠ 0) : ind x + ind (-x) = 1 := by
  unfold ind;split_ifs <;> omega

lemma spoke_ne (a : Admissible S B) {i} (ne : i ≠ k) (h : B k i ≠ 0) : S k i ≠ 0 := by
  rw [←abs_ne_zero,a.2.1 k i ne.symm];exact abs_ne_zero.mpr h

namespace Arc
variable (ar : Arc (mutate k B) k f d) (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
include ar
lemma inc_left : B k (f 0) ≠ 0 := by simpa [mutate_apply_k_left] using ar.left
lemma inc_right : B k (f d) ≠ 0 := by simpa [mutate_apply_k_left] using ar.right
lemma inc_mid (i) (h : 0 < i) (l : i < d) : B k (f i) = 0 := by
  simpa only [mutate_apply_k_left,neg_eq_zero] using ar.mid i h l
include sk a sy

lemma common (i j) (lt : i < j) (le : j ≤ d) (apart : i ≠ 0 ∨ j ≠ d) :
    mutate k B (f i) (f j) = B (f i) (f j) ∧ compMut S B k (f i) (f j) = S (f i) (f j) := by
  apply flat sk a sy (ar.off i (by omega)) (ar.off j le)
  rcases apart with l|l
  · have := ar.inc_mid i (by omega) (by omega);omega
  · have := ar.inc_mid j (by omega) (by omega);omega

lemma turn (same : B k (f 0) < 0 ∧ B k (f d) < 0 ∨ 0 < B k (f 0) ∧ 0 < B k (f d)) :
    Rule (compMut S B k) (mutate k B) (rim k f d) := by
  have z (i j) (lt : i < j) (le : j ≤ d) :
      mutate k B (f i) (f j) = B (f i) (f j) ∧ compMut S B k (f i) (f j) = S (f i) (f j) := by
    by_cases h : i ≠ 0 ∨ j ≠ d
    · exact ar.common sk a sy i j lt le h
    push Not at h; rw [h.1,h.2];exact flat sk a sy (ar.off 0 (by omega)) (ar.off d le_rfl) (by omega)
  have old : Arc B k f d := by
    refine ⟨ar.len,ar.off,ar.inj,?_,?_,ar.inc_left,ar.inc_right,ar.inc_mid⟩
    · intro i hi;rw [←(z i (i+1) (by omega) hi).1];exact ar.edge i hi
    · intro i j l h;rw [←(z i j (by omega) h).1];exact ar.chord i j l h
  have diff (M : Mat n) (ms : IsSkew M)
      (side : M k (f 0) < 0 ∧ M k (f d) < 0 ∨ 0 < M k (f 0) ∧ 0 < M k (f d)) :
      ¬(IsFwd M (rim k f d) ∨ IsBwd M (rim k f d)) := by
    unfold IsFwd IsBwd
    rw [rim_edges (0 < ·),rim_edges (· < 0), ms k (f d)];rintro (u|u) <;> omega
  have no : ¬Odd (count S (rim k f d)) := mt (a.2.2 _ _ (old.cycle sk)).mp (diff _ sk same)
  have sum : edgeSum (compMut S B k) f d = edgeSum S f d :=
    Finset.sum_congr rfl fun i hi => by rw [(z i (i+1) (by omega) (Finset.mem_range.mp hi)).2]
  refine iff_of_false ?_ (diff _ (mutate_isSkew sk) (by simp only [mutate_apply_k_left];omega))
  rw [rim_count,sy (f d) k,Nat.odd_iff] at no
  rw [rim_count,sum,compMut_symm sy k (f d),comp_spoke sk a (ar.off 0 (by omega)),
    comp_spoke sk a (ar.off d le_rfl),Nat.odd_iff]
  have x := ind_flip _ (spoke_ne a (ar.off 0 (by omega)) ar.inc_left)
  have y := ind_flip _ (spoke_ne a (ar.off d le_rfl) ar.inc_right)
  split_ifs <;> omega

omit ar in
lemma through_triangle (w : Arc (mutate k B) k f 1)
    (opp : B k (f 0) < 0 ∧ B k (f 1) > 0 ∨ B k (f 0) > 0 ∧ B k (f 1) < 0) :
    Rule (compMut S B k) (mutate k B) (rim k f 1) := by

  let T := compMut S B k

  have cp := compMut_quasi sk a sy k
  have u : T k (f 0) ≠ 0 := by
    rw [←abs_ne_zero,cp.2.2 _ _ (w.off 0 (by decide)).symm];exact abs_ne_zero.mpr w.left
  have v : T k (f 1) ≠ 0 := by
    rw [←abs_ne_zero,cp.2.2 _ _ (w.off 1 le_rfl).symm];exact abs_ne_zero.mpr w.right
  have t : T (f 0) (f 1) ≠ 0 := by
    rw [←abs_ne_zero,cp.2.2 _ _ (w.inj 0 1 (by decide) le_rfl)];exact abs_ne_zero.mpr (w.edge 0 (by decide))
  have one : edgeSum T f 1 = ind (T (f 0) (f 1)) := by simp [edgeSum]
  unfold Rule IsFwd IsBwd
  rw [rim_count,one,compMut_symm sy k (f 1),signed_three _ _ _ u t v,
    rim_edges (0 < ·),rim_edges (· < 0),mutate_isSkew sk k (f 1)]
  unfold T; simp only [mutate_apply_k_left]
  rcases opp with g|g
  · rw [triangle_step sk a sy g.1 g.2];simp only [Nat.lt_one_iff,forall_eq,zero_add];omega
  · rw [mul_comm (compMut S B k k (f 0)),compMut_symm sy k (f 0) (f 1),triangle_step sk a sy g.2 g.1,
      mutate_isSkew sk (f 0) (f 1)]
    simp only [Nat.lt_one_iff,forall_eq,zero_add];omega
end Arc
end QuiverMutation.Seven
