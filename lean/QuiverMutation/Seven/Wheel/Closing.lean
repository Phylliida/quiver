import QuiverMutation.Seven.Wheel.Cut

namespace QuiverMutation.Seven.Wheel
open FiniteType
variable {n d r : ℕ} {B S M T : Mat n} {k : Fin n} {f : ℕ → Fin n}

def WithLast (M : Mat n) (f : ℕ → Fin n) (r : ℕ) :=
  ((∀ i < r, 0 < M (f i) (f (i+1))) ∧ 0 < M (f r) (f 0)) ∨
  ((∀ i < r, M (f i) (f (i+1)) < 0) ∧ M (f r) (f 0) < 0)

lemma Tour.close_bad (w : Tour M T k f (r+1)) :
    ¬ (Odd (edgeSum T f r + ind (T (f r) (f 0))) ↔ WithLast M f r) := by
  have z (P : ℤ → Prop) : (∀ i < r+1, P (M (f i) (f (i+1)))) ↔
      (∀ i < r, P (M (f i) (f (i+1)))) ∧ P (M (f r) (f 0)) := by
    constructor
    · exact fun h => ⟨fun i hi => h _ (by omega),by rw [← w.close]; exact h r (by omega)⟩
    · rintro ⟨a,b⟩ i l
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|rfl
      · exact a _ h
      · rwa [w.close]
  have h := w.bad
  unfold Flow edgeSum at h
  rwa [Finset.sum_range_succ,w.close,z (0 < ·),z (· < 0)] at h

lemma tight (sk : IsSkew B) (a : Admissible S B) (r2 : 2 ≤ r)
    (inj : ∀ i j, i < j → j ≤ r → f i ≠ f j)
    (adj : ∀ i, i < r → B (f i) (f (i+1)) ≠ 0)
    (z : ∀ i j, i+2 ≤ j → j ≤ r → (i ≠ 0 ∨ j ≠ r) → B (f i) (f j) = 0)
    (h : B (f 0) (f r) ≠ 0) : Odd (edgeSum S f r + ind (S (f r) (f 0))) ↔ WithLast B f r := by
  obtain ⟨m,rfl⟩ : ∃ m, r=m+1 := ⟨r-1,by omega⟩
  let g := fun i => f (i+1)
  have arc : Arc B (f 0) g m := by
    refine ⟨by omega,fun i l => Ne.symm (inj 0 (i+1) (by omega) (by omega)),?_,?_,?_,
      adj 0 (by omega),h,?_⟩
    · intro i j t l;exact inj (i+1) (j+1) (by omega) (by omega)
    · intro i l;exact adj (i+1) (by omega)
    · intro i j t l;exact z (i+1) (j+1) (by omega) (by omega) (by omega)
    · intro i t l;exact z 0 (i+1) (by omega) (by omega) (by omega)
  have j : Odd (count S (rim (f 0) g m)) ↔ _ := a.2.2 _ _ (arc.cycle sk)
  have steps (P : ℤ → Prop) : (∀ i < m+1, P (B (f i) (f (i+1)))) ↔
      P (B (f 0) (g 0)) ∧ ∀ i < m, P (B (g i) (g (i+1))) := by
    refine ⟨fun e => ⟨e 0 (by omega),fun i l => e (i+1) (by omega)⟩,?_⟩
    rintro ⟨x,y⟩ (_|i) l
    · exact x
    · exact y i (by omega)
  have eq : edgeSum S f (m+1) = ind (S (f 0) (g 0)) + edgeSum S g m := by
    unfold edgeSum;rw [Finset.sum_range_succ',add_comm]
  unfold IsFwd IsBwd at j
  rw [rim_count,rim_edges (0 < ·),rim_edges (· < 0)] at j
  unfold WithLast;rw [steps (0 < ·),steps (· < 0),eq,← show g m = f (m+1) from rfl,j];tauto

structure Before (B S : Mat n) (k : Fin n) (f : ℕ → Fin n) (r : ℕ) : Prop where
  sk : IsSkew B
  thin : Thin B S
  cut : Cut (mutate k B) (compMut S B k) k f (r+1) r

namespace Before
variable (w : Before B S k f r)
include w
lemma bound : 3 ≤ r := by have := w.cut.len;omega
lemma first : B k (f 0) < 0 := by have := w.cut.out;rw [mutate_apply_k_left] at this;omega
lemma last : 0 < B k (f r) := by have := w.cut.into;rw [mutate_apply_k_left] at this;omega
lemma inside (i) (l : 0 < i) (u : i < r) : B k (f i) = 0 := by
  simpa only [mutate_apply_k_left,neg_eq_zero] using w.cut.mid i l u
lemma ij (i j) (h : i < j) (l : j ≤ r) : f i ≠ f j := w.cut.inj i j h (by omega) (by omega)
lemma same (i j) (h : i < j) (l : j ≤ r) (ne : i ≠ 0 ∨ j ≠ r) :
    mutate k B (f i) (f j) = B (f i) (f j) ∧ compMut S B k (f i) (f j) = S (f i) (f j) := by
  apply flat w.sk w.thin.adm w.thin.sym (w.cut.away i (by omega)) (w.cut.away j (by omega))
  rcases ne with u|u
  · have := w.inside i (by omega) (by omega);omega
  have := w.inside j (by omega) (by omega);omega
lemma step (i) (l : i < r) :
    mutate k B (f i) (f (i+1)) = B (f i) (f (i+1)) ∧ compMut S B k (f i) (f (i+1)) = S (f i) (f (i+1)) :=
  w.same i _ (by omega) (by omega) (by have := w.bound;omega)
lemma edge (i) (l : i < r) : B (f i) (f (i+1)) ≠ 0 := by
  rw [←(w.step i l).1];exact w.cut.edge _ (by omega)
lemma gap (i j) (h : i+2 ≤ j) (l : j ≤ r) (ne : i ≠ 0 ∨ j ≠ r) : B (f i) (f j) = 0 := by
  rw [←(w.same i j (by omega) l ne).1];exact w.cut.gap i j h (by omega) (by omega)
lemma reject : ¬(Odd (edgeSum S f r + ind (compMut S B k (f r) (f 0))) ↔
    (((∀ i < r, 0 < B (f i) (f (i+1))) ∧ 0 < mutate k B (f r) (f 0)) ∨
    ((∀ i < r, B (f i) (f (i+1)) < 0) ∧ mutate k B (f r) (f 0) < 0))) := by
  have eq (P : ℤ → Prop) : (∀ i < r,P (mutate k B (f i) (f (i+1)))) ↔
      ∀ i < r,P (B (f i) (f (i+1))) := forall_congr' fun i => forall_congr' fun l => by rw [(w.step i l).1]
  have z : edgeSum (compMut S B k) f r = edgeSum S f r := Finset.sum_congr rfl fun i l =>
    congrArg ind (w.step i (Finset.mem_range.mp l)).2
  have h := w.cut.toTour.close_bad;unfold WithLast at h;rwa [z,eq (0 < ·),eq (· < 0)] at h
end Before
end QuiverMutation.Seven.Wheel
