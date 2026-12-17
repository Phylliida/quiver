import QuiverMutation.Plane.Laurent.Schur
/-! Test the inertia of the tree-normalized symmetric companion, picking
just one reserved vertex in the semidefinite case. -/
namespace QuiverMutation.Plane.Laurent
open Matrix
variable {n : ℕ} {A : RatMat n} {P : Finset (Fin n)}

inductive Mode (n : ℕ) where
  | wild
  | regular (v : Option (Fin n))
  | excess
  deriving DecidableEq, Repr

def classify : ℕ → RatMat n → Finset (Fin n) → Mode n
  | 0, _, _ => .regular none
  | f+1, A, P =>
    if ∃ i ∈ P, A i i < 0 then .wild else
    match (List.finRange n).find? (fun i => decide (i ∈ P ∧ 0 < A i i)) with
    | some p => classify f (schur A p) (P.erase p)
    | none =>
      if ∃ i ∈ P, ∃ j ∈ P, A i j ≠ 0 then .wild else
      if P.card ≤ 1 then .regular ((List.finRange n).find? (fun i => decide (i ∈ P))) else .excess

def Outcome (A : RatMat n) (P : Finset (Fin n)) : Mode n → Prop
  | .wild => ¬ Positive A P
  | .regular v => Positive A P ∧ Detects A P v
  | .excess => Positive A P ∧ ¬ Thin A P

lemma pivot_back {p : Fin n} (s : ∀ i j, A i j = A j i) (mem : p ∈ P) (hp : 0 < A p p)
    {mode : Mode n} (h : Outcome (schur A p) (P.erase p) mode) : Outcome A P mode := by
  cases mode with
  | wild => exact fun hp' => h ((schur_pos s mem hp).mp hp')
  | regular v => exact ⟨(schur_pos s mem hp).mpr h.1,schur_detect s mem hp h.1 h.2⟩
  | excess => exact ⟨(schur_pos s mem hp).mpr h.1, fun thin => h.2 (schur_thin s mem hp thin)⟩

lemma zero_form (h : ∀ i ∈ P, ∀ j ∈ P, A i j = 0) (x : RatVec n) (on : On P x) : form A x = 0 := by
  unfold form dotProduct;apply Finset.sum_eq_zero;intro i _
  by_cases hi : i ∈ P
  · apply mul_eq_zero_of_right;unfold mulVec dotProduct;apply Finset.sum_eq_zero;intro j _
    by_cases hj : j ∈ P
    · change A i j * x j = 0;rw [h i hi j hj,zero_mul]
    · rw [on j hj,mul_zero]
  · rw [on i hi,zero_mul]

lemma flat (h : ∀ i ∈ P, ∀ j ∈ P, A i j = 0) :
    Outcome A P (if P.card ≤ 1 then .regular ((List.finRange n).find? (fun i => decide (i ∈ P))) else .excess) := by
  have pos : Positive A P := fun x on => (zero_form h x on).ge
  split
  · rename_i le
    cases e : (List.finRange n).find? (fun i => decide (i ∈ P)) with
    | none =>
      have nil := List.find?_eq_none.mp e
      exact ⟨pos, by simp,fun x on _ _ => funext fun i => on i (by simpa using nil i (List.mem_finRange _))⟩
    | some i =>
      have hi : i ∈ P := of_decide_eq_true (List.find?_some (p := fun i => decide (i ∈ P)) (a := i) e)
      refine ⟨pos,by simpa,fun x on _ hx => funext fun j => ?_⟩
      by_cases hj : j ∈ P
      · have e : j = i := Finset.card_le_one.mp le j hj i hi
        subst j;exact hx i rfl
      · exact on j hj
  · rename_i gt
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge gt)
    refine ⟨pos,fun thin => ?_⟩
    have h' := thin (e i) (e j) (e_on hi) (e_on hj) (zero_form h _ (e_on hi)) (zero_form h _ (e_on hj)) i hi j hj
    simp [e_val,ne,ne.symm] at h'

lemma offdiag_bad (s : ∀ i j, A i j = A j i) (z : ∀ i ∈ P, A i i = 0)
    (nz : ∃ i ∈ P, ∃ j ∈ P, A i j ≠ 0) : ¬ Positive A P := by
  obtain ⟨i,hi,j,hj,ij⟩ := nz
  intro pos
  have on : On P (e i + (-A j i) • e j) := by
    intro k hk;simp [e_on hi k hk,e_on hj k hk]
  have h := pos _ on
  rw [expand s,e_form,z i hi,z j hj,e,mulVec_single_one,col_apply,s j i] at h
  nlinarith [sq_pos_of_ne_zero ij]

theorem classify_spec (f : ℕ) (A : RatMat n) (P : Finset (Fin n)) (le : P.card ≤ f)
    (s : ∀ i j, A i j = A j i) : Outcome A P (classify f A P) := by
  induction f generalizing A P with
  | zero =>
    have h : P = ∅ := Finset.card_eq_zero.mp (by omega);subst P
    refine ⟨fun x on => ?_,by simp,fun x on _ _ => funext fun i => on i (by simp)⟩
    exact (zero_form (by simp) x on).ge
  | succ f ih =>
    rw [classify];split
    · rename_i neg
      obtain ⟨i,hi,hneg⟩ := neg
      exact fun pos => not_lt.mpr (e_form A i ▸ pos _ (e_on hi)) hneg
    · rename_i h
      split
      · rename_i p found
        have hp := List.find?_some found
        simp only [decide_eq_true_eq] at hp
        exact pivot_back s hp.1 hp.2 (ih _ _ (by have := Finset.card_erase_add_one hp.1;omega) (schur_sym s p))
      · rename_i nil
        have z (i) (hi : i ∈ P) : A i i = 0 := by
          have v := List.find?_eq_none.mp nil i (List.mem_finRange i)
          simp only [decide_eq_true_eq] at v
          exact le_antisymm (le_of_not_gt (fun g => v ⟨hi,g⟩)) (le_of_not_gt (fun g => h ⟨i,hi,g⟩))
        split
        · rename_i nz;exact offdiag_bad s z nz
        · rename_i all;push Not at all;exact flat all
end QuiverMutation.Plane.Laurent
