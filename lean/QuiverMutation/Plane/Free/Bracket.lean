import QuiverMutation.Plane.Bit.ExactCost

/-!
## A fixed meaning for every probe, including on rejected inputs

The old guarded search could make arbitrary decisions on a non-frame. For
unbounded doubling this is not safe. Obtain a sign-changing bracket from
the spectral test, and *from then on bisect by sign*. Nested compactness
gives one real root shared by all queries. No dominance hypothesis is made.
-/
namespace QuiverMutation.Plane.Free
open Matrix Polynomial Exact Dyadic
variable {n : ℕ}

def positive (f : List ℤ) (x : ℚ) := decide (0 < LP.eval x (f.map (Int.cast : ℤ → ℚ)))

lemma positive_iff (f : List ℤ) (x : ℚ) : positive f x = true ↔ 0 < (realPoly f).eval (x:ℝ) := by
  rw [positive,decide_eq_true_eq,eval_realPoly,← eval_cast,← eval_map_cast]
  exact Rat.cast_pos.symm

lemma bis_succ (P : ℚ → Bool) (l u : ℚ) (k : ℕ) :
    bisect P l u (k+1) = bisect P (bisect P l u k).1 (bisect P l u k).2 1 := by
  induction k generalizing l u with
  | zero => rfl
  | succ k ih =>
    simp only [bisect]
    split <;> exact ih _ _

lemma bis_length (P : ℚ → Bool) (l u : ℚ) (k : ℕ) :
    (bisect P l u k).2 - (bisect P l u k).1 = (u-l)/2^k := by
  induction k generalizing l u with
  | zero => simp [bisect]
  | succ k ih => rw [bisect];split <;> rw [ih,pow_succ] <;> ring

structure Signed (f : List ℤ) (l u : ℚ) : Prop where
  le : l ≤ u
  left : (realPoly f).eval (l:ℝ) < 0
  right : 0 < (realPoly f).eval (u:ℝ)

def Tracks (f : List ℤ) (l u : ℚ) (r : ℝ) : Prop := ∀ k : ℕ,
  ((bisect (positive f) l u k).1 : ℝ) ≤ r ∧ r ≤ (bisect (positive f) l u k).2

lemma Signed.common {f : List ℤ} {l u : ℚ} (h : Signed f l u) :
    ∃ r, (realPoly f).IsRoot r ∧ (l:ℝ) < r ∧ r < (u:ℝ) ∧ Tracks f l u r := by
  let P := positive f
  let I := fun k => Set.Icc ((bisect P l u k).1 : ℝ) ((bisect P l u k).2 : ℝ)
  let Z := {x | (realPoly f).eval x = 0}
  have closed : IsClosed Z := isClosed_eq (realPoly f).continuous continuous_const
  have ok (k : ℕ) : (bisect P l u k).1 ≤ (bisect P l u k).2 ∧
      (realPoly f).eval ((bisect P l u k).1 : ℝ) ≤ 0 ∧ 0 < (realPoly f).eval ((bisect P l u k).2 : ℝ) := by
    induction k with
    | zero => exact ⟨h.le,h.left.le,h.right⟩
    | succ k ih =>
      rw [bis_succ]
      generalize bisect P l u k = p at *
      rw [bisect]
      split
      · rename_i ht;exact ⟨by simp only [bisect];linarith [ih.1], ih.2.1, (positive_iff f _).mp ht⟩
      · rename_i ht;exact ⟨by simp only [bisect];linarith [ih.1],not_lt.mp (mt (positive_iff f _).mpr ht),ih.2.2⟩
  have nest (k : ℕ) : I (k+1) ∩ Z ⊆ I k ∩ Z := by
    intro x hx
    refine ⟨?_,hx.2⟩
    have y := hx.1
    unfold I at y ⊢
    rw [bis_succ] at y
    have le := (ok k).1
    generalize bisect P l u k = p at y le ⊢
    have leR : (p.1:ℝ) ≤ p.2 := by exact_mod_cast le
    rw [bisect] at y
    split at y <;> simp only [bisect,Set.mem_Icc,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] at y ⊢ <;>
      constructor <;> linarith [y.1,y.2]
  have each (k : ℕ) : (I k ∩ Z).Nonempty := by
    obtain ⟨a,b,c⟩ := ok k
    obtain ⟨t,te,et⟩ := intermediate_value_Icc (show ((bisect P l u k).1 : ℝ) ≤ (bisect P l u k).2 by exact_mod_cast a)
      (realPoly f).continuous.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨b,c.le⟩)
    exact ⟨t,te,et⟩
  obtain ⟨r,hr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => I k ∩ Z) nest each (isCompact_Icc.inter_right closed) (fun _ => isClosed_Icc.inter closed)
  have all := Set.mem_iInter.mp hr
  have root : (realPoly f).eval r = 0 := (all 0).2
  have z : (l:ℝ) ≤ r ∧ r ≤ (u:ℝ) := (all 0).1
  refine ⟨r,root,lt_of_le_of_ne z.1 ?_,lt_of_le_of_ne z.2 ?_,fun k => (all k).1⟩
  · intro eq;rw [←eq] at root;exact h.left.ne root
  · intro eq;rw [eq] at root;exact h.right.ne' root

/-- Extend left by one interval as in the direct algorithm. -/
def ends (U : Mat n) : ℚ × ℚ :=
  let p := rhoBracket U (kRho U)
  (p.1-(p.2-p.1),p.2)

lemma cert {U : Mat n} (h : rootCert U = true) :
    Signed (charL U) (ends U).1 (ends U).2 ∧ 1 ≤ (ends U).1 ∧ (ends U).2 ≤ rhoS U := by
  simp only [rootCert,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,le⟩,neg⟩,pos⟩ := h
  refine ⟨⟨le,?_,?_⟩,h1,?_⟩
  · rw [eval_realPoly,←eval_cast,←eval_map_cast];exact Rat.cast_lt_zero.mpr neg
  · rw [eval_realPoly,←eval_cast,←eval_map_cast];exact Rat.cast_pos.mpr pos
  · exact (bisect_bounds _ _ _ _ (by unfold rhoS;positivity)).2

end QuiverMutation.Plane.Free
