import QuiverMutation.Irrational.Main
import QuiverMutation.Tang.Gates

/-! The same example, based two steps away. All ten coordinates are now
strictly positive on the persistent ray, and the penultimate vertex is
permanently adjacent to every other vertex throughout the orbit. -/
namespace Persistent
open Matrix Tang Restoring QuiverMutation QuiverMutation.PolyArea
noncomputable section

lemma unloop_step {A : Mat 10} (hA : ∀ w, gmutateSeq w A = A → Moves A w []) (i : I)
    (w : List I) (hw : gmutateSeq w (gmutate i A) = gmutate i A) : Moves (gmutate i A) w [] := by
  have h := hA (i::(w++[i])) (by rw [gmutateSeq_cons,gmutateSeq_append,hw]; simp)
  have h' : Moves (gmutateSeq [i] (gmutate i A)) (i::(w++[i])) [] := by simpa using h
  have p := (Moves.append_left [i] h').append_right [i]
  have a := Moves.of_step (Step.cancel (B:=gmutate i A) [] (w++[i,i]) i)
  have b := Moves.of_step (Step.cancel (B:=gmutate i A) w [] i)
  have c := Moves.of_step (Step.cancel (B:=gmutate i A) [] [] i)
  simp only [List.cons_append,List.nil_append,List.append_nil,List.append_assoc] at p a b c
  exact ((a.trans' b).symm').trans' (p.trans' c)

lemma markB : Gates.Mark B 8 8 := by
  intro i hi
  refine ⟨B 8 i / 8,?_⟩
  have htest : ∀ i : I, i ≠ 8 →
    (B 8 i / 8 = 1 ∨ B 8 i / 8 = -1 ∨ B 8 i / 8 = -3) ∧ B 8 i = 8 * (B 8 i / 8) := by decide +kernel
  obtain ⟨he,h⟩ := htest i hi
  refine ⟨?_,h⟩
  rcases he with he|he|he
  · exact ⟨0,by omega⟩
  · exact ⟨-1,by omega⟩
  · exact ⟨-2,by omega⟩

def both : List I := [8,9]
def Y := walk init both
lemma every_edge (w : List I) : Gates.Heavy (gmutateSeq w Y.B) 8 8 := by
  have hm := (markB.run (by decide) evenB (both++w)).heavy (by decide)
  rw [gmutateSeq_append] at hm; exact hm

lemma posY (i : I) : 0 < Y.v i := by
  have hg : OK init := z_ok _ _
  have ha := lower (k:=8) (j:=1) hg (survives []) (by change B 8 1 ≠ 0; decide)
  have h8 : 0 < (step init 8).v 8 := by
    change 2 * init.v 1 ≤ h init 8 at ha
    rw [step_self,show init.v 8 = 0 from rfl]; rw [show init.v 1 = 1 from rfl] at ha; linarith
  change 0 < (step (step init 8) 9).v i
  by_cases e : i=9
  · subst i
    have hb := lower (k:=9) (j:=8) (ok_step hg 8) (survives [8])
      (by change gmutate 8 B 9 8 ≠ 0; decide)
    rw [step_self,step_ne _ (by decide : (9:I) ≠ 8),show init.v 9 = 0 from rfl]; linarith
  rw [step_ne _ e]
  by_cases f : i=8
  · subst i; exact h8
  rw [step_ne _ f]; exact control_pos (w:=[]) (by simp [On]) i ((show ∀ j : I, j ≠ 8 → j ≠ 9 → ctrl j by decide) i f e)

lemma kinY : Kinf Y.B Y.v := by
  refine ⟨(ok_walk (s:=init) (z_ok _ _) both).ker,fun w i => ?_⟩
  have h := survives (both++w)
  rw [app] at h; exact h i

lemma rayY {v : I → ℝ} (hv : Kinf Y.B v) : ∃ t : ℝ, 0 ≤ t ∧ v = t • Y.v := by
  let u : RS I := ⟨Y.B,v⟩
  have hy := ok_walk (s:=init) (z_ok _ _) both
  have hu : OK u := ⟨hy.sk,hy.ev,hv.1⟩
  have he : (walk u both.reverse).B = B := gmutateSeq_reverse both B
  have hr : Kinf B (walk u both.reverse).v := by
    constructor
    · have h := (ok_walk hu both.reverse).ker; rwa [he] at h
    · intro w i
      have h : nn (walk u (both.reverse++w)) := hv.2 _
      rw [app] at h; rw [← he] -- only the matrix at the starting point changes
      exact h i
  obtain ⟨t,ht,hr⟩ := upper hr
  refine ⟨t,ht,?_⟩
  have ht' := congrArg RS.v (rev_step u hu both.reverse)
  rw [List.reverse_reverse] at ht'
  change rtransportSeq both (walk u both.reverse).B (walk u both.reverse).v = v at ht'
  rw [he,hr] at ht'
  have h := lin both B init.v init.v t 0
  simp only [zero_smul,add_zero] at h
  exact ht'.symm.trans h

lemma no_ratY (q : I → ℚ) (hq : Kinf Y.B (fun i => (q i : ℝ))) : q = 0 := by
  obtain ⟨t,_,ht⟩ := rayY hq
  by_cases h : t = 0
  · subst t; rw [zero_smul] at ht
    funext i; exact_mod_cast (show (q i : ℝ) = 0 from congrFun ht i)
  apply False.elim; apply irr
  refine ⟨q 0/q 1,?_⟩
  rw [Rat.cast_div,show (q 0 : ℝ) = t * α from congrFun ht 0,
    show (q 1 : ℝ) = t * 1 from congrFun ht 1,mul_one]
  field_simp

/-- Counterexample with a strictly positive ray at the chosen input, and
arrows of magnitude ≥ 8 from or to a fixed vertex in every reachable matrix. -/
theorem positive_counterexample : GIsSkew Y.B ∧ (∀ i j, Even (Y.B i j)) ∧
    (∀ w i, i ≠ (8:I) → 8 ≤ |gmutateSeq w Y.B 8 i|) ∧
    (∀ w, gmutateSeq w Y.B = Y.B → Moves Y.B w []) ∧
    (∃ v, (∀ i, 0 < v i) ∧ Kinf Y.B v) ∧
    (∀ q : I → ℚ, Kinf Y.B (fun i => (q i : ℝ)) → q = 0) := by
  have hy : OK Y := ok_walk (s:=init) (z_ok _ _) both
  exact ⟨hy.sk,hy.ev,every_edge,unloop_step (unloop_step unlooped 8) 9,⟨Y.v,posY,kinY⟩,no_ratY⟩
end
end Persistent
#print axioms Persistent.positive_counterexample
