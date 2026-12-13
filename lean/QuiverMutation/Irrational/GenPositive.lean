import QuiverMutation.Irrational.GenMain
import QuiverMutation.Irrational.Positive

/-! # Strictly positive ray and permanent marker for `Bg m p` (IRRATIONAL.md §6, §7)

Generalization of `Irrational/Positive.lean`: based two steps away (`μ₉ μ₈`, zero-based), the
ray is strictly positive, and vertex `8` stays adjacent to all others with weights `≡ p mod 2p`
(hence of magnitude `≥ p`) through every mutation word. -/
namespace Persistent.Gen
open Matrix Tang Restoring QuiverMutation QuiverMutation.PolyArea
noncomputable section

variable {m p : ℤ}

lemma markB (m p : ℤ) : Gates.Mark (Bg m p) 8 p := by
  intro i hi
  fin_cases i
  · exact ⟨1-2*m, ⟨-m, by ring⟩, by simp [Bg]⟩
  · exact ⟨1, odd_one, by simp [Bg]⟩
  · exact ⟨-1, by decide, by simp [Bg]⟩
  · exact ⟨1, odd_one, by simp [Bg]⟩
  · exact ⟨1, odd_one, by simp [Bg]⟩
  · exact ⟨1, odd_one, by simp [Bg]⟩
  · exact ⟨1, odd_one, by simp [Bg]⟩
  · exact ⟨-1, by decide, by simp [Bg]⟩
  · exact (hi rfl).elim
  · exact ⟨1, odd_one, by simp [Bg]⟩

/-- The new base point `μ₉ μ₈ (Bg m p)` with its transported vector. -/
def Y (m p : ℤ) : RS I := walk (init m p) both

lemma every_edge (hp : 0 ≤ p) (hpe : Even p) (w : List I) :
    Gates.Heavy (gmutateSeq w (Y m p).B) 8 p := by
  have hm := ((markB m p).run hp (evenB m hpe) (both++w)).heavy hp
  rw [gmutateSeq_append] at hm; exact hm

variable (hm : 2 ≤ m) (hp : 2*m < p) (hpe : Even p)
include hm hp hpe

lemma posY (i : I) : 0 < (Y m p).v i := by
  have hg : OK (init m p) := z_ok m hpe _ _
  have ha := lower (k:=8) (j:=1) hg (survives hm hp hpe [])
    (by change Bg m p 8 1 ≠ 0; simp [Bg]; omega)
  have h8 : 0 < (step (init m p) 8).v 8 := by
    change 2 * (init m p).v 1 ≤ h (init m p) 8 at ha
    rw [step_self,show (init m p).v 8 = 0 from rfl]
    rw [show (init m p).v 1 = 1 from rfl] at ha; linarith
  change 0 < (step (step (init m p) 8) 9).v i
  by_cases e : i=9
  · subst i
    have hb := lower (k:=9) (j:=8) (ok_step hg 8) (survives hm hp hpe [8])
      (by change gmutate 8 (Bg m p) 9 8 ≠ 0; simp [Bg]; omega)
    rw [step_self,step_ne _ (by decide : (9:I) ≠ 8),show (init m p).v 9 = 0 from rfl]; linarith
  rw [step_ne _ e]
  by_cases f : i=8
  · subst i; exact h8
  rw [step_ne _ f]
  exact control_pos (p:=p) hm (w:=[]) (by simp [On]) i
    ((show ∀ j : I, j ≠ 8 → j ≠ 9 → ctrl j by decide) i f e)

lemma kinY : Kinf (Y m p).B (Y m p).v := by
  refine ⟨(ok_walk (s:=init m p) (z_ok m hpe _ _) both).ker,fun w i => ?_⟩
  have h := survives hm hp hpe (both++w)
  rw [app] at h; exact h i

lemma rayY {v : I → ℝ} (hv : Kinf (Y m p).B v) : ∃ t : ℝ, 0 ≤ t ∧ v = t • (Y m p).v := by
  let u : RS I := ⟨(Y m p).B,v⟩
  have hy := ok_walk (s:=init m p) (z_ok m hpe _ _) both
  have hu : OK u := ⟨hy.sk,hy.ev,hv.1⟩
  have he : (walk u both.reverse).B = Bg m p := gmutateSeq_reverse both (Bg m p)
  have hr : Kinf (Bg m p) (walk u both.reverse).v := by
    constructor
    · have h := (ok_walk hu both.reverse).ker; rwa [he] at h
    · intro w i
      have h : nn (walk u (both.reverse++w)) := hv.2 _
      rw [app] at h; rw [← he]
      exact h i
  obtain ⟨t,ht,hr⟩ := upper hm hp hr
  refine ⟨t,ht,?_⟩
  have ht' := congrArg RS.v (rev_step u hu both.reverse)
  rw [List.reverse_reverse] at ht'
  change rtransportSeq both (walk u both.reverse).B (walk u both.reverse).v = v at ht'
  rw [he,hr] at ht'
  have h := lin both (Bg m p) (init m p).v (init m p).v t 0
  simp only [zero_smul,add_zero] at h
  exact ht'.symm.trans h

omit hm hp hpe in
lemma Y0 : (Y m p).v 0 = ag m := by
  change (step (step (init m p) 8) 9).v 0 = _
  rw [step_ne _ (by decide), step_ne _ (by decide)]; rfl
omit hm hp hpe in
lemma Y1 : (Y m p).v 1 = 1 := by
  change (step (step (init m p) 8) 9).v 1 = _
  rw [step_ne _ (by decide), step_ne _ (by decide)]; rfl

lemma no_ratY (q : I → ℚ) (hq : Kinf (Y m p).B (fun i => (q i : ℝ))) : q = 0 := by
  obtain ⟨t,_,ht⟩ := rayY hm hp hpe hq
  by_cases h : t = 0
  · subst t; rw [zero_smul] at ht
    funext i; exact_mod_cast (show (q i : ℝ) = 0 from congrFun ht i)
  apply False.elim; apply irr hm
  refine ⟨q 0/q 1,?_⟩
  rw [Rat.cast_div,show (q 0 : ℝ) = t * ag m by rw [congrFun ht 0]; simp [Y0],
    show (q 1 : ℝ) = t * 1 by rw [congrFun ht 1]; simp [Y1],mul_one]
  field_simp

end
end Persistent.Gen
