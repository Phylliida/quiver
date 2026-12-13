import QuiverMutation.Irrational.Square

/-! The two squares and two additional vertices. All ten indices are mutable. -/
namespace Persistent
open Matrix Tang QuiverMutation QuiverMutation.PolyArea
noncomputable section
abbrev I := Fin 10
abbrev J := Fin 4
def ctrl (i : I) := i.val < 8
instance (i : I) : Decidable (ctrl i) := by unfold ctrl; infer_instance

def left : J ↪ I := ⟨![0,1,2,3],by unfold Function.Injective; decide⟩
def right : J ↪ I := ⟨![4,5,6,7],by unfold Function.Injective; decide⟩

def B : Mat 10 := !![
 0,4,0,-4,0,0,0,0,24,2;
 -4,0,4,0,0,0,0,0,-8,-4;
 0,-4,0,4,0,0,0,0,8,0;
 4,0,-4,0,0,0,0,0,-8,0;
 0,0,0,0,0,4,0,-4,-8,0;
 0,0,0,0,-4,0,4,0,-8,-2;
 0,0,0,0,0,-4,0,4,-8,0;
 0,0,0,0,4,0,-4,0,8,0;
 -24,8,-8,8,8,8,8,-8,0,8;
 -2,4,0,0,0,2,0,0,-8,0]

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
lemma skewB : GIsSkew B := by unfold GIsSkew; decide +kernel
lemma evenB : ∀ i j, Even (B i j) := by simp only [even_iff_two_dvd]; decide +kernel

def z (a b : ℝ) : I → ℝ := ![a,b,a,b,2*a-b,a-2*b,2*a-b,a-2*b,0,0]
lemma z_ok (a b : ℝ) : OK ⟨B,z a b⟩ := by
  refine ⟨skewB,evenB,?_⟩
  intro i; fin_cases i <;> norm_num [B,z,Fin.sum_univ_succ] <;> ring

lemma ker_z {v : I → ℝ} (hv : IsKerR B v) : v = z (v 0) (v 1) := by
  unfold IsKerR at hv
  norm_num [B,Fin.forall_fin_succ,Fin.sum_univ_succ] at hv
  rcases hv with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  funext i; fin_cases i <;> simp [z] <;> linarith!

variable {e : J ↪ I} {A : Mat 10} {k : I}
structure Apart (A : Mat 10) (e : J ↪ I) : Prop where
  ctl : ∀ i, ctrl (e i)
  out : ∀ i j, ctrl j → j ∉ Set.range e → A (e i) j = 0

lemma al : Apart B left := by
  constructor
  · decide
  · simp only [Set.mem_range,not_exists]; decide +kernel
lemma ar : Apart B right := by
  constructor
  · decide
  · simp only [Set.mem_range,not_exists]; decide +kernel
lemma bl : B.submatrix left left = C := by decide +kernel
lemma br : B.submatrix right right = C := by decide +kernel

lemma apart_step (ha : Apart A e) (hk : ctrl k) : Apart (gmutate k A) e := by
  refine ⟨ha.ctl,fun i j hj ho => ?_⟩
  rw [gmutate_apply]; split
  · simp [ha.out i j hj ho]
  · rw [ha.out i j hj ho,zero_add]
    by_cases h : k ∈ Set.range e
    · obtain ⟨q,rfl⟩ := h; rw [ha.out q j hj ho,corr_zero_right]
    · rw [ha.out i k hk h,corr_zero_left]

def cut (s : RS I) (e : J ↪ I) : RS J := ⟨s.B.submatrix e e,s.v ∘ e⟩
def mute (v : I → ℝ) := ∀ i, ¬ctrl i → v i = 0
variable {s : RS I}
lemma mute_step (hz : mute s.v) (hk : ctrl k) : mute (step s k).v := by
  intro i hi; rw [step_ne s (show i ≠ k by rintro rfl; contradiction), hz i hi]
lemma cut_step (ha : Apart s.B e) (hz : mute s.v) (i : J) :
    cut (step s (e i)) e = step (cut s e) i := by
  have hh : h (cut s e) i = h s (e i) := by
    apply Fintype.sum_of_injective e e.injective
    · intro j hj; by_cases hc : ctrl j
      · simp [ha.out i j hc hj]
      · simp [hz j hc]
    · exact fun _ => rfl
  have hv : (step s (e i)).v ∘ e = (step (cut s e) i).v := by
    funext j; rw [Function.comp_apply]; by_cases he : j=i
    · subst j; rw [step_self,step_self,hh]; rfl
    · rw [step_ne _ (show e j ≠ e i from fun h => he (e.injective h)),step_ne _ he]; rfl
  unfold cut; rw [step_B,gmutate_submatrix,hv]; rfl

lemma cut_skip (ha : Apart s.B e) (hk : ctrl k) (ho : k ∉ Set.range e) :
    cut (step s k) e = cut s e := by
  have hv : (step s k).v ∘ e = s.v ∘ e := by
    funext j; exact step_ne s (fun h => ho ⟨j,h⟩)
  have hb : (step s k).B.submatrix e e = s.B.submatrix e e := by
    ext i j; exact gmutate_row_of_zero (fun h => ho ⟨i,h.symm⟩) (ha.out i k hk ho) (e j)
  unfold cut; rw [hb,hv]

theorem project {w : List I} (ha : Apart s.B e) (hz : mute s.v) (hw : On ctrl w) :
    ∃ u, cut (walk s w) e = walk (cut s e) u := by
  induction w generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons k w ih =>
    have hk := hw k (by simp)
    obtain ⟨u,hu⟩ := ih (apart_step ha hk) (mute_step hz hk) (fun i hi => hw i (by simp [hi]))
    by_cases he : k ∈ Set.range e
    · obtain ⟨j,rfl⟩ := he; exact ⟨j::u, by rw [cons,hu,cut_step ha hz,cons]⟩
    · exact ⟨u, by rw [cons,hu,cut_skip ha hk he]⟩

lemma prescribed (ha : Apart s.B e) (hz : mute s.v) (w : List J) :
    cut (walk s (w.map e)) e = walk (cut s e) w ∧ mute (walk s (w.map e)).v ∧
    Apart (walk s (w.map e)).B e := by
  induction w generalizing s with
  | nil => exact ⟨rfl,hz,ha⟩
  | cons i w ih =>
    have hk := ha.ctl i
    rw [List.map_cons,cons,cons,← cut_step ha hz]
    exact ih (apart_step ha hk) (mute_step hz hk)

lemma mute_walk (hz : mute s.v) {w : List I} (hw : On ctrl w) : mute (walk s w).v := by
  induction w generalizing s with
  | nil => exact hz
  | cons k w ih => exact ih (mute_step hz (hw k (by simp))) (fun i hi => hw i (by simp [hi]))

lemma no_link_isolated {w : List I} (hw : On ctrl w) (k : I) (hk : ¬ctrl k) :
    ∃ j, ctrl j ∧ gmutateSeq w B k j ≠ 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [gmutateSeq_nil]; exact (show ∀ i : I, ¬ctrl i → ∃ j, ctrl j ∧ B i j ≠ 0 by decide) k hk
  | append_singleton w i ih =>
    obtain ⟨j,hj,hne⟩ := ih (fun l hl => hw l (by simp [hl]))
    have hi := hw i (by simp)
    rw [gmutateSeq_append,gmutateSeq_cons,gmutateSeq_nil]
    by_cases e : gmutateSeq w B k i = 0
    · exact ⟨j,hj,by rw [gmutate_row_of_zero (show i ≠ k by rintro rfl; contradiction) e]; exact hne⟩
    · exact ⟨i,hi,by simpa using e⟩

def init : RS I := ⟨B,z α 1⟩
lemma mute_z (a b : ℝ) : mute (z a b) := by
  intro i hi; fin_cases i <;> simp_all [ctrl,z]
lemma left_z (a b : ℝ) : cut ⟨B,z a b⟩ left = ⟨C,sq a b⟩ := by
  unfold cut; rw [bl]; congr 1; funext i; fin_cases i <;> rfl
lemma right_z (a b : ℝ) : cut ⟨B,z a b⟩ right = ⟨C,sq (2*a-b) (a-2*b)⟩ := by
  unfold cut; rw [br]; congr 1; funext i; fin_cases i <;> rfl

lemma control_pos {w : List I} (hw : On ctrl w) : ∀ i, ctrl i → 0 < (walk init w).v i := by
  have hl : ∀ j, 0 < (walk init w).v (left j) := by
    obtain ⟨u,hu⟩ := project (s:=init) al (mute_z _ _) hw
    unfold init at hu; rw [left_z] at hu
    intro j; change 0 < (cut (walk init w) left).v j; unfold init; rw [hu]; exact sq_pos _ _
  have hr : ∀ j, 0 < (walk init w).v (right j) := by
    obtain ⟨u,hu⟩ := project (s:=init) ar (mute_z _ _) hw
    have he : sq (2*α-1) (α-2*1) = r • sq α 1 + (0:ℝ) • sq α 1 := by
      funext j; fin_cases j <;> simp [sq,α] <;> nlinarith [r2]
    unfold init at hu; rw [right_z,he] at hu
    intro j; change 0 < (cut (walk init w) right).v j; unfold init; rw [hu]
    change 0 < rtransportSeq u C _ j
    rw [lin,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul]
    exact mul_pos (by linarith [rlo]) (sq_pos _ _)
  intro i hi
  rcases (show ∀ i, ctrl i → (∃ j, left j=i) ∨ ∃ j, right j=i by decide) i hi with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact hl _
  · exact hr _

lemma live_init (w : List I) (hw : On ctrl w) : Live ctrl (walk init w) := by
  have hpos := control_pos hw
  have hz := mute_walk (s:=init) (mute_z _ _) hw
  have hnn : nn (walk init w) := by
    intro i; by_cases he : ctrl i
    · exact (hpos i he).le
    · exact (hz i he).ge
  refine ⟨hpos,fun i hi => ⟨hz i hi,?_⟩⟩
  obtain ⟨j,hj,hne⟩ := no_link_isolated hw i hi
  exact lt_of_lt_of_le (mul_pos (by norm_num) (hpos j hj)) (lower (ok_walk (z_ok _ _) w) hnn hne)

theorem survives (w : List I) : nn (walk init w) := (lifting (z_ok _ _) live_init w).1
end
end Persistent
#print axioms Persistent.survives
