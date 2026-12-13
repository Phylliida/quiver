import QuiverMutation.Irrational.Blocks

/-! Both link charges together distinguish the transport on each square separately. -/
namespace Persistent
open Matrix Tang Restoring QuiverMutation QuiverMutation.PolyArea
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def e1 : Vec 10 := ![1,1,1,1,0,0,0,0,0,0]
def e2 : Vec 10 := ![0,0,0,0,1,1,1,1,0,0]

def st (v : Vec 10) : St I := ⟨B,v⟩
lemma good_e1 : Good ctrl (st e1) := by
  refine ⟨skewB, fun i j _ _ => evenB i j, ?_,?_⟩
  · intro i; fin_cases i <;> simp [ctrl,st,e1]
  · intro i; fin_cases i <;> norm_num [ctrl,st,B,e1,mulVec,dotProduct,Fin.sum_univ_succ]
lemma good_e2 : Good ctrl (st e2) := by
  refine ⟨skewB, fun i j _ _ => evenB i j, ?_,?_⟩
  · intro i; fin_cases i <;> simp [ctrl,st,e2]
  · intro i; fin_cases i <;> norm_num [ctrl,st,B,e2,mulVec,dotProduct,Fin.sum_univ_succ]

def castR (v : Vec 10) : I → ℝ := fun i => ↑(v i)

lemma supported {v : Vec 10} (hv : Good ctrl (st v)) {e : J ↪ I} (ha : Apart B e)
    (he : ∀ i, v (e i) = 0) {u : List I} (hu : On ctrl u) : ∀ j, ((st v).run u).v (e j) = 0 := by
  have hm : mute (castR v) := fun i hi => by simp [castR,show v i = 0 from hv.frz i hi]
  obtain ⟨w,hw⟩ := project (s:=⟨B,castR v⟩) ha hm hu
  have hx : (castR v) ∘ e = 0 := by funext j; simp [castR,he]
  have h0 : rtransportSeq w (B.submatrix e e) 0 = 0 := by
    simpa only [zero_smul,add_zero] using lin w (B.submatrix e e) 0 0 0 0
  intro j
  have hy := congrArg (fun r => r.v j) hw
  change rtransportSeq u B (fun i => (v i : ℝ)) (e j) = rtransportSeq w (B.submatrix e e) (castR v ∘ e) j at hy
  rw [rt_int,hx,h0] at hy
  exact_mod_cast (show (((st v).run u).v (e j) : ℝ) = 0 from hy)

lemma charge {v : Vec 10} (hv : Good ctrl (st v)) {u : List I} (hu : On ctrl u)
    (hloop : gmutateSeq u B = B) : IsKerR B (castR (((st v).run u).v - v)) := by
  have hq := run_mulVec hv (ks:=u) hu
  rw [St.run_B, show (st v).B = B from rfl,hloop] at hq
  have hz : B *ᵥ (((st v).run u).v-v) = 0 := by rw [mulVec_sub,hq]; exact sub_self _
  intro i
  have hi : ∑ j, B i j * (((st v).run u).v-v) j = 0 := congrFun hz i
  unfold castR; exact_mod_cast hi

lemma charges_fix {u : List I} (hu : On ctrl u) (hloop : gmutateSeq u B = B) :
    ((st e1).run u).v = e1 ∧ ((st e2).run u).v = e2 := by
  constructor
  · let d := ((st e1).run u).v - e1
    have hs : ∀ j, d (right j) = 0 := by
      intro j; unfold d; rw [Pi.sub_apply,supported good_e1 ar (by decide) hu]; fin_cases j <;> rfl
    have hz : castR d = z (castR d 0) (castR d 1) := ker_z (charge good_e1 hu hloop)
    have ha : (0:ℝ) = 2*castR d 0 - castR d 1 := by
      have h := congrFun hz (right 0)
      exact (show castR d (right 0) = 0 by simp [castR,hs]).symm.trans h
    have hb : (0:ℝ) = castR d 0 - 2*castR d 1 := by
      have h := congrFun hz (right 1)
      exact (show castR d (right 1) = 0 by simp [castR,hs]).symm.trans h
    rw [show castR d 0 = 0 by linarith,show castR d 1 = 0 by linarith] at hz
    apply sub_eq_zero.mp
    funext i; change d i = 0
    exact_mod_cast (show (d i : ℝ) = 0 by change castR d i = _; rw [hz]; fin_cases i <;> norm_num [z])
  · let d := ((st e2).run u).v - e2
    have hs : ∀ j, d (left j) = 0 := by
      intro j; unfold d; rw [Pi.sub_apply,supported good_e2 al (by decide) hu]; fin_cases j <;> rfl
    have hz : castR d = z (castR d 0) (castR d 1) := ker_z (charge good_e2 hu hloop)
    have ha : d 0 = 0 := hs 0
    have hb : d 1 = 0 := hs 1
    rw [show castR d 0 = 0 by simp [castR,ha],show castR d 1 = 0 by simp [castR,hb]] at hz
    apply sub_eq_zero.mp
    funext i; change d i = 0
    exact_mod_cast (show (d i : ℝ) = 0 by change castR d i = _; rw [hz]; fin_cases i <;> norm_num [z])

theorem unlooped (w : List I) (hw : gmutateSeq w B = B) : Moves B w [] := by
  have hzero : mute (walk init w).v := by
    have hk := (ok_walk (z_ok α 1) w).ker
    change IsKerR (gmutateSeq w B) (walk init w).v at hk
    rw [hw] at hk; rw [ker_z hk]; exact mute_z _ _
  obtain ⟨u,hu,hm,he⟩ := (lifting (s:=init) (z_ok _ _) live_init w).2 hzero
  have hr : gmutateSeq u B = B := (congrArg RS.B he).symm.trans hw
  obtain ⟨h1,h2⟩ := charges_fix hu hr
  have ht : ((st (e1+e2)).run u).v = e1+e2 := by
    have h := lin u B (castR e1) (castR e2) 1 1
    have hsum : castR e1 + castR e2 = castR (e1+e2) := by funext i; simp [castR]
    simp only [one_smul,hsum] at h
    unfold castR at h
    rw [rt_int,rt_int,rt_int] at h
    change castR ((st (e1+e2)).run u).v = castR ((st e1).run u).v + castR ((st e2).run u).v at h
    rw [h1,h2,hsum] at h
    funext i; exact_mod_cast (show (((st (e1+e2)).run u).v i : ℝ) = ↑((e1+e2) i) from congrFun h i)
  have hg : Good ctrl (st (e1+e2)) := by
    refine ⟨skewB,fun i j _ _ => evenB i j,?_,?_⟩
    · intro i hi; change e1 i + e2 i = 0; rw [show e1 i = 0 from good_e1.frz i hi,show e2 i = 0 from good_e2.frz i hi,add_zero]
    · intro i hi; change (B *ᵥ (e1+e2)) i = 0
      rw [mulVec_add,Pi.add_apply]; rw [show (B *ᵥ e1) i = 0 from good_e1.ker i hi,show (B *ᵥ e2) i = 0 from good_e2.ker i hi,add_zero]
  apply hm.trans'
  apply moves_nil_of_loop hg _ _ _ u hu ht
  · intro i; fin_cases i <;> norm_num [st,e1,e2]
  · intro i; fin_cases i <;> norm_num [ctrl,st,e1,e2]
  · intro i; fin_cases i <;> norm_num [ctrl,st,e1,e2,SInc,budget,B,Fin.sum_univ_succ,pos]
end
end Persistent
#print axioms Persistent.unlooped
