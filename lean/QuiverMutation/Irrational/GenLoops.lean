import QuiverMutation.Irrational.GenBlocks

/-! # No genuine labelled loops for `Bg m p` (IRRATIONAL.md §5, §7)

Generalization of `Irrational/Loops.lean`. The two link charges together distinguish the
transport on each square, because `Q` restricts injectively to each square kernel
(`det L = 1 - m² ≠ 0`). -/
namespace Persistent.Gen
open Matrix Tang Restoring QuiverMutation QuiverMutation.PolyArea
noncomputable section

variable {m p : ℤ}

def st (m p : ℤ) (v : Vec 10) : St I := ⟨Bg m p,v⟩

lemma evenC_ctrl (m p : ℤ) : ∀ i j, ctrl i → ctrl j → Even (Bg m p i j) := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp_all [ctrl, Bg]

lemma good_e1 (m p : ℤ) : Good ctrl (st m p e1) := by
  refine ⟨skewB m p, evenC_ctrl m p, ?_,?_⟩
  · intro i; fin_cases i <;> simp [ctrl,st,e1]
  · intro i; fin_cases i <;> simp [ctrl,st,Bg,e1,mulVec,dotProduct,Fin.sum_univ_succ]
lemma good_e2 (m p : ℤ) : Good ctrl (st m p e2) := by
  refine ⟨skewB m p, evenC_ctrl m p, ?_,?_⟩
  · intro i; fin_cases i <;> simp [ctrl,st,e2]
  · intro i; fin_cases i <;> simp [ctrl,st,Bg,e2,mulVec,dotProduct,Fin.sum_univ_succ]

lemma supported {v : Vec 10} (hv : Good ctrl (st m p v)) {e : J ↪ I} (ha : Apart (Bg m p) e)
    (he : ∀ i, v (e i) = 0) {u : List I} (hu : On ctrl u) :
    ∀ j, ((st m p v).run u).v (e j) = 0 := by
  have hm : mute (castR v) := fun i hi => by simp [castR,show v i = 0 from hv.frz i hi]
  obtain ⟨w,hw⟩ := project (s:=⟨Bg m p,castR v⟩) ha hm hu
  have hx : (castR v) ∘ e = 0 := by funext j; simp [castR,he]
  have h0 : rtransportSeq w ((Bg m p).submatrix e e) 0 = 0 := by
    simpa only [zero_smul,add_zero] using lin w ((Bg m p).submatrix e e) 0 0 0 0
  intro j
  have hy := congrArg (fun r => r.v j) hw
  change rtransportSeq u (Bg m p) (fun i => (v i : ℝ)) (e j) =
    rtransportSeq w ((Bg m p).submatrix e e) (castR v ∘ e) j at hy
  rw [rt_int,hx,h0] at hy
  exact_mod_cast (show (((st m p v).run u).v (e j) : ℝ) = 0 from hy)

lemma charge {v : Vec 10} (hv : Good ctrl (st m p v)) {u : List I} (hu : On ctrl u)
    (hloop : gmutateSeq u (Bg m p) = Bg m p) :
    IsKerR (Bg m p) (castR (((st m p v).run u).v - v)) := by
  have hq := run_mulVec hv (ks:=u) hu
  rw [St.run_B, show (st m p v).B = Bg m p from rfl,hloop] at hq
  have hz : Bg m p *ᵥ (((st m p v).run u).v-v) = 0 := by rw [mulVec_sub,hq]; exact sub_self _
  intro i
  have hi : ∑ j, Bg m p i j * (((st m p v).run u).v-v) j = 0 := congrFun hz i
  unfold castR; exact_mod_cast hi

variable (hm : 2 ≤ m) (hp : 2*m < p)
include hm hp

lemma charges_fix {u : List I} (hu : On ctrl u) (hloop : gmutateSeq u (Bg m p) = Bg m p) :
    ((st m p e1).run u).v = e1 ∧ ((st m p e2).run u).v = e2 := by
  have hm0 : m ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · let d := ((st m p e1).run u).v - e1
    have hs : ∀ j, d (right j) = 0 := by
      intro j; unfold d; rw [Pi.sub_apply,supported (good_e1 m p) (ar m p) (by decide) hu]
      fin_cases j <;> rfl
    have hz : castR d = z m (castR d 0) (castR d 1) := ker_z hm0 hp0 (charge (good_e1 m p) hu hloop)
    have ha : (0:ℝ) = m*castR d 0 - castR d 1 := by
      have h := congrFun hz (right 0)
      exact (show castR d (right 0) = 0 by simp [castR,hs]).symm.trans h
    have hb : (0:ℝ) = castR d 0 - m*castR d 1 := by
      have h := congrFun hz (right 1)
      exact (show castR d (right 1) = 0 by simp [castR,hs]).symm.trans h
    have h1 : castR d 1 = 0 := by
      have : ((m:ℝ)^2 - 1) * castR d 1 = 0 := by linear_combination (m:ℝ) * hb - ha
      exact (mul_eq_zero.mp this).resolve_left (by nlinarith)
    have h0 : castR d 0 = 0 := by rw [h1] at hb; linarith
    rw [h0,h1] at hz
    apply sub_eq_zero.mp
    funext i; change d i = 0
    exact_mod_cast (show (d i : ℝ) = 0 by change castR d i = _; rw [hz]; fin_cases i <;> simp [z])
  · let d := ((st m p e2).run u).v - e2
    have hs : ∀ j, d (left j) = 0 := by
      intro j; unfold d; rw [Pi.sub_apply,supported (good_e2 m p) (al m p) (by decide) hu]
      fin_cases j <;> rfl
    have hz : castR d = z m (castR d 0) (castR d 1) := ker_z hm0 hp0 (charge (good_e2 m p) hu hloop)
    have ha : d 0 = 0 := hs 0
    have hb : d 1 = 0 := hs 1
    rw [show castR d 0 = 0 by simp [castR,ha],show castR d 1 = 0 by simp [castR,hb]] at hz
    apply sub_eq_zero.mp
    funext i; change d i = 0
    exact_mod_cast (show (d i : ℝ) = 0 by change castR d i = _; rw [hz]; fin_cases i <;> simp [z])

variable (hpe : Even p)
include hpe

/-- No genuine labelled loops: every word returning `Bg m p` is move-equivalent to `[]`. -/
theorem unlooped (w : List I) (hw : gmutateSeq w (Bg m p) = Bg m p) : Moves (Bg m p) w [] := by
  have hzero : mute (walk (init m p) w).v := by
    have hk := (ok_walk (z_ok m hpe (ag m) 1) w).ker
    change IsKerR (gmutateSeq w (Bg m p)) (walk (init m p) w).v at hk
    rw [hw] at hk; rw [ker_z (by omega) (by omega) hk]; exact mute_z _ _ _
  obtain ⟨u,hu,hmv,he⟩ := (lifting (s:=init m p) (z_ok m hpe _ _) (live_init hm hp hpe) w).2 hzero
  have hr : gmutateSeq u (Bg m p) = Bg m p := (congrArg RS.B he).symm.trans hw
  obtain ⟨h1,h2⟩ := charges_fix hm hp hu hr
  have ht : ((st m p (e1+e2)).run u).v = e1+e2 := by
    have h := lin u (Bg m p) (castR e1) (castR e2) 1 1
    have hsum : castR e1 + castR e2 = castR (e1+e2) := by funext i; simp [castR]
    simp only [one_smul,hsum] at h
    unfold castR at h
    rw [rt_int,rt_int,rt_int] at h
    change castR ((st m p (e1+e2)).run u).v =
      castR ((st m p e1).run u).v + castR ((st m p e2).run u).v at h
    rw [h1,h2,hsum] at h
    funext i
    exact_mod_cast (show (((st m p (e1+e2)).run u).v i : ℝ) = ↑((e1+e2) i) from congrFun h i)
  have hg : Good ctrl (st m p (e1+e2)) := by
    refine ⟨skewB m p,evenC_ctrl m p,?_,?_⟩
    · intro i hi; change e1 i + e2 i = 0
      rw [show e1 i = 0 from (good_e1 m p).frz i hi,show e2 i = 0 from (good_e2 m p).frz i hi,add_zero]
    · intro i hi; change (Bg m p *ᵥ (e1+e2)) i = 0
      rw [mulVec_add,Pi.add_apply]
      rw [show (Bg m p *ᵥ e1) i = 0 from (good_e1 m p).ker i hi,
        show (Bg m p *ᵥ e2) i = 0 from (good_e2 m p).ker i hi,add_zero]
  have p1 : pos (2*m) = 2*m := max_eq_left (by omega)
  have p2 : pos (-(2*m)) = 0 := max_eq_right (by omega)
  apply hmv.trans'
  apply moves_nil_of_loop hg _ _ _ u hu ht
  · intro i; fin_cases i <;> simp [st,e1,e2]
  · intro i; fin_cases i <;> simp [ctrl,st,e1,e2]
  · intro i; fin_cases i <;> simp [ctrl,st,e1,e2,SInc,budget,Bg,Fin.sum_univ_succ,p1,p2] <;> omega
end
end Persistent.Gen
