import QuiverMutation.Restoring.Moves
import QuiverMutation.PolyArea.Mutation

/-!
# Persistence under activating zero coordinates

Real-valued kernel transport. If a grading is positive on the controls and zero
on the links throughout the control orbit, and each link sees a control, then
it is nonnegative on the full ordinary orbit. Returning to zero on all links
forces a control word up to elementary moves. See IRRATIONAL.md §4.
-/
namespace Persistent
open QuiverMutation QuiverMutation.PolyArea Matrix Tang Restoring
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure RS (ι : Type*) where
  B : Matrix ι ι ℤ
  v : ι → ℝ

def h (s : RS ι) (k : ι) : ℝ := ∑ j, (pos (s.B k j) : ℝ) * s.v j

def step (s : RS ι) (k : ι) : RS ι := ⟨gmutate k s.B, rtransport s.B k s.v⟩
def walk (s : RS ι) (w : List ι) : RS ι := ⟨gmutateSeq w s.B,rtransportSeq w s.B s.v⟩

structure OK (s : RS ι) : Prop where
  sk : GIsSkew s.B
  ev : ∀ i j, Even (s.B i j)
  ker : IsKerR s.B s.v

def nn (s : RS ι) := ∀ i, 0 ≤ s.v i
def inc (s : RS ι) (k : ι) := 2 * s.v k ≤ h s k
variable {s : RS ι} {k j : ι}
@[simp] lemma step_B (s : RS ι) (k : ι) : (step s k).B = gmutate k s.B := rfl
@[simp] lemma step_self (s : RS ι) (k : ι) : (step s k).v k = h s k - s.v k := by simp [step,rtransport,h]
lemma step_ne (s : RS ι) (he : j ≠ k) : (step s k).v j = s.v j := by simp [step,rtransport,he]
@[simp] lemma nil (s : RS ι) : walk s [] = s := rfl
@[simp] lemma cons (s : RS ι) (k : ι) (w : List ι) : walk s (k::w) = walk (step s k) w := rfl
lemma app (s : RS ι) (w u : List ι) : walk s (w++u) = walk (walk s w) u := by
  induction w generalizing s <;> simp [*]

omit [DecidableEq ι] in
lemma neg_h (hs : OK s) (k : ι) : h s k = ∑ j, (pos (-s.B k j) : ℝ) * s.v j := by
  rw [← sub_eq_zero, h, ← Finset.sum_sub_distrib, ← hs.ker k]
  apply Finset.sum_congr rfl
  intro j _; rw [← sub_mul, ← Int.cast_sub, pos_sub_pos_neg]

lemma h_step (hs : OK s) (k : ι) : h (step s k) k = h s k := by
  rw [neg_h hs k,h]
  apply Finset.sum_congr rfl
  intro j _; by_cases he : j = k
  · subst j; simp [hs.sk.diag]
  · rw [step_B,gmutate_apply_left,step_ne _ he]

lemma ok_step (hs : OK s) (k : ι) : OK (step s k) := by
  refine ⟨hs.sk.gmutate k, ?_, ?_⟩
  · intro i j; rw [step_B,gmutate_apply]; split
    · exact (hs.ev i j).neg
    · exact (hs.ev i j).add (even_corr (hs.ev i k))
  intro i
  by_cases ei : i = k
  · subst i
    have hc := hs.ker k
    rw [← neg_zero, ← hc, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases ej : j = k
    · subst j; simp [hs.sk.diag]
    · simp [step_ne _ ej]
  let a := (s.B i k : ℝ); let b := (pos (-s.B i k) : ℝ)
  have eq : ∀ j, ((step s k).B i j : ℝ) * (step s k).v j =
      ((s.B i j : ℝ) * s.v j + a * ((pos (s.B k j) : ℝ) * s.v j) +
      b * ((s.B k j : ℝ) * s.v j)) - (if j = k then a * h s k else 0) := by
    intro j; by_cases ej : j = k
    · subst j; simp [step_self,hs.sk.diag,a]; ring
    · rw [step_B,gmutate_apply_of_ne ei ej,corr_eq',step_ne _ ej,if_neg ej]
      push_cast; dsimp [a,b]; ring
  simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs.ker i, hs.ker k, Finset.sum_ite_eq',Finset.mem_univ, if_true]
  unfold h; ring

lemma ok_walk (hs : OK s) (w : List ι) : OK (walk s w) := by
  induction w generalizing s with
  | nil => exact hs
  | cons k w ih => exact ih (ok_step hs k)

lemma twice (hs : OK s) (k : ι) : step (step s k) k = s := by
  have he : (step (step s k) k).v = s.v := by
    funext i; by_cases h : i = k
    · subst i; rw [step_self,h_step hs,step_self]; ring
    · rw [step_ne _ h,step_ne _ h]
  exact (show ∀ t : RS ι, t.B = s.B → t.v = s.v → t = s by
    rintro ⟨_,_⟩ rfl rfl; rfl) _ (by simp) he

lemma h_zero (s : RS ι) (he : k ≠ j) (hz : s.B j k = 0) : h (step s k) j = h s j := by
  unfold h; apply Finset.sum_congr rfl; intro i _
  rw [step_B,gmutate_row_of_zero he hz]
  by_cases e : i=k
  · simp [e,hz]
  · rw [step_ne _ e]

lemma commute (hs : OK s) (he : k ≠ j) (hz : s.B k j = 0) :
    step (step s k) j = step (step s j) k := by
  have hz' : s.B j k = 0 := by rw [hs.sk k j,hz,neg_zero]
  have heq : (step (step s k) j).v = (step (step s j) k).v := by
    funext i
    by_cases e : i=k
    · subst i; rw [step_ne _ he,step_self,step_self,h_zero _ he.symm hz,step_ne _ he]
    by_cases e' : i=j
    · subst i; rw [step_self,h_zero _ he hz',step_ne _ he.symm,step_ne _ he.symm,step_self]
    rw [step_ne _ e',step_ne _ e,step_ne _ e,step_ne _ e']
  have eB : (step (step s k) j).B = (step (step s j) k).B := gmutate_comm he hz hz'
  exact (show ∀ t r : RS ι, t.B = r.B → t.v = r.v → t = r by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ eB heq

omit [DecidableEq ι] in
lemma lower (hs : OK s) (hn : nn s) (hz : s.B k j ≠ 0) : 2 * s.v j ≤ h s k := by
  have hh : (2:ℝ) ≤ |(s.B k j : ℝ)| := by exact_mod_cast two_le_abs_of_even (hs.ev k j) hz
  apply le_trans (mul_le_mul_of_nonneg_right hh (hn j))
  rcases le_total 0 (s.B k j) with e|e
  · rw [abs_of_nonneg (by exact_mod_cast e)]
    have hh' := Finset.single_le_sum (f:=fun a => (pos (s.B k a) : ℝ) * s.v a)
      (fun a _ => mul_nonneg (by exact_mod_cast pos_nonneg _) (hn a)) (Finset.mem_univ j)
    dsimp only at hh'
    rwa [pos_of_nonneg e] at hh'
  · rw [neg_h hs,abs_of_nonpos (by exact_mod_cast e)]
    have hh' := Finset.single_le_sum (f:=fun a => (pos (-s.B k a) : ℝ) * s.v a)
      (fun a _ => mul_nonneg (by exact_mod_cast pos_nonneg _) (hn a)) (Finset.mem_univ j)
    dsimp only at hh'
    rwa [pos_of_nonneg (neg_nonneg.mpr e),Int.cast_neg] at hh'

inductive Up : RS ι → List ι → Prop
  | nil (t : RS ι) : Up t []
  | snoc {t : RS ι} {w : List ι} {i : ι} : Up t w → inc (walk t w) i → Up t (w ++ [i])

lemma one_up (hu : inc s k) (j : ι) : s.v j ≤ (step s k).v j := by
  by_cases e : j=k
  · subst j; rw [step_self]; unfold inc at hu; linarith
  · exact (step_ne _ e).ge

lemma mono_up {w : List ι} (hu : Up s w) (j : ι) : s.v j ≤ (walk s w).v j := by
  induction hu with
  | nil => exact le_rfl
  | snoc _ hi ih => rw [app]; exact ih.trans (one_up hi j)

/-- Once a link is fired, call the remaining tail legal when it is nondecreasing.
An appended decrease can either cancel or pass through this entire tail. -/
lemma bubble_up {w : List ι} (hs : OK s) (hn : nn s) (hu : Up s w)
    (k : ι) (hd : ¬ inc (walk s w) k) :
    (∃ u, Up s u ∧ Moves s.B (w++[k]) u ∧ walk s u = step (walk s w) k) ∨
    (¬ inc s k ∧ Moves s.B (w++[k]) (k::w) ∧
      walk (step s k) w = step (walk s w) k ∧ Up (step s k) w) := by
  induction hu with
  | nil => exact .inr ⟨hd,Moves.refl' _ _,rfl,Up.nil _⟩
  | @snoc p j hu hj ih =>
    rw [app,cons,nil] at hd ⊢
    have hs' := ok_walk hs p
    by_cases e : j=k
    · subst j
      left; refine ⟨p, hu, ?_, (twice hs' k).symm⟩
      simpa using Moves.of_step (Step.cancel (B:=s.B) p [] k)
    have hj' : ¬ 2*(step (walk s p) j).v j < h (step (walk s p) j) j := by
      rw [h_step hs',step_self]; unfold inc at hj; linarith
    have hnn : nn (step (walk s p) j) := fun i => (hn i).trans ((mono_up hu i).trans (one_up hj i))
    have hz : (walk s p).B j k = 0 := by
      by_contra hne
      have h1 : (step (walk s p) j).B j k ≠ 0 := by simpa using hne
      have h2 : (step (walk s p) j).B k j ≠ 0 := by rw [(ok_step hs' j).sk j k]; exact neg_ne_zero.mpr h1
      unfold inc at hd
      linarith [lower (ok_step hs' j) hnn h1, lower (ok_step hs' j) hnn h2]
    have hz' : (walk s p).B k j = 0 := by rw [hs'.sk j k,hz,neg_zero]
    have hd' : ¬ inc (walk s p) k := by
      unfold inc at hd ⊢; rwa [step_ne _ (Ne.symm e),h_zero _ e hz'] at hd
    have hm : Moves s.B (p++[j]++[k]) (p++[k]++[j]) := by
      simpa using Moves.of_step (Step.comm (B:=s.B) p [] j k hz)
    have back : ∀ r, r = step (walk s p) k → inc r j := by
      rintro _ rfl; unfold inc; rw [step_ne _ e,h_zero _ (Ne.symm e) hz]; exact hj
    rw [commute hs' e hz]
    rcases ih hd' with ⟨u,hup,hmv,ht⟩|⟨hdec,hmv,ht,hup⟩
    · exact .inl ⟨u++[j], .snoc hup (back _ ht), hm.trans' (hmv.append_right _),
        by rw [app,ht]; rfl⟩
    · right
      refine ⟨hdec,hm.trans' (hmv.append_right _),?_,.snoc hup (back _ ht)⟩
      rw [app,ht]; rfl

def Live (a : ι → Prop) (s : RS ι) : Prop :=
  (∀ i, a i → 0 < s.v i) ∧ (∀ i, ¬ a i → s.v i = 0 ∧ 0 < h s i)

def On (a : ι → Prop) (w : List ι) := ∀ i ∈ w, a i

omit [DecidableEq ι] [Fintype ι] in
lemma on_snoc {a : ι → Prop} {w : List ι} (hw : On a w) (hi : a k) : On a (w++[k]) := by
  intro i him; simp only [List.mem_append,List.mem_singleton] at him
  rcases him with h|rfl
  · exact hw i h
  · exact hi

omit [DecidableEq ι] in
lemma live_nn {a : ι → Prop} (hl : Live a s) : nn s := by
  intro i; by_cases e : a i
  · exact (hl.1 i e).le
  · exact (hl.2 i e).1.ge

lemma sorted {a : ι → Prop} (hs : OK s) (hl : ∀ w, On a w → Live a (walk s w)) (w : List ι) :
    ∃ p u, On a p ∧ Up (walk s p) u ∧ Moves s.B w (p++u) ∧ walk s w = walk (walk s p) u := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],[],by simp [On],Up.nil _,Moves.refl' _ _,rfl⟩
  | append_singleton w k ih =>
    obtain ⟨p,u,hp,hu,hm,he⟩ := ih
    rw [app,he,cons,nil]
    by_cases hi : inc (walk (walk s p) u) k
    · exact ⟨p,u++[k],hp,Up.snoc hu hi,by simpa using hm.append_right [k],by rw [app]; rfl⟩
    have ht := hl p hp
    have hm' : Moves s.B (w++[k]) (p++(u++[k])) := by simpa using hm.append_right [k]
    rcases bubble_up (ok_walk hs p) (live_nn ht) hu k hi with ⟨v,hv,hmv,hev⟩|⟨hd,hmv,hev,hv⟩
    · exact ⟨p,v,hp,hv,hm'.trans' (hmv.append_left _),hev.symm⟩
    · have hk : a k := by
        by_contra hn; apply hd; unfold inc; rw [(ht.2 k hn).1]; linarith [(ht.2 k hn).2]
      refine ⟨p++[k],u,on_snoc hp hk,by rw [app]; exact hv,?_,?_⟩
      · simpa using hm'.trans' (hmv.append_left p)
      · rw [app _ p]; exact hev.symm

lemma up_links {a : ι → Prop} (ha : ∀ w, On a w → Live a (walk s w)) {u : List ι} (hu : Up s u)
    (hz : ∀ i, ¬ a i → (walk s u).v i = 0) : On a u := by
  have hl : Live a s := ha [] (by simp [On])
  induction hu with
  | nil => simp [On]
  | @snoc p i hpre hi ih =>
    have hz' : ∀ j, ¬ a j → (walk s p).v j = 0 := by
      intro j hj
      have he := hz j hj; rw [app,cons,nil] at he
      exact le_antisymm ((one_up hi j).trans he.le) (((hl.2 j hj).1).ge.trans (mono_up hpre j))
    apply on_snoc (ih hz')
    by_contra hni
    have he := hz i hni; rw [app,cons,nil,step_self,hz' i hni,sub_zero] at he
    exact (ha p (ih hz')).2 i hni |>.2.ne' <| he

theorem lifting {a : ι → Prop} (hs : OK s) (hl : ∀ w, On a w → Live a (walk s w)) (w : List ι) :
    nn (walk s w) ∧ ((∀ i, ¬ a i → (walk s w).v i = 0) →
    ∃ u, On a u ∧ Moves s.B w u ∧ walk s w = walk s u) := by
  obtain ⟨p,u,hp,hu,hm,he⟩ := sorted hs hl w
  rw [he]
  refine ⟨fun i => (live_nn (hl p hp) i).trans (mono_up hu i), fun hz => ⟨p++u,?_,hm,(app _ _ _).symm⟩⟩
  have hcat : ∀ l, On a l → On a (p++l) := fun l h i hi => (List.mem_append.mp hi).elim (hp i) (h i)
  apply hcat
  exact up_links (fun l h => by rw [← app]; exact hl _ (hcat l h)) hu hz
end
end Persistent
#print axioms Persistent.lifting
