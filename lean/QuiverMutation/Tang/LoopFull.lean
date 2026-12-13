import QuiverMutation.Tang.LoopGate

/-!
# Genuine mutation loops must cross the zero slice

Realize labels (index, support of its row) by partial flips on the quotient of
all words by the elementary moves. These permutations give a flat labelling
which detects every nontrivial loop, with no Coxeter/cubical library needed.
-/
namespace Tang.LoopGate
open QuiverMutation Matrix Restoring IceSlice
variable {ι : Type*} [DecidableEq ι] {B C : Matrix ι ι ℤ}

private lemma endpoint (hC : GIsSkew C) {u v : List ι} (h : Moves C u v) :
    gmutateSeq u C = gmutateSeq v C := by
  induction h with
  | rel a b h =>
    cases h with
    | cancel p q k => simp only [gmutateSeq_append,gmutateSeq_cons,gmutate_gmutate]
    | comm p q k j hz =>
      by_cases he : k = j
      · subst j; rfl
      have hz' : gmutateSeq p C j k = 0 := by rw [hC.gmutateSeq p k j,hz,neg_zero]
      simp only [gmutateSeq_append,gmutateSeq_cons,gmutate_comm he hz hz']
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def devRel (C : Matrix ι ι ℤ) : Setoid (List ι) where
  r := Moves C
  iseqv := ⟨Moves.refl' C, Moves.symm', Moves.trans'⟩

private abbrev Dev (C : Matrix ι ι ℤ) := Quotient (devRel C)
private abbrev liftAt (C : Matrix ι ι ℤ) (w : List ι) : Dev C := Quotient.mk (devRel C) w

private def Zeros (D A : Matrix ι ι ℤ) (k : ι) := ∀ i, D k i = 0 ↔ A k i = 0

private noncomputable def flip (hC : GIsSkew C) (D : Matrix ι ι ℤ) (k : ι) : Dev C → Dev C := by
  classical
  refine Quotient.lift (fun w => liftAt C (if Zeros D (gmutateSeq w C) k then w++[k] else w)) ?_
  intro u v huv
  change Moves C u v at huv
  dsimp only
  rw [endpoint hC huv]
  split
  · exact Quotient.sound (huv.append_right _)
  · exact Quotient.sound huv

open scoped Classical in
private lemma flip_at (hC : GIsSkew C) (D : Matrix ι ι ℤ) (k : ι) (w : List ι) :
    flip hC D k (liftAt C w) = (if Zeros D (gmutateSeq w C) k then liftAt C (w++[k]) else liftAt C w) := by
  classical
  change liftAt C (if Zeros D (gmutateSeq w C) k then w++[k] else w) = _
  split <;> rfl

private lemma same_flip (hC : GIsSkew C) {D A : Matrix ι ι ℤ} (k : ι) (e : Zeros D A k) :
    flip hC D k = flip hC A k := by
  funext z
  induction z using Quotient.inductionOn with
  | _ w =>
    have he : Zeros D (gmutateSeq w C) k ↔ Zeros A (gmutateSeq w C) k :=
      ⟨fun h i => (e i).symm.trans (h i), fun h i => (e i).trans (h i)⟩
    rw [flip_at,flip_at]
    by_cases hh : Zeros D (gmutateSeq w C) k
    · rw [if_pos hh,if_pos (he.mp hh)]
    · rw [if_neg hh,if_neg (mt he.mpr hh)]

private lemma flip_inv (hC : GIsSkew C) (D : Matrix ι ι ℤ) (k : ι) :
    Function.Involutive (flip hC D k) := by
  classical
  intro z
  induction z using Quotient.inductionOn with
  | _ w =>
    rw [flip_at]
    by_cases h : Zeros D (gmutateSeq w C) k
    · have h' : Zeros D (gmutateSeq (w++[k]) C) k := by
        intro i; simpa [gmutateSeq_append] using h i
      rw [if_pos h,flip_at, if_pos h']
      apply Quotient.sound
      change Moves C _ _
      simpa using Moves.of_step (Step.cancel (B:=C) w [] k)
    · rw [if_neg h,flip_at, if_neg h]

private lemma flip_slide (hC : GIsSkew C) {D : Matrix ι ι ℤ} {i j : ι}
    (he : i ≠ j) (h0 : D i j = 0) (w : List ι) (hi : Zeros D (gmutateSeq w C) i) :
    Zeros D (gmutateSeq (w++[i]) C) j ↔ Zeros D (gmutateSeq w C) j := by
  have hz : gmutateSeq w C j i = 0 := by rw [hC.gmutateSeq w i j,(hi j).mp h0,neg_zero]
  simp only [Zeros,gmutateSeq_append,gmutateSeq_cons,gmutateSeq_nil,gmutate_row_of_zero he hz]

private lemma flip_comm (hC : GIsSkew C) {D : Matrix ι ι ℤ} {i j : ι}
    (he : i ≠ j) (h0 : D i j = 0) (h1 : D j i = 0) (z : Dev C) :
    flip hC D i (flip hC D j z) = flip hC D j (flip hC D i z) := by
  classical
  induction z using Quotient.inductionOn with
  | _ w =>
    rw [flip_at,flip_at (k:=i)]
    by_cases hi : Zeros D (gmutateSeq w C) i <;> by_cases hj : Zeros D (gmutateSeq w C) j
    · rw [if_pos hj,if_pos hi, flip_at,flip_at, if_pos ((flip_slide hC he.symm h1 w hj).mpr hi),
        if_pos ((flip_slide hC he h0 w hi).mpr hj)]
      apply Quotient.sound
      change Moves C _ _
      simpa using Moves.of_step (Step.comm (B:=C) w [] j i ((hj i).mp h1))
    · rw [if_neg hj,if_pos hi,flip_at,if_pos hi,flip_at,if_neg (mt (flip_slide hC he h0 w hi).mp hj)]
    · rw [if_pos hj,if_neg hi,flip_at,if_neg (mt (flip_slide hC he.symm h1 w hj).mp hi),flip_at,if_pos hj]
    · rw [if_neg hj,if_neg hi,flip_at,flip_at,if_neg hi,if_neg hj]

private noncomputable def tag (hC : GIsSkew C) : Edge ι (Equiv.Perm (Dev C)) :=
  fun D k => ⟨flip hC D k,flip hC D k,flip_inv hC D k,flip_inv hC D k⟩

private lemma tag_flat (hC : GIsSkew C) (hB : GIsSkew B) : Flat (tag hC) B := by
  constructor
  · intro D hD i
    ext z
    change flip hC D i (flip hC (gmutate i D) i z) = z
    rw [same_flip hC i (D:=gmutate i D) (A:=D) (fun k => by simp)]
    exact flip_inv hC D i z
  · intro D hD i j he h0
    have hsk : GIsSkew D := by obtain ⟨a,rfl⟩ := hD; exact hB.gmutateSeq a
    have h1 : D j i = 0 := by rw [hsk i j,h0,neg_zero]
    ext z
    change flip hC D i (flip hC (gmutate i D) j z) = flip hC D j (flip hC (gmutate j D) i z)
    rw [same_flip hC j (D:=gmutate i D) (A:=D) (fun k => by rw [gmutate_row_of_zero he h1]),
        same_flip hC i (D:=gmutate j D) (A:=D) (fun k => by rw [gmutate_row_of_zero he.symm h0])]
    exact flip_comm hC he h0 h1 z

private lemma tag_act (hC : GIsSkew C) (w u : List ι) :
    (path (tag hC) (gmutateSeq u C) w)⁻¹ (liftAt C u) = liftAt C (u++w) := by
  induction w generalizing u with
  | nil => simp [path]
  | cons k w ih =>
    rw [path,_root_.mul_inv_rev,Equiv.Perm.mul_apply]
    have e : (tag hC (gmutateSeq u C) k)⁻¹ (liftAt C u) = liftAt C (u++[k]) := by
      change flip hC (gmutateSeq u C) k (liftAt C u) = liftAt C (u++[k])
      rw [flip_at, if_pos (show Zeros _ _ _ from fun i => Iff.rfl)]
    rw [e]
    simpa [gmutateSeq_append] using ih (u++[k])

variable [Fintype ι] {f : ι} {s : St ι}

/-- Every labelled returning word nontrivial modulo cancellation and commuting
squares visits a matrix at which the entire kernel vanishes in coordinate f. -/
theorem genuine_loop_hits_zero (hu : Universal s.B f)
    (hs : Good (fun _ => True) s) (hz : ZeroAt s.B f)
    (hv : s.v f = 0) (hp : ∀ i, i ≠ f → 0 < s.v i) (hi : ∀ k, Inc s k)
    (hn : ∃ a, a ≠ f) (hc : Reach s.B C) (w : List ι) (hw : gmutateSeq w C = C)
    (hne : ¬ Moves C w []) : ∃ a b : List ι, w = a++b ∧ ZeroAt (gmutateSeq a C) f := by
  have hC : GIsSkew C := by obtain ⟨a,rfl⟩ := hc; exact hs.skew.gmutateSeq a
  apply loop_hits_zero (tag_flat hC hs.skew) hu hs hz hv hp hi hn hc w hw
  intro h
  apply hne
  have e := tag_act hC w []
  simp only [gmutateSeq_nil,h,inv_one,Equiv.Perm.one_apply,List.nil_append] at e
  exact Quotient.exact e.symm

end Tang.LoopGate
#print axioms Tang.LoopGate.genuine_loop_hits_zero
