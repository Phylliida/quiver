import QuiverMutation.Seven.Deletion

/-! Cut a chordless cycle at a distinguished vertex `p`. The other vertices
are `f 0,...,f d`. Only the restriction of `f` to that interval matters. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n d : ℕ} {B : Mat n} {p : Fin n} {f : ℕ → Fin n}

structure Arc (B : Mat n) (p : Fin n) (f : ℕ → Fin n) (d : ℕ) : Prop where
  len : 0 < d
  off : ∀ i, i ≤ d → f i ≠ p
  inj : ∀ i j, i < j → j ≤ d → f i ≠ f j
  edge : ∀ i, i < d → B (f i) (f (i+1)) ≠ 0
  chord : ∀ i j, i+2 ≤ j → j ≤ d → B (f i) (f j) = 0
  left : B p (f 0) ≠ 0
  right : B p (f d) ≠ 0
  mid : ∀ i, 0 < i → i < d → B p (f i) = 0

def rim (p : Fin n) (f : ℕ → Fin n) (d : ℕ) (i : Fin (d+2)) : Fin n :=
  if i.val = 0 then p else f (i.val-1)

@[simp] lemma rim_zero : rim p f d 0 = p := by simp [rim]
@[simp] lemma rim_succ {i : ℕ} (h : i+1 < d+2) : rim p f d ⟨i+1,h⟩ = f i := by simp [rim]

lemma rim_cases (i : Fin (d+2)) : i = 0 ∨ ∃ a, ∃ ha : a+1 < d+2, i = ⟨a+1,ha⟩ := by
  rcases i with ⟨_|i,hi⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,hi,rfl⟩

lemma rim_rot (i : Fin (d+2)) : (finRotate _ i).val = if i.val = d+1 then 0 else i.val+1 :=
  rot_val' (by omega) _

lemma rim_edges (R : ℤ → Prop) :
    (∀ i, R (B (rim p f d i) (rim p f d (finRotate _ i)))) ↔
      R (B p (f 0)) ∧ (∀ i, i < d → R (B (f i) (f (i+1)))) ∧ R (B (f d) p) := by
  have a : finRotate (d+2) 0 = ⟨1,by omega⟩ := Fin.ext (by rw [rim_rot];simp)
  have b (i : ℕ) (h : i < d) : finRotate (d+2) ⟨i+1,by omega⟩ = ⟨i+2,by omega⟩ :=
    Fin.ext (by rw [rim_rot];simp;omega)
  have c : finRotate (d+2) ⟨d+1,by omega⟩ = 0 := Fin.ext (by rw [rim_rot];simp)
  constructor
  · intro h
    refine ⟨?_,fun i hi => ?_,?_⟩
    · simpa only [a,rim_zero,rim_succ] using h 0
    · simpa only [b i hi,rim_succ] using h ⟨i+1,by omega⟩
    · simpa only [c,rim_succ,rim_zero] using h ⟨d+1,by omega⟩
  · rintro ⟨h0,h,hd⟩ i
    rcases rim_cases i with rfl|⟨j,hj,rfl⟩
    · rw [a,rim_zero];exact h0
    rcases Nat.lt_or_ge j d with ht|ht
    · rw [b j ht,rim_succ,rim_succ]; exact h j ht
    · obtain rfl : j = d := by omega
      rw [c,rim_succ,rim_zero];exact hd

lemma Arc.cycle (a : Arc B p f d) (sk : IsSkew B) : IsChordlessCycle B (rim p f d) := by
  have dl := a.len
  refine ⟨by omega, ?_, (rim_edges (· ≠ 0)).mpr ⟨a.left,a.edge,?_⟩, ?_⟩
  · intro i j h
    rcases rim_cases i with rfl|⟨i,hi,rfl⟩ <;> rcases rim_cases j with rfl|⟨j,hj,rfl⟩ <;>
      simp only [rim_zero,rim_succ] at h
    · rfl
    · exact absurd h.symm (a.off j (by omega))
    · exact absurd h (a.off i (by omega))
    · rcases lt_trichotomy i j with e|e|e
      · exact absurd h (a.inj _ _ e (by omega))
      · subst j; rfl
      · exact absurd h.symm (a.inj _ _ e (by omega))
  · rw [sk];exact neg_ne_zero.mpr a.right
  · intro i j ne hi hj
    have h1 : i.val ≠ j.val := fun e => ne (Fin.ext e)
    have h2 : j.val ≠ (finRotate _ i).val := fun e => hi (Fin.ext e)
    have h3 : i.val ≠ (finRotate _ j).val := fun e => hj (Fin.ext e)
    rw [rim_rot] at h2 h3
    unfold rim
    split_ifs with u v
    · omega
    · exact a.mid _ (by split at h2 <;> omega) (by split at h3 <;> omega)
    · rw [sk, a.mid _ (by split at h3 <;> omega) (by split at h2 <;> omega),neg_zero]
    · rcases lt_or_gt_of_ne h1 with ht|ht
      · exact a.chord _ _ (by split at h2 <;> omega) (by omega)
      · rw [sk,a.chord _ _ (by split at h3 <;> omega) (by omega),neg_zero]

lemma Arc.rev (a : Arc B p f d) (sk : IsSkew B) : Arc B p (fun i => f (d-i)) d := by
  refine ⟨a.len,fun i _ => a.off _ (by omega),fun i j h l => (a.inj _ _ (by omega) (by omega)).symm,
    ?_,?_,by simpa using a.right,by simpa using a.left,fun i h l => a.mid _ (by omega) (by omega)⟩
  · intro i h;rw [sk,show d-i=d-(i+1)+1 by omega];exact neg_ne_zero.mpr (a.edge _ (by omega))
  · intro i j h l;rw [sk,a.chord _ _ (by omega) (by omega),neg_zero]

lemma arc_of_cycle (sk : IsSkew B) {w : Fin (d+2) → Fin n} (h : IsChordlessCycle B w)
    (h0 : w 0 = p) : ∃ f, Arc B p f d ∧ rim p f d = w := by
  have dl : 0 < d := by have := h.three; omega
  subst p
  have L : 0 < d+2 := by omega
  let f (i : ℕ) := zz w L (i+1)
  have eq : rim (w 0) f d = w := by
    funext i; rcases rim_cases i with rfl|⟨i,hi,rfl⟩
    · exact rim_zero
    · rw [rim_succ];exact zz_lt L hi
  have e := (rim_edges (B := B) (p := w 0) (f := f) (d := d) (· ≠ 0)).mp (by rw [eq];exact h.adj)
  refine ⟨f,⟨dl,?_,?_,e.2.1,?_,e.1,?_,?_⟩,eq⟩
  · intro i hi; dsimp [f];rw [zz_lt L (by omega)]; intro z;have := congrArg Fin.val (h.inj z);simp at this
  · intro i j hij hj;exact zz_ne' L h.inj (a := i+1) (b := j+1) (by omega) (by omega) (by omega)
  · intro i j hij hj;exact zz_nonadj L h (a := i+1) (b := j+1) (by omega) (by omega) (by omega)
  · rw [sk]; exact neg_ne_zero.mpr e.2.2
  · intro i hi hd
    have a := zz_nonadj L h (a := 0) (b := i+1) (by omega) (by omega) (by omega)
    rw [zz_lt L L] at a;exact a

end QuiverMutation.Seven
