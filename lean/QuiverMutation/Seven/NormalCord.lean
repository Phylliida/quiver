import QuiverMutation.Seven.Collapse

/-! Normalize with specified signs, with one last optional turn flip. -/
namespace QuiverMutation.Seven
variable {n : ℕ} {B : Mat n} {V : Set (Fin n)} {f : ℕ → Fin n} {d : ℕ}

def Alphabet (B : Mat n) (f : ℕ → Fin n) (d : ℕ) (a b : ℤ) :=
  ∀ s, Seen B f d s ↔ s = a ∨ s = b

lemma pair_alphabet (B : Mat n) (f : ℕ → Fin n) :
    Alphabet B f 2 (B (f 0) (f 1)) (B (f 1) (f 2)) := by
  intro s; constructor
  · rintro ⟨i,l,rfl⟩;interval_cases i <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩

lemma Cord.order_pair {a b : ℤ} (c : Cord B V f 2) (sk : IsSkew B) (ab : Alphabet B f 2 a b) :
    ∃ ks : List (Fin n), ks.length ≤ 1 ∧ Cord (mutateSeq ks B) V f 2 ∧
      Agree V B (mutateSeq ks B) ∧ mutateSeq ks B (f 0) (f 1) = a ∧ mutateSeq ks B (f 1) (f 2) = b := by
  have e : ∀ s, (s = B (f 0) (f 1) ∨ s = B (f 1) (f 2)) ↔ s = a ∨ s = b :=
    fun s => (pair_alphabet B f s).symm.trans (ab s)
  have e1 := (e a).mpr (.inl rfl)
  have e2 := (e b).mpr (.inr rfl)
  have e3 := (e _).mp (.inl (rfl : B (f 0) (f 1) = _))
  have e4 := (e _).mp (.inr (rfl : B (f 1) (f 2) = _))
  by_cases h : B (f 0) (f 1) = a ∧ B (f 1) (f 2) = b
  · exact ⟨[],by simp,c,Agree.self _ _,h⟩
  have u := isUnit_sign (c.unit 0 (by decide))
  have v := isUnit_sign (c.unit 1 (by decide))
  norm_num at u v
  have t : B (f 0) (f 1) = -B (f 1) (f 2) := by omega
  refine ⟨[f 1],by simp,c.flip sk (by decide : 0 < 1) (by decide) t,
    c.flip_base sk (by decide : 0 < 1) (by decide) t,?_⟩
  rw [mutateSeq_cons,mutateSeq_nil,mutate_apply_k_left,mutate_apply_k_right];omega

theorem Cord.normalize {a b : ℤ} (c : Cord B V f d) (sk : IsSkew B) (ab : Alphabet B f d a b) :
    ∃ ks : List (Fin n), ks.length ≤ 3*(d-2)+1 ∧ Agree V B (mutateSeq ks B) ∧
      mutateSeq ks B (f 0) (f (d-1)) = a ∧ mutateSeq ks B (f (d-1)) (f d) = b ∧
      ∀ i ∈ V, i ≠ f 0 → i ≠ f d → mutateSeq ks B (f (d-1)) i = 0 := by
  obtain ⟨q,hq,e,g,t,l,m,r,u⟩ := c.collapse sk
  obtain ⟨p,hp,s,a',b',c'⟩ := t.order_pair (mutateSeq_isSkew _ sk) (a := a) (b := b)
    (fun j => (u j).trans (ab j))
  refine ⟨q++p,by rw [List.length_append];omega,?_⟩
  rw [mutateSeq_append,←l,←m,←r]
  exact ⟨Agree.trans e a', b', c',fun i hi => s.only 1 (by decide) (by decide) i (.inl hi)⟩

lemma Cord.restrict {M : Mat n} {W U : Set (Fin n)} (c : Cord B V f d) (sub : W ⊆ V)
    (l : f 0 ∈ W) (r : f d ∈ W) (eq : Agree U B M) (inc : ∀ x, Active W f d x → x ∈ U) :
    Cord M W f d := by
  have mem (i) (hi : i ≤ d) : f i ∈ U := by
    apply inc
    rcases eq_or_ne i 0 with z|z
    · subst i;exact .inl l
    rcases hi.lt_or_eq with h|h
    · exact .inr ⟨_,by omega,h,rfl⟩
    rw [h];exact .inl r
  refine ⟨c.len,l,r,c.inj,fun i a b j => c.fresh i a b (sub j),?_,?_⟩
  · intro i hi;rw [eq (mem i hi.le) (mem _ hi),c.unit _ hi]
  · intro i a b x h u v; rw [eq (mem _ b.le) (inc _ h)]
    exact c.only i a b x (h.imp (fun h => sub h) id) u v

lemma Alphabet.transfer {M : Mat n} {a b : ℤ} (h : Alphabet B f d a b) (eq : Agree V B M)
    (inc : ∀ i, i ≤ d → f i ∈ V) : Alphabet M f d a b := by
  intro s;rw [←h];unfold Seen
  exact exists_congr fun i => and_congr_right fun hi => by rw [eq (inc _ hi.le) (inc _ hi)]
end QuiverMutation.Seven
