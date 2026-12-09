import QuiverMutation.FZCount.Recursion

/-!
# FZCOUNT, disconnected quivers: `N(Q₁ ⊔ Q₂) = N(Q₁) · N(Q₂)`

`e : Fin a ⊕ Fin b ≃ Fin n` splits the vertices of a skew-symmetric upper labelled `Q` into two parts with no
arrows between them. Every seed of `Q` is block diagonal with blocks the seeds of the two parts along the
sub-paths (`isBlock_seedOf`), so its set of `c`-vectors is the disjoint union of the embedded sets of the
blocks (`colset_eq_union`). Hence **`NQ_split`**: `NQ Q = NQ Q₁ · NQ Q₂`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

variable {n a b : ℕ}

/-- `t` is block diagonal with blocks `t₁`, `t₂` (in both `B` and `C`). -/
structure IsBlock (e : Fin a ⊕ Fin b ≃ Fin n) (t : Seed n) (t1 : Seed a) (t2 : Seed b) : Prop where
  B1 : ∀ x x', t.B (e (.inl x)) (e (.inl x')) = t1.B x x'
  B2 : ∀ y y', t.B (e (.inr y)) (e (.inr y')) = t2.B y y'
  B12 : ∀ x y, t.B (e (.inl x)) (e (.inr y)) = 0
  B21 : ∀ x y, t.B (e (.inr y)) (e (.inl x)) = 0
  C1 : ∀ x x', t.C (e (.inl x)) (e (.inl x')) = t1.C x x'
  C2 : ∀ y y', t.C (e (.inr y)) (e (.inr y')) = t2.C y y'
  C12 : ∀ x y, t.C (e (.inl x)) (e (.inr y)) = 0
  C21 : ∀ x y, t.C (e (.inr y)) (e (.inl x)) = 0

lemma IsBlock.swap {e : Fin a ⊕ Fin b ≃ Fin n} {t : Seed n} {t1 : Seed a} {t2 : Seed b}
    (h : IsBlock e t t1 t2) : IsBlock ((Equiv.sumComm (Fin b) (Fin a)).trans e) t t2 t1 :=
  ⟨h.B2, h.B1, fun y x => h.B21 x y, fun y x => h.B12 x y, h.C2, h.C1, fun y x => h.C21 x y,
    fun y x => h.C12 x y⟩

lemma IsBlock.mutate_inl {e : Fin a ⊕ Fin b ≃ Fin n} {t : Seed n} {t1 : Seed a} {t2 : Seed b}
    (h : IsBlock e t t1 t2) (x : Fin a) : IsBlock e (t.mutate (e (.inl x))) (t1.mutate x) t2 := by
  have hne : ∀ y, e (.inr y) ≠ e (.inl x) := fun y h' => by simpa using e.injective h'
  have hinj : ∀ x1, e (.inl x1) = e (.inl x) ↔ x1 = x := fun x1 => by simp
  constructor
  · intro x1 x2
    simp only [Seed.mutate, QuiverMutation.mutate, hinj, h.B1]
  · intro y1 y2
    simp only [Seed.mutate, QuiverMutation.mutate, hne, false_or, if_false, h.B2, h.B21, pos, neg_zero,
      max_self, zero_mul, add_zero, sub_zero]
  · intro x1 y
    simp only [Seed.mutate, QuiverMutation.mutate, hne, or_false, h.B12, h.B12 x y, neg_zero]
    split_ifs <;> simp [pos]
  · intro x1 y
    simp only [Seed.mutate, QuiverMutation.mutate, hne, false_or, h.B21, neg_zero]
    split_ifs <;> simp [pos]
  · intro x1 x2
    simp only [Seed.mutate, hinj, h.C1, h.B1]
  · intro y1 y2
    simp only [Seed.mutate, hne, if_false, h.C2, h.B12, pos, neg_zero, max_self, mul_zero, add_zero,
      sub_zero]
  · intro x1 y
    simp only [Seed.mutate, hne, if_false, h.C12, h.B12, pos, neg_zero, max_self, mul_zero, add_zero,
      sub_zero]
  · intro x1 y
    simp only [Seed.mutate, h.C21]
    split_ifs <;> simp [pos]

lemma IsBlock.mutate_inr {e : Fin a ⊕ Fin b ≃ Fin n} {t : Seed n} {t1 : Seed a} {t2 : Seed b}
    (h : IsBlock e t t1 t2) (y : Fin b) : IsBlock e (t.mutate (e (.inr y))) t1 (t2.mutate y) := by
  have hee : (Equiv.sumComm (Fin a) (Fin b)).trans ((Equiv.sumComm (Fin b) (Fin a)).trans e) = e := by
    ext s; cases s <;> rfl
  have h1 := h.swap.mutate_inl y
  have he' : ((Equiv.sumComm (Fin b) (Fin a)).trans e) (Sum.inl y) = e (Sum.inr y) := rfl
  rw [he'] at h1
  have h2 := h1.swap
  rw [hee] at h2
  exact h2

/-- The sub-path in the left part. -/
def leftP (e : Fin a ⊕ Fin b ≃ Fin n) (p : List (Fin n)) : List (Fin a) :=
  p.filterMap fun k => (e.symm k).getLeft?

/-- The sub-path in the right part. -/
def rightP (e : Fin a ⊕ Fin b ≃ Fin n) (p : List (Fin n)) : List (Fin b) :=
  p.filterMap fun k => (e.symm k).getRight?

/-- **Seeds of a split quiver are block diagonal.** -/
theorem isBlock_seedOf (e : Fin a ⊕ Fin b ≃ Fin n) {Q : Mat n} (hQ : IsSkew Q)
    (h0 : ∀ x y, Q (e (.inl x)) (e (.inr y)) = 0) (p : List (Fin n)) :
    IsBlock e (seedOf Q p) (seedOf (Q.submatrix (e ∘ .inl) (e ∘ .inl)) (leftP e p))
      (seedOf (Q.submatrix (e ∘ .inr) (e ∘ .inr)) (rightP e p)) := by
  induction p using List.reverseRecOn with
  | nil =>
    have hne : ∀ x y, e (.inl x) ≠ e (.inr y) := fun x y h => by simpa using e.injective h
    simp only [leftP, rightP, List.filterMap_nil, seedOf_nil]
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, h0, fun x y => by show Q _ _ = 0; rw [hQ, h0, neg_zero], ?_, ?_, ?_, ?_⟩
    · intro x x'; simp [Matrix.one_apply]
    · intro y y'; simp [Matrix.one_apply]
    · intro x y; simp [Matrix.one_apply, hne]
    · intro x y; simp [Matrix.one_apply, (hne x y).symm]
  | append_singleton p k ih =>
    rw [seedOf_snoc]
    obtain ⟨s, rfl⟩ : ∃ s, k = e s := ⟨e.symm k, by simp⟩
    rcases s with x | y
    · have h1 : leftP e (p ++ [e (.inl x)]) = leftP e p ++ [x] := by simp [leftP, List.filterMap_append]
      have h2 : rightP e (p ++ [e (.inl x)]) = rightP e p := by simp [rightP, List.filterMap_append]
      rw [h1, h2, seedOf_snoc]
      exact ih.mutate_inl x
    · have h1 : leftP e (p ++ [e (.inr y)]) = leftP e p := by simp [leftP, List.filterMap_append]
      have h2 : rightP e (p ++ [e (.inr y)]) = rightP e p ++ [y] := by simp [rightP, List.filterMap_append]
      rw [h1, h2, seedOf_snoc]
      exact ih.mutate_inr y

/-- Embedding of vectors on a part. -/
def emb1 (e : Fin a ⊕ Fin b ≃ Fin n) (v : Vec a) : Vec n := fun r => Sum.elim v 0 (e.symm r)

/-- Embedding of vectors on the other part. -/
def emb2 (e : Fin a ⊕ Fin b ≃ Fin n) (v : Vec b) : Vec n := fun r => Sum.elim 0 v (e.symm r)

lemma emb1_injective (e : Fin a ⊕ Fin b ≃ Fin n) : Function.Injective (emb1 e) := fun v w h => funext fun x => by
  have := congrFun h (e (.inl x)); simpa [emb1] using this

lemma emb2_injective (e : Fin a ⊕ Fin b ≃ Fin n) : Function.Injective (emb2 e) := fun v w h => funext fun y => by
  have := congrFun h (e (.inr y)); simpa [emb2] using this

lemma emb1_eq_emb2 (e : Fin a ⊕ Fin b ≃ Fin n) {v : Vec a} {w : Vec b} (h : emb1 e v = emb2 e w) :
    v = 0 ∧ w = 0 := by
  refine ⟨funext fun x => ?_, funext fun y => ?_⟩
  · have := congrFun h (e (.inl x)); simpa [emb1, emb2] using this
  · have := congrFun h (e (.inr y)); simpa [emb1, emb2] using this.symm

lemma IsBlock.cvec_inl {e : Fin a ⊕ Fin b ≃ Fin n} {t : Seed n} {t1 : Seed a} {t2 : Seed b}
    (h : IsBlock e t t1 t2) (x : Fin a) : t.cvec (e (.inl x)) = emb1 e (t1.cvec x) := by
  funext r
  obtain ⟨s, rfl⟩ : ∃ s, r = e s := ⟨e.symm r, by simp⟩
  rcases s with x' | y
  · simp [Seed.cvec, emb1, h.C1]
  · simp [Seed.cvec, emb1, h.C21]

lemma IsBlock.cvec_inr {e : Fin a ⊕ Fin b ≃ Fin n} {t : Seed n} {t1 : Seed a} {t2 : Seed b}
    (h : IsBlock e t t1 t2) (y : Fin b) : t.cvec (e (.inr y)) = emb2 e (t2.cvec y) := by
  funext r
  obtain ⟨s, rfl⟩ : ∃ s, r = e s := ⟨e.symm r, by simp⟩
  rcases s with x | y'
  · simp [Seed.cvec, emb2, h.C12]
  · simp [Seed.cvec, emb2, h.C2]

lemma IsBlock.colset_eq {e : Fin a ⊕ Fin b ≃ Fin n} {t : Seed n} {t1 : Seed a} {t2 : Seed b}
    (h : IsBlock e t t1 t2) :
    FZCount.colset t = (FZCount.colset t1).image (emb1 e) ∪ (FZCount.colset t2).image (emb2 e) := by
  classical
  ext v
  simp only [FZCount.colset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = e s := ⟨e.symm r, by simp⟩
    rcases s with x | y
    · exact Or.inl ⟨_, ⟨x, rfl⟩, (h.cvec_inl x).symm⟩
    · exact Or.inr ⟨_, ⟨y, rfl⟩, (h.cvec_inr y).symm⟩
  · rintro (⟨w, ⟨x, rfl⟩, rfl⟩ | ⟨w, ⟨y, rfl⟩, rfl⟩)
    · exact ⟨_, h.cvec_inl x⟩
    · exact ⟨_, h.cvec_inr y⟩

lemma leftP_append_map (e : Fin a ⊕ Fin b ≃ Fin n) (L1 : List (Fin a)) (L2 : List (Fin b)) :
    leftP e (L1.map (e ∘ .inl) ++ L2.map (e ∘ .inr)) = L1 := by
  simp [leftP, List.filterMap_append, List.filterMap_map, Function.comp_def]

lemma rightP_append_map (e : Fin a ⊕ Fin b ≃ Fin n) (L1 : List (Fin a)) (L2 : List (Fin b)) :
    rightP e (L1.map (e ∘ .inl) ++ L2.map (e ∘ .inr)) = L2 := by
  simp [rightP, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- **`N(Q₁ ⊔ Q₂) = N(Q₁) · N(Q₂)`.** -/
theorem NQ_split (e : Fin a ⊕ Fin b ≃ Fin n) {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (h0 : ∀ x y, Q (e (.inl x)) (e (.inr y)) = 0) :
    NQ Q = NQ (Q.submatrix (e ∘ .inl) (e ∘ .inl)) * NQ (Q.submatrix (e ∘ .inr) (e ∘ .inr)) := by
  classical
  set Q1 := Q.submatrix (e ∘ .inl) (e ∘ .inl)
  set Q2 := Q.submatrix (e ∘ .inr) (e ∘ .inr)
  have hB := isBlock_seedOf e hQ h0
  have hnz : ∀ p v, v ∈ colset (seedOf Q p) → v ≠ 0 := by
    intro p v hv h0'
    simp only [colset, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨c, rfl⟩ := hv
    exact (scnz_of_upper hQ hup p c).2 h0'
  -- `colset` of `Q` ↔ pairs of `colset`s of the parts
  have hiff : ∀ p p', colset (seedOf Q p) = colset (seedOf Q p') ↔
      (colset (seedOf Q1 (leftP e p)), colset (seedOf Q2 (rightP e p))) =
        (colset (seedOf Q1 (leftP e p')), colset (seedOf Q2 (rightP e p'))) := by
    intro p p'
    have mem1 : ∀ p (v : Vec a), v ∈ colset (seedOf Q1 (leftP e p)) ↔ emb1 e v ∈ colset (seedOf Q p) := by
      intro p v
      rw [(hB p).colset_eq, Finset.mem_union]
      constructor
      · intro hv; exact Or.inl (Finset.mem_image_of_mem _ hv)
      · rintro (hv | hv)
        · obtain ⟨w, hw, he⟩ := Finset.mem_image.1 hv; rwa [← emb1_injective e he]
        · exfalso
          obtain ⟨w, hw, he⟩ := Finset.mem_image.1 hv
          have h12 := emb1_eq_emb2 e he.symm
          apply hnz p (emb2 e w) (by rw [(hB p).colset_eq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
          rw [h12.2]; funext r; simp [emb2]
    have mem2 : ∀ p (v : Vec b), v ∈ colset (seedOf Q2 (rightP e p)) ↔ emb2 e v ∈ colset (seedOf Q p) := by
      intro p v
      rw [(hB p).colset_eq, Finset.mem_union]
      constructor
      · intro hv; exact Or.inr (Finset.mem_image_of_mem _ hv)
      · rintro (hv | hv)
        · exfalso
          obtain ⟨w, hw, he⟩ := Finset.mem_image.1 hv
          have h12 := emb1_eq_emb2 e he
          apply hnz p (emb1 e w) (by rw [(hB p).colset_eq]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
          rw [h12.1]; funext r; simp [emb1]
        · obtain ⟨w, hw, he⟩ := Finset.mem_image.1 hv; rwa [← emb2_injective e he]
    constructor
    · intro h
      simp only [Prod.mk.injEq]
      constructor
      · ext v; rw [mem1, mem1, h]
      · ext v; rw [mem2, mem2, h]
    · intro h
      simp only [Prod.mk.injEq] at h
      rw [(hB p).colset_eq, (hB p').colset_eq, h.1, h.2]
  have e1 : {S | ∃ p, S = colset (seedOf Q p)} = Set.range fun p => colset (seedOf Q p) := by
    ext S; exact ⟨fun ⟨p, h⟩ => ⟨p, h.symm⟩, fun ⟨p, h⟩ => ⟨p, h.symm⟩⟩
  have e2 : ∀ {k : ℕ} (R : Mat k), NQ R = (Set.range fun p => colset (seedOf R p)).ncard := by
    intro k R; rw [NQ]; congr 1; ext S; exact ⟨fun ⟨p, h⟩ => ⟨p, h.symm⟩, fun ⟨p, h⟩ => ⟨p, h.symm⟩⟩
  rw [e2 Q, ncard_range_eq _ _ hiff, e2 Q1, e2 Q2, ← Set.ncard_prod]
  congr 1
  ext ⟨S1, S2⟩
  simp only [Set.mem_range, Set.mem_prod, Prod.mk.injEq]
  constructor
  · rintro ⟨p, h1, h2⟩; exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  · rintro ⟨⟨L1, rfl⟩, ⟨L2, rfl⟩⟩
    exact ⟨L1.map (e ∘ .inl) ++ L2.map (e ∘ .inr), by rw [leftP_append_map], by rw [rightP_append_map]⟩

end QuiverMutation.FZCount
