import QuiverMutation.ReflClass

/-!
# Mutation equivalence between quivers given with their sizes

Components of a quiver are matrices of various sizes, so we compare elements of `Σ m, Mat m`:
`HME x y` holds if some sequence of mutations of `x` is `y` reindexed along a bijection `Fin x.1 ≃ Fin y.1`.
For equal sizes this is `MutEquiv` (`hme_iff_mutEquiv`, `hme_iff_mutEquiv_cast`). It is an equivalence relation.
-/

namespace QuiverMutation

namespace GIUp

open Matrix

variable {m m' m'' : ℕ}

/-- Reindex a matrix along a bijection of index sets. -/
def reidx (e : Fin m ≃ Fin m') (A : Mat m') : Mat m := fun a b => A (e a) (e b)

@[simp] lemma reidx_apply (e : Fin m ≃ Fin m') (A : Mat m') (a b : Fin m) : reidx e A a b = A (e a) (e b) := rfl

lemma reidx_reidx (e1 : Fin m ≃ Fin m') (e2 : Fin m' ≃ Fin m'') (A : Mat m'') :
    reidx e1 (reidx e2 A) = reidx (e1.trans e2) A := rfl

lemma reidx_symm (e : Fin m ≃ Fin m') (A : Mat m') : reidx e.symm (reidx e A) = A := by
  ext a b; simp

lemma reidx_perm (π : Equiv.Perm (Fin m)) (A : Mat m) : reidx π A = relabel π A := rfl

lemma reidx_mutate (e : Fin m ≃ Fin m') (k : Fin m') (A : Mat m') :
    reidx e (mutate k A) = mutate (e.symm k) (reidx e A) := by
  ext a b
  simp only [reidx_apply, mutate, Equiv.apply_symm_apply]
  have ha : e a = k ↔ a = e.symm k := Equiv.apply_eq_iff_eq_symm_apply e
  have hb : e b = k ↔ b = e.symm k := Equiv.apply_eq_iff_eq_symm_apply e
  simp only [ha, hb]

lemma reidx_mutateSeq (e : Fin m ≃ Fin m') (ks : List (Fin m')) (A : Mat m') :
    reidx e (mutateSeq ks A) = mutateSeq (ks.map e.symm) (reidx e A) := by
  induction ks generalizing A with
  | nil => rfl
  | cons k ks ih => simp only [mutateSeq_cons, List.map_cons, ih, reidx_mutate]

lemma isSkew_reidx {A : Mat m'} (hA : IsSkew A) (e : Fin m ≃ Fin m') : IsSkew (reidx e A) :=
  fun a b => hA (e a) (e b)

/-- **Mutation equivalence of quivers with their sizes.** -/
def HME (x y : Σ m, Mat m) : Prop :=
  ∃ (e : Fin x.1 ≃ Fin y.1) (ks : List (Fin x.1)), mutateSeq ks x.2 = reidx e y.2

lemma HME.refl (x : Σ m, Mat m) : HME x x := ⟨Equiv.refl _, [], rfl⟩

lemma HME.symm {x y : Σ m, Mat m} (h : HME x y) : HME y x := by
  obtain ⟨e, ks, h⟩ := h
  refine ⟨e.symm, (ks.map e).reverse, ?_⟩
  have h1 : y.2 = mutateSeq (ks.map e) (reidx e.symm x.2) := by
    rw [← reidx_symm e y.2, ← h, reidx_mutateSeq, Equiv.symm_symm]
  rw [h1, mutateSeq_reverse]

lemma HME.trans {x y z : Σ m, Mat m} (h1 : HME x y) (h2 : HME y z) : HME x z := by
  obtain ⟨e1, ks1, h1⟩ := h1
  obtain ⟨e2, ks2, h2⟩ := h2
  refine ⟨e1.trans e2, ks1 ++ ks2.map e1.symm, ?_⟩
  rw [mutateSeq_append, h1, ← reidx_mutateSeq, h2, reidx_reidx]

lemma hme_equivalence : Equivalence HME := ⟨HME.refl, HME.symm, HME.trans⟩

/-- For equal sizes, `HME` is `MutEquiv`. -/
lemma hme_iff_mutEquiv (A A' : Mat m) : HME ⟨m, A⟩ ⟨m, A'⟩ ↔ MutEquiv A A' :=
  ⟨fun ⟨e, ks, h⟩ => ⟨ks, e, h⟩, fun ⟨ks, e, h⟩ => ⟨e, ks, h⟩⟩

/-- Sizes of `HME`-related quivers agree. -/
lemma HME.size_eq {x y : Σ m, Mat m} (h : HME x y) : x.1 = y.1 := by
  obtain ⟨e, -, -⟩ := h
  simpa using Fintype.card_congr e

/-- `HME` across a cast of sizes. -/
lemma hme_iff_mutEquiv_cast (A : Mat m) (A' : Mat m') (h : m = m') :
    HME ⟨m, A⟩ ⟨m', A'⟩ ↔ MutEquiv A (reidx (finCongr h) A') := by
  constructor
  · rintro ⟨e, ks, he⟩
    refine ⟨ks, e.trans (finCongr h).symm, ?_⟩
    rw [he]; ext a b; simp
  · rintro ⟨ks, π, hπ⟩
    exact ⟨π.trans (finCongr h), ks, hπ⟩

end GIUp

end QuiverMutation
