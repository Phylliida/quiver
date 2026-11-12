import QuiverMutation.Seeds
import Mathlib.Data.Fin.Tuple.Sort
import QuiverMutation.Spectral

/-!
# Block-diagonal gluing

Matrices and seeds on `Fin k` and `Fin m` glued block-diagonally on `Fin (k + m)`. Mutation at a
vertex of one block acts on that block only, so seeds of the two blocks glue to seeds of the glued
quiver. Used for disconnected quivers in the small-seed bound.
-/

namespace QuiverMutation

open Matrix

variable {k m : ℕ}

/-- Block-diagonal gluing. -/
def glue (M1 : Mat k) (M2 : Mat m) : Mat (k + m) := fun i j =>
  Fin.addCases (fun a => Fin.addCases (fun b => M1 a b) (fun _ => 0) j)
    (fun a => Fin.addCases (fun _ => 0) (fun b => M2 a b) j) i

section
variable (M1 : Mat k) (M2 : Mat m)

@[simp] lemma glue_ll (a b : Fin k) : glue M1 M2 (Fin.castAdd m a) (Fin.castAdd m b) = M1 a b := by
  simp [glue]
@[simp] lemma glue_lr (a : Fin k) (b : Fin m) : glue M1 M2 (Fin.castAdd m a) (Fin.natAdd k b) = 0 := by
  simp [glue]
@[simp] lemma glue_rl (a : Fin m) (b : Fin k) : glue M1 M2 (Fin.natAdd k a) (Fin.castAdd m b) = 0 := by
  simp [glue]
@[simp] lemma glue_rr (a b : Fin m) : glue M1 M2 (Fin.natAdd k a) (Fin.natAdd k b) = M2 a b := by
  simp [glue]
end

lemma castAdd_ne_natAdd (a : Fin k) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd k b := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma natAdd_ne_castAdd (a : Fin k) (b : Fin m) : Fin.natAdd k b ≠ Fin.castAdd m a :=
  (castAdd_ne_natAdd a b).symm

lemma mutate_glue_left (M1 : Mat k) (M2 : Mat m) (a : Fin k) :
    mutate (Fin.castAdd m a) (glue M1 M2) = glue (mutate a M1) M2 := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [mutate, Fin.castAdd_inj]
    | right j => simp [mutate, pos, natAdd_ne_castAdd]
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [mutate, pos, natAdd_ne_castAdd]
    | right j => simp [mutate, pos, natAdd_ne_castAdd]

lemma mutate_glue_right (M1 : Mat k) (M2 : Mat m) (b : Fin m) :
    mutate (Fin.natAdd k b) (glue M1 M2) = glue M1 (mutate b M2) := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [mutate, pos, castAdd_ne_natAdd]
    | right j => simp [mutate, pos, castAdd_ne_natAdd]
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [mutate, pos, castAdd_ne_natAdd]
    | right j => simp [mutate, Fin.natAdd_inj]

/-- Glued seeds. -/
def glueSeed (t1 : Seed k) (t2 : Seed m) : Seed (k + m) := ⟨glue t1.B t2.B, glue t1.C t2.C⟩

lemma seed_mutate_glue_left (t1 : Seed k) (t2 : Seed m) (a : Fin k) :
    (glueSeed t1 t2).mutate (Fin.castAdd m a) = glueSeed (t1.mutate a) t2 := by
  simp only [Seed.mutate, glueSeed, mutate_glue_left, Seed.mk.injEq, true_and]
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [Fin.castAdd_inj]
    | right j => simp [pos, natAdd_ne_castAdd]
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [pos]
    | right j => simp [pos, natAdd_ne_castAdd]

lemma seed_mutate_glue_right (t1 : Seed k) (t2 : Seed m) (b : Fin m) :
    (glueSeed t1 t2).mutate (Fin.natAdd k b) = glueSeed t1 (t2.mutate b) := by
  simp only [Seed.mutate, glueSeed, mutate_glue_right, Seed.mk.injEq, true_and]
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [pos, castAdd_ne_natAdd]
    | right j => simp [pos]
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [pos, castAdd_ne_natAdd]
    | right j => simp [Fin.natAdd_inj]

lemma glue_one : glue (1 : Mat k) (1 : Mat m) = 1 := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [one_apply, Fin.castAdd_inj]
    | right j => simp [one_apply_ne (castAdd_ne_natAdd i j)]
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [one_apply_ne (natAdd_ne_castAdd j i)]
    | right j => simp [one_apply, Fin.natAdd_inj]

lemma foldl_glue_left (l : List (Fin k)) (t1 : Seed k) (t2 : Seed m) :
    (l.map (Fin.castAdd m)).foldl (fun t c => t.mutate c) (glueSeed t1 t2) =
      glueSeed (l.foldl (fun t c => t.mutate c) t1) t2 := by
  induction l generalizing t1 with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons, seed_mutate_glue_left, ih]

lemma foldl_glue_right (l : List (Fin m)) (t1 : Seed k) (t2 : Seed m) :
    (l.map (Fin.natAdd k)).foldl (fun t c => t.mutate c) (glueSeed t1 t2) =
      glueSeed t1 (l.foldl (fun t c => t.mutate c) t2) := by
  induction l generalizing t2 with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons, seed_mutate_glue_right, ih]

/-- **Seeds of the glued quiver.** -/
lemma seedOf_glue (B1 : Mat k) (B2 : Mat m) (l1 : List (Fin k)) (l2 : List (Fin m)) :
    seedOf (glue B1 B2) (l1.map (Fin.castAdd m) ++ l2.map (Fin.natAdd k)) =
      glueSeed (seedOf B1 l1) (seedOf B2 l2) := by
  have h0 : (⟨glue B1 B2, 1⟩ : Seed (k + m)) = glueSeed ⟨B1, 1⟩ ⟨B2, 1⟩ := by
    simp [glueSeed, glue_one]
  simp only [seedOf, List.foldl_append, h0, foldl_glue_left, foldl_glue_right]

/-- Projections of a vertex to the blocks. -/
def projL (c : Fin (k + m)) : Option (Fin k) := Fin.addCases (fun a => some a) (fun _ => none) c
/-- Projection to the second block. -/
def projR (c : Fin (k + m)) : Option (Fin m) := Fin.addCases (fun _ => none) (fun b => some b) c

lemma mutateSeq_glue (l : List (Fin (k + m))) (M1 : Mat k) (M2 : Mat m) :
    mutateSeq l (glue M1 M2) =
      glue (mutateSeq (l.filterMap projL) M1) (mutateSeq (l.filterMap projR) M2) := by
  induction l generalizing M1 M2 with
  | nil => rfl
  | cons c l ih =>
    induction c using Fin.addCases with
    | left a =>
      simp only [mutateSeq, List.foldl_cons] at ih ⊢
      rw [mutate_glue_left, ih]
      simp [projL, projR]
    | right b =>
      simp only [mutateSeq, List.foldl_cons] at ih ⊢
      rw [mutate_glue_right, ih]
      simp [projL, projR]

/-- Glued permutations. -/
def glueπ (π1 : Equiv.Perm (Fin k)) (π2 : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (k + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr π1 π2).trans finSumFinEquiv)

@[simp] lemma glueπ_left (π1 : Equiv.Perm (Fin k)) (π2 : Equiv.Perm (Fin m)) (a : Fin k) :
    glueπ π1 π2 (Fin.castAdd m a) = Fin.castAdd m (π1 a) := by
  unfold glueπ
  rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
    Sum.map_inl, finSumFinEquiv_apply_left]

@[simp] lemma glueπ_right (π1 : Equiv.Perm (Fin k)) (π2 : Equiv.Perm (Fin m)) (b : Fin m) :
    glueπ π1 π2 (Fin.natAdd k b) = Fin.natAdd k (π2 b) := by
  unfold glueπ
  rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inr, finSumFinEquiv_apply_right]

lemma relabel_glue (π1 : Equiv.Perm (Fin k)) (π2 : Equiv.Perm (Fin m)) (M1 : Mat k) (M2 : Mat m) :
    relabel (glueπ π1 π2) (glue M1 M2) = glue (relabel π1 M1) (relabel π2 M2) := by
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp
  | right i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp

lemma isSkew_glue {M1 : Mat k} {M2 : Mat m} (h1 : IsSkew M1) (h2 : IsSkew M2) :
    IsSkew (glue M1 M2) := by
  intro i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp [h1 i j]
    | right j => simp
  | right i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp [h2 i j]

lemma upper_glue {M1 : Mat k} {M2 : Mat m} (h1 : UpperLabelled M1) (h2 : UpperLabelled M2) :
    UpperLabelled (glue M1 M2) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j =>
      simp only [glue_ll]
      refine h1 i j ?_
      rw [Fin.lt_def] at hij ⊢; simp only [Fin.coe_castAdd] at hij; exact hij
    | right j => simp
  | right i => induction j using Fin.addCases with
    | left j => simp
    | right j =>
      simp only [glue_rr]
      refine h2 i j ?_
      rw [Fin.lt_def] at hij ⊢; simp only [Fin.coe_natAdd] at hij; omega

lemma abs_glue_le {M1 : Mat k} {M2 : Mat m} {X : ℤ} (hX : 0 ≤ X) (h1 : ∀ i j, |M1 i j| ≤ X)
    (h2 : ∀ i j, |M2 i j| ≤ X) (i j : Fin (k + m)) : |glue M1 M2 i j| ≤ X := by
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simpa using h1 i j
    | right j => simpa using hX
  | right i => induction j using Fin.addCases with
    | left j => simpa using hX
    | right j => simpa using h2 i j

/-! ### Acyclicity of the blocks -/

lemma isAcyclic_of_height {n : ℕ} {M : Mat n} (hM : IsSkew M) (f : Fin n → ℕ)
    (hf : Function.Injective f) (h : ∀ i j, 0 < M i j → f i < f j) : IsAcyclic M := by
  refine ⟨Tuple.sort f, fun a b hab => ?_⟩
  have hmono := Tuple.monotone_sort f
  have hle : f (Tuple.sort f a) ≤ f (Tuple.sort f b) := hmono hab.le
  have hne : f (Tuple.sort f a) ≠ f (Tuple.sort f b) := fun he =>
    hab.ne ((Tuple.sort f).injective (hf he))
  simp only [relabel_apply]
  by_contra hneg; push Not at hneg
  have hpos : 0 < M (Tuple.sort f b) (Tuple.sort f a) := by rw [hM]; omega
  have := h _ _ hpos
  omega

lemma height_of_isAcyclic {n : ℕ} {M : Mat n} (hM : IsSkew M) (h : IsAcyclic M) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i j, 0 < M i j → f i < f j := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun i => (σ.symm i).val, fun i j hij => σ.symm.injective (Fin.ext hij), fun i j hpos => ?_⟩
  simp only
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
  · exact hlt
  · exfalso; have := σ.symm.injective heq; subst this; have := hM i i; omega
  · exfalso
    have := hσ _ _ hgt
    simp only [relabel_apply, Equiv.apply_symm_apply] at this
    have := hM i j; omega

lemma isAcyclic_glue_left {M1 : Mat k} {M2 : Mat m} (h1 : IsSkew M1) (h2 : IsSkew M2)
    (h : IsAcyclic (glue M1 M2)) : IsAcyclic M1 := by
  obtain ⟨f, hf, hfM⟩ := height_of_isAcyclic (isSkew_glue h1 h2) h
  exact isAcyclic_of_height h1 (f ∘ Fin.castAdd m) (hf.comp (Fin.castAdd_injective _ _))
    fun i j hp => hfM _ _ (by simpa using hp)

lemma isAcyclic_glue_right {M1 : Mat k} {M2 : Mat m} (h1 : IsSkew M1) (h2 : IsSkew M2)
    (h : IsAcyclic (glue M1 M2)) : IsAcyclic M2 := by
  obtain ⟨f, hf, hfM⟩ := height_of_isAcyclic (isSkew_glue h1 h2) h
  exact isAcyclic_of_height h2 (f ∘ Fin.natAdd k) (hf.comp (Fin.natAdd_injective _ _))
    fun i j hp => hfM _ _ (by simpa using hp)

lemma mutationAcyclic_glue {M1 : Mat k} {M2 : Mat m} (h1 : IsSkew M1) (h2 : IsSkew M2)
    (h : MutationAcyclic (glue M1 M2)) : MutationAcyclic M1 ∧ MutationAcyclic M2 := by
  obtain ⟨l, hl⟩ := h
  rw [mutateSeq_glue] at hl
  exact ⟨⟨_, isAcyclic_glue_left (mutateSeq_isSkew _ h1) (mutateSeq_isSkew _ h2) hl⟩,
    ⟨_, isAcyclic_glue_right (mutateSeq_isSkew _ h1) (mutateSeq_isSkew _ h2) hl⟩⟩

end QuiverMutation

namespace QuiverMutation

open Matrix

/-! ### Splitting a disconnected quiver -/

/-- A disconnected quiver is, after relabelling, split into an initial and a final block. -/
theorem disconnected_split {n : ℕ} {B : Mat n} (hc : ¬ IsConnected B) :
    ∃ (k m : ℕ) (_ : k + m = n), 0 < k ∧ 0 < m ∧ ∃ π : Equiv.Perm (Fin n),
      ∀ i j : Fin n, i.val < k → k ≤ j.val → relabel π B i j = 0 := by
  classical
  unfold IsConnected at hc
  push Not at hc
  obtain ⟨i, j, hij⟩ := hc
  set S : Finset (Fin n) := Finset.univ.filter fun v => Relation.ReflTransGen (Adj B) i v
  have hiS : i ∈ S := by simp [S, Relation.ReflTransGen.refl]
  have hjS : j ∉ S := by simpa [S] using hij
  have hzero : ∀ s ∈ S, ∀ t ∉ S, B s t = 0 := by
    intro s hs t ht
    by_contra h
    apply ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.tail h
  have hkm : S.card + Sᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  refine ⟨S.card, Sᶜ.card, hkm, Finset.card_pos.2 ⟨i, hiS⟩,
    Finset.card_pos.2 ⟨j, Finset.mem_compl.2 hjS⟩, ?_⟩
  set e2 : Fin Sᶜ.card ≃ {a // a ∉ S} :=
    Sᶜ.equivFin.symm.trans (Equiv.subtypeEquivRight fun a => Finset.mem_compl)
  set π : Equiv.Perm (Fin n) := (finCongr hkm.symm).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr S.equivFin.symm e2).trans (Equiv.sumCompl (· ∈ S))))
  have hπL : ∀ a : Fin n, a.val < S.card → π a ∈ S := by
    intro a ha
    have h1 : finCongr hkm.symm a = Fin.castAdd Sᶜ.card ⟨a.val, ha⟩ := by ext; simp
    simp only [π, Equiv.trans_apply, h1, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (S.equivFin.symm _).2
  have hπR : ∀ a : Fin n, S.card ≤ a.val → π a ∉ S := by
    intro a ha
    have hlt : a.val - S.card < Sᶜ.card := by have := a.2; omega
    have h1 : finCongr hkm.symm a = Fin.natAdd S.card ⟨a.val - S.card, hlt⟩ := by
      ext; simp; omega
    simp only [π, Equiv.trans_apply, h1, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact (e2 _).2
  exact ⟨π, fun a b ha hb => hzero _ (hπL a ha) _ (hπR b hb)⟩

/-- A split skew matrix is a gluing. -/
lemma eq_glue_of_split {k m : ℕ} {M : Mat (k + m)} (hM : IsSkew M)
    (h : ∀ i j : Fin (k + m), i.val < k → k ≤ j.val → M i j = 0) :
    M = glue (fun a b => M (Fin.castAdd m a) (Fin.castAdd m b))
      (fun a b => M (Fin.natAdd k a) (Fin.natAdd k b)) := by
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp only [glue_lr]; exact h _ _ (by simp) (by simp)
  | right i => induction j using Fin.addCases with
    | left j =>
      simp only [glue_rl]
      rw [hM, h _ _ (by simp) (by simp), neg_zero]
    | right j => simp

end QuiverMutation
