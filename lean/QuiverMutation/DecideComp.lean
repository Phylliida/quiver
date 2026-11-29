import QuiverMutation.DecideConn
import QuiverMutation.Glue

/-!
# Splitting off a closed vertex set

For a vertex set `C` with no arrows between `C` and its complement (`Closed B C`), the submatrix `subM B C`
(indexed by the sorted list of `C`, so computable) and `subM B Cᶜ` decide mutation-acyclicity of `B`:
`mutationAcyclic_iff_split`. Mutations commute with taking the submatrix (`subM_mutateSeq`: mutations outside `C`
do not touch `C × C`, those inside act on the submatrix), and heights of the two acyclic blocks combine into a
height of `B` (`2 f₁` on `C`, `2 f₂ + 1` on `Cᶜ`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace Comp

/-- The vertices of `C` in increasing order. -/
def vlist (C : Finset (Fin n)) : List (Fin n) := C.sort (· ≤ ·)

/-- The `a`-th vertex of `C`. -/
def emb (C : Finset (Fin n)) (a : Fin (vlist C).length) : Fin n := (vlist C).get a

/-- The submatrix on `C`. -/
def subM (B : Mat n) (C : Finset (Fin n)) : Mat (vlist C).length := fun a b => B (emb C a) (emb C b)

/-- The position of `k` in `C`, if any. -/
def idx (C : Finset (Fin n)) (k : Fin n) : Option (Fin (vlist C).length) :=
  (List.finRange _).find? fun a => emb C a = k

/-- The mutations of a sequence that lie in `C`, as positions in `C`. -/
def projL (C : Finset (Fin n)) (ks : List (Fin n)) : List (Fin (vlist C).length) := ks.filterMap (idx C)

/-- No arrows between `C` and its complement. -/
def Closed (B : Mat n) (C : Finset (Fin n)) : Prop := ∀ x y, (x ∈ C ↔ y ∉ C) → B x y = 0

lemma emb_injective (C : Finset (Fin n)) : Function.Injective (emb C) :=
  (Finset.sort_nodup C (· ≤ ·)).injective_get

lemma emb_mem (C : Finset (Fin n)) (a : Fin (vlist C).length) : emb C a ∈ C :=
  (Finset.mem_sort (· ≤ ·)).1 (List.get_mem _ _)

lemma exists_emb {C : Finset (Fin n)} {k : Fin n} (hk : k ∈ C) : ∃ a, emb C a = k := by
  have : k ∈ vlist C := (Finset.mem_sort (· ≤ ·)).2 hk
  obtain ⟨a, ha⟩ := List.get_of_mem this
  exact ⟨a, ha⟩

lemma idx_emb (C : Finset (Fin n)) (a : Fin (vlist C).length) : idx C (emb C a) = some a := by
  unfold idx
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, a.val, by simp, by simp, fun j hj => ?_⟩
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  intro h
  have := congrArg Fin.val (emb_injective C h)
  simp at this; omega

lemma idx_none {C : Finset (Fin n)} {k : Fin n} (hk : k ∉ C) : idx C k = none := by
  unfold idx
  rw [List.find?_eq_none]
  intro a _ h
  simp only [decide_eq_true_eq] at h
  exact hk (h ▸ emb_mem C a)

lemma closed_compl {B : Mat n} {C : Finset (Fin n)} (h : Closed B C) : Closed B Cᶜ := fun x y hxy =>
  h x y (by simp only [Finset.mem_compl] at hxy; tauto)

lemma closed_mutate {B : Mat n} {C : Finset (Fin n)} (h : Closed B C) (k : Fin n) : Closed (mutate k B) C := by
  intro x y hxy
  unfold mutate
  split_ifs with hk
  · rw [h x y hxy, neg_zero]
  · by_cases hkC : k ∈ C
    · by_cases hx : x ∈ C
      · rw [h x y hxy, h k y (by tauto)]; simp [pos]
      · rw [h x y hxy, h x k (by tauto)]; simp [pos]
    · by_cases hx : x ∈ C
      · rw [h x y hxy, h x k (by tauto)]; simp [pos]
      · rw [h x y hxy, h k y (by tauto)]; simp [pos]

lemma closed_mutateSeq {B : Mat n} {C : Finset (Fin n)} (h : Closed B C) (ks : List (Fin n)) :
    Closed (mutateSeq ks B) C := by
  induction ks generalizing B with
  | nil => exact h
  | cons k ks ih => exact ih (closed_mutate h k)

lemma subM_mutate_in (B : Mat n) (C : Finset (Fin n)) (a : Fin (vlist C).length) :
    subM (mutate (emb C a) B) C = mutate a (subM B C) := by
  funext b c
  simp only [subM, mutate, (emb_injective C).eq_iff]

lemma subM_mutate_out {B : Mat n} {C : Finset (Fin n)} (h : Closed B C) {k : Fin n} (hk : k ∉ C) :
    subM (mutate k B) C = subM B C := by
  funext b c
  have hb : emb C b ≠ k := fun e => hk (e ▸ emb_mem C b)
  have hc : emb C c ≠ k := fun e => hk (e ▸ emb_mem C c)
  simp only [subM, mutate, hb, hc, or_self, if_false]
  rw [h (emb C b) k (by simp [emb_mem, hk]), h k (emb C c) (by simp [emb_mem, hk])]
  simp [pos]

/-- **Mutations commute with taking the submatrix on a closed set.** -/
lemma subM_mutateSeq {B : Mat n} {C : Finset (Fin n)} (h : Closed B C) (ks : List (Fin n)) :
    subM (mutateSeq ks B) C = mutateSeq (projL C ks) (subM B C) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    show subM (mutateSeq ks (mutate k B)) C = mutateSeq (projL C (k :: ks)) (subM B C)
    rw [ih (closed_mutate h k)]
    by_cases hk : k ∈ C
    · obtain ⟨a, rfl⟩ := exists_emb hk
      simp only [projL, List.filterMap_cons, idx_emb]
      rw [subM_mutate_in]; rfl
    · simp only [projL, List.filterMap_cons, idx_none hk]
      rw [subM_mutate_out h hk]

lemma subM_skew {B : Mat n} (hB : IsSkew B) (C : Finset (Fin n)) : IsSkew (subM B C) := fun _ _ => hB _ _

lemma isAcyclic_subM {B : Mat n} (hB : IsSkew B) (h : IsAcyclic B) (C : Finset (Fin n)) :
    IsAcyclic (subM B C) := by
  obtain ⟨f, hf, hfB⟩ := height_of_isAcyclic hB h
  exact isAcyclic_of_height (subM_skew hB C) (f ∘ emb C) (hf.comp (emb_injective C))
    fun a b hab => hfB _ _ hab

/-- A mutation-acyclic quiver has mutation-acyclic closed blocks. -/
lemma mutationAcyclic_subM {B : Mat n} (hB : IsSkew B) {C : Finset (Fin n)} (h : Closed B C)
    (hma : MutationAcyclic B) : MutationAcyclic (subM B C) := by
  obtain ⟨ks, hks⟩ := hma
  exact ⟨projL C ks, by rw [← subM_mutateSeq h]; exact isAcyclic_subM (mutateSeq_isSkew ks hB) hks C⟩

lemma projL_map_emb (C : Finset (Fin n)) (l : List (Fin (vlist C).length)) : projL C (l.map (emb C)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, projL, List.filterMap_cons, idx_emb] at ih ⊢; rw [ih]

lemma projL_map_out {C D : Finset (Fin n)} (hCD : ∀ x, x ∈ D → x ∉ C) (l : List (Fin (vlist D).length)) :
    projL C (l.map (emb D)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, projL, List.filterMap_cons, idx_none (hCD _ (emb_mem D a))] at ih ⊢; exact ih

/-- Blocks of a closed split that are acyclic give an acyclic quiver. -/
lemma isAcyclic_of_blocks {M : Mat n} (hM : IsSkew M) {C : Finset (Fin n)} (h : Closed M C)
    (h1 : IsAcyclic (subM M C)) (h2 : IsAcyclic (subM M Cᶜ)) : IsAcyclic M := by
  classical
  obtain ⟨f1, hf1, hM1⟩ := height_of_isAcyclic (subM_skew hM C) h1
  obtain ⟨f2, hf2, hM2⟩ := height_of_isAcyclic (subM_skew hM Cᶜ) h2
  let g : Fin n → ℕ := fun x =>
    (idx C x).elim ((idx Cᶜ x).elim 0 fun b => 2 * f2 b + 1) fun a => 2 * f1 a
  have gC : ∀ a, g (emb C a) = 2 * f1 a := fun a => by simp only [g, idx_emb, Option.elim]
  have gD : ∀ b, g (emb Cᶜ b) = 2 * f2 b + 1 := fun b => by
    have hb : emb Cᶜ b ∉ C := Finset.mem_compl.1 (emb_mem Cᶜ b)
    simp only [g, idx_none hb, idx_emb, Option.elim]
  have hcase : ∀ x, (∃ a, emb C a = x) ∨ ∃ b, emb Cᶜ b = x := fun x => by
    by_cases hx : x ∈ C
    · exact Or.inl (exists_emb hx)
    · exact Or.inr (exists_emb (Finset.mem_compl.2 hx))
  refine isAcyclic_of_height hM g (fun x y hxy => ?_) (fun x y hxy => ?_)
  · rcases hcase x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcase y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [gC, gC] at hxy; rw [hf1 (show f1 a = f1 b by omega)]
    · rw [gC, gD] at hxy; omega
    · rw [gD, gC] at hxy; omega
    · rw [gD, gD] at hxy; rw [hf2 (show f2 a = f2 b by omega)]
  · rcases hcase x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcase y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [gC, gC]; have := hM1 a b hxy; omega
    · exact absurd hxy (by rw [h _ _ (by simp [emb_mem, Finset.mem_compl.1 (emb_mem Cᶜ b)])]; exact lt_irrefl 0)
    · exact absurd hxy (by rw [h _ _ (by simp [emb_mem, Finset.mem_compl.1 (emb_mem Cᶜ a)])]; exact lt_irrefl 0)
    · rw [gD, gD]; have := hM2 a b hxy; omega

/-- **Splitting along a closed set.** -/
theorem mutationAcyclic_iff_split {B : Mat n} (hB : IsSkew B) {C : Finset (Fin n)} (h : Closed B C) :
    MutationAcyclic B ↔ MutationAcyclic (subM B C) ∧ MutationAcyclic (subM B Cᶜ) := by
  refine ⟨fun hma => ⟨mutationAcyclic_subM hB h hma, mutationAcyclic_subM hB (closed_compl h) hma⟩, ?_⟩
  rintro ⟨⟨ks1, h1⟩, ⟨ks2, h2⟩⟩
  set L := ks1.map (emb C) ++ ks2.map (emb Cᶜ)
  have hL1 : projL C L = ks1 := by
    simp only [L, projL, List.filterMap_append] at *
    rw [show List.filterMap (idx C) (ks1.map (emb C)) = projL C (ks1.map (emb C)) from rfl, projL_map_emb,
      show List.filterMap (idx C) (ks2.map (emb Cᶜ)) = projL C (ks2.map (emb Cᶜ)) from rfl,
      projL_map_out (fun x hx => Finset.mem_compl.1 hx), List.append_nil]
  have hL2 : projL Cᶜ L = ks2 := by
    simp only [L, projL, List.filterMap_append] at *
    rw [show List.filterMap (idx Cᶜ) (ks1.map (emb C)) = projL Cᶜ (ks1.map (emb C)) from rfl,
      projL_map_out (fun x hx => by simpa using hx),
      show List.filterMap (idx Cᶜ) (ks2.map (emb Cᶜ)) = projL Cᶜ (ks2.map (emb Cᶜ)) from rfl, projL_map_emb,
      List.nil_append]
  refine ⟨L, isAcyclic_of_blocks (mutateSeq_isSkew L hB) (closed_mutateSeq h L) ?_ ?_⟩
  · rw [subM_mutateSeq h, hL1]; exact h1
  · rw [subM_mutateSeq (closed_compl h), hL2]; exact h2

end Comp

end QuiverMutation
