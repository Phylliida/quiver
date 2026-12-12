import QuiverMutation.ReflClass
import QuiverMutation.Glue

/-!
# Flips across cuts and reflection equivalence (CKFin, foundations)

* `flipAcross X B`: negate the entries `b_ij` with exactly one of `i, j` in `X` (reverse the arrows
  across the cut `X | Xᶜ`).
* A mutation at a sink or a source is the flip across `{k}` (`mutate_eq_flipAcross`).
* **Sink sweep** (`reflTransGen_flipAcross`): if `B` is acyclic and no arrow leaves `X`, then the flip
  across `X` is reached from `B` by reflections at sinks (reflect the vertices of `X`, latest first).
* `ReflEquiv` is an equivalence relation compatible with relabelling; `ReflEquiv → MutEquiv`
  (`mutEquiv_of_reflEquiv`); `MutEquiv` is compatible with relabelling. (Shared with `CKWild`.)
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-- Reverse the arrows across the cut `X | Xᶜ`. -/
def flipAcross (X : Finset (Fin n)) (B : Mat n) : Mat n :=
  fun i j => if (i ∈ X ↔ j ∈ X) then B i j else -B i j

lemma flipAcross_apply (X : Finset (Fin n)) (B : Mat n) (i j : Fin n) :
    flipAcross X B i j = if (i ∈ X ↔ j ∈ X) then B i j else -B i j := rfl

@[simp] lemma flipAcross_empty (B : Mat n) : flipAcross ∅ B = B := by
  ext i j; simp [flipAcross]

lemma flipAcross_flipAcross (X Y : Finset (Fin n)) (B : Mat n) :
    flipAcross X (flipAcross Y B) = flipAcross (symmDiff X Y) B := by
  ext i j
  simp only [flipAcross, Finset.mem_symmDiff]
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> by_cases hi' : i ∈ Y <;> by_cases hj' : j ∈ Y <;>
    simp [hi, hj, hi', hj']

lemma flipAcross_compl (X : Finset (Fin n)) (B : Mat n) : flipAcross Xᶜ B = flipAcross X B := by
  ext i j
  simp only [flipAcross, Finset.mem_compl]
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi, hj]

lemma flipAcross_isSkew {X : Finset (Fin n)} {B : Mat n} (hB : IsSkew B) :
    IsSkew (flipAcross X B) := by
  intro i j
  simp only [flipAcross]
  by_cases h : (j ∈ X ↔ i ∈ X)
  · rw [if_pos h, if_pos h.symm, hB i j]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), hB i j]

lemma abs_flipAcross (X : Finset (Fin n)) (B : Mat n) (i j : Fin n) :
    |flipAcross X B i j| = |B i j| := by
  simp only [flipAcross]; split_ifs <;> simp

lemma relabel_flipAcross (σ : Equiv.Perm (Fin n)) (X : Finset (Fin n)) (B : Mat n) :
    relabel σ (flipAcross X B) = flipAcross (X.map σ.symm.toEmbedding) (relabel σ B) := by
  ext i j
  simp only [relabel_apply, flipAcross, Finset.mem_map_equiv, Equiv.symm_symm]

/-- A mutation at a sink or a source reverses the arrows at `k` and changes nothing else. -/
lemma mutate_eq_flipAcross {B : Mat n} (hB : IsSkew B) {k : Fin n} (hk : IsSinkOrSource B k) :
    mutate k B = flipAcross {k} B := by
  ext i j
  have hkk : B k k = 0 := by have := hB k k; omega
  simp only [mutate, flipAcross, Finset.mem_singleton]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hkk]
  · simp [hi, hj]
  · simp [hi, hj]
  · rw [if_neg (by tauto), if_pos (by tauto)]
    have h1 : pos (B i k) * pos (B k j) = 0 := by
      rcases hk with h | h
      · have : B i k ≤ 0 := by have := h i; have e := hB k i; linarith
        simp [pos, max_eq_right this]
      · simp [pos, max_eq_right (h j)]
    have h2 : pos (-B i k) * pos (-B k j) = 0 := by
      rcases hk with h | h
      · have : -B k j ≤ 0 := by have := h j; linarith
        simp [pos, max_eq_right this]
      · have : -B i k ≤ 0 := by have := h i; have e := hB k i; linarith
        simp [pos, max_eq_right this]
    rw [h1, h2]; ring

/-- A ranking: arrows increase an injective height. -/
def Ranked (B : Mat n) : Prop :=
  ∃ r : Fin n → ℕ, Function.Injective r ∧ ∀ i j, 0 < B i j → r i < r j

lemma ranked_of_isAcyclic {B : Mat n} (hB : IsSkew B) (h : IsAcyclic B) : Ranked B :=
  height_of_isAcyclic hB h

lemma Ranked.isAcyclic {B : Mat n} (hB : IsSkew B) (h : Ranked B) : IsAcyclic B := by
  obtain ⟨r, hr, hrB⟩ := h
  exact isAcyclic_of_height hB r hr hrB

/-- A vertex of `X` of maximal rank is a sink of `B` when no arrow leaves `X`. -/
lemma exists_sink_in {B : Mat n} (hB : IsSkew B) (hR : Ranked B) {X : Finset (Fin n)}
    (hX : X.Nonempty) (hout : ∀ i ∈ X, ∀ j ∉ X, B i j ≤ 0) :
    ∃ k ∈ X, ∀ j, B k j ≤ 0 := by
  obtain ⟨r, -, hrB⟩ := hR
  obtain ⟨k, hkX, hkmax⟩ := X.exists_max_image r hX
  refine ⟨k, hkX, fun j => ?_⟩
  by_cases hj : j ∈ X
  · by_contra hpos; push Not at hpos
    have := hrB k j hpos
    have := hkmax j hj
    omega
  · exact hout k hkX j hj

/-- **Sink sweep.** If no arrow leaves `X` in a ranked (acyclic) skew `B`, reflecting the vertices of
`X` one at a time (each a sink at its turn) reverses exactly the arrows across `X`. -/
theorem reflTransGen_flipAcross_of_ranked :
    ∀ (N : ℕ) {B : Mat n} (X : Finset (Fin n)), X.card = N → IsSkew B → Ranked B →
      (∀ i ∈ X, ∀ j ∉ X, B i j ≤ 0) → Relation.ReflTransGen ReflStep B (flipAcross X B)
  | 0, B, X, hN, _, _, _ => by
    rw [Finset.card_eq_zero.1 hN, flipAcross_empty]
  | N + 1, B, X, hN, hB, hR, hout => by
    have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨k, hkX, hsink⟩ := exists_sink_in hB hR hne hout
    have hk : IsSinkOrSource B k := Or.inr hsink
    set B1 := mutate k B with hB1
    have hB1f : B1 = flipAcross {k} B := mutate_eq_flipAcross hB hk
    have hstep : ReflStep B B1 := ⟨k, hk, rfl⟩
    have hB1s : IsSkew B1 := mutate_isSkew hB
    -- a ranking of `B1`: `k` first
    have hR1 : Ranked B1 := by
      obtain ⟨r, hr, hrB⟩ := hR
      refine ⟨fun i => if i = k then 0 else r i + 1, ?_, ?_⟩
      · intro i j hij
        by_cases hi : i = k <;> by_cases hj : j = k
        · rw [hi, hj]
        · simp only [hi, hj, if_true, if_false] at hij; omega
        · simp only [hi, hj, if_true, if_false] at hij; omega
        · simp only [hi, hj, if_false] at hij; exact hr (by omega)
      · intro i j hij
        rw [hB1f, flipAcross_apply] at hij
        simp only [Finset.mem_singleton] at hij
        by_cases hi : i = k <;> by_cases hj : j = k
        · rw [hi, hj] at hij; have := hB k k; simp at hij; omega
        · simp [hi, hj]
        · exfalso; rw [if_neg (by simp [hi, hj]), hj] at hij
          have := hsink i; have e := hB k i; linarith
        · rw [if_pos (by simp [hi, hj])] at hij
          simp only [hi, hj, if_false]; have := hrB i j hij; omega
    set X' := X.erase k
    have hcard : X'.card = N := by rw [Finset.card_erase_of_mem hkX]; omega
    have hout' : ∀ i ∈ X', ∀ j ∉ X', B1 i j ≤ 0 := by
      intro i hi j hj
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      have hiX : i ∈ X := Finset.mem_of_mem_erase hi
      rw [hB1f, flipAcross_apply]
      simp only [Finset.mem_singleton]
      by_cases hjk : j = k
      · rw [if_neg (by simp [hik, hjk]), hjk]; have := hsink i; have e := hB k i; linarith
      · have hjX : j ∉ X := fun h => hj (Finset.mem_erase.2 ⟨hjk, h⟩)
        rw [if_pos (by simp [hik, hjk])]; exact hout i hiX j hjX
    have ih := reflTransGen_flipAcross_of_ranked N X' hcard hB1s hR1 hout'
    have hsd : symmDiff X' {k} = X := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton, X']
      by_cases hx : x = k
      · subst hx; simp [hkX]
      · simp [hx]
    have : flipAcross X' B1 = flipAcross X B := by
      rw [hB1f, flipAcross_flipAcross, hsd]
    rw [← this]
    exact Relation.ReflTransGen.head hstep ih

/-- Sink sweep for acyclic quivers. -/
theorem reflTransGen_flipAcross {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B) {X : Finset (Fin n)}
    (hout : ∀ i ∈ X, ∀ j ∉ X, B i j ≤ 0) : Relation.ReflTransGen ReflStep B (flipAcross X B) :=
  reflTransGen_flipAcross_of_ranked _ X rfl hB (ranked_of_isAcyclic hB hA) hout

/-- Source sweep: if no arrow enters `X`, the flip across `X` is reached by reflections. -/
theorem reflTransGen_flipAcross' {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B) {X : Finset (Fin n)}
    (hin : ∀ i ∈ X, ∀ j ∉ X, B j i ≤ 0) : Relation.ReflTransGen ReflStep B (flipAcross X B) := by
  rw [← flipAcross_compl]
  refine reflTransGen_flipAcross hB hA fun i hi j hj => ?_
  rw [Finset.mem_compl] at hi; rw [Finset.mem_compl, not_not] at hj
  exact hin j hj i hi

/-! ### Reflection equivalence -/

lemma reflStep_symm {B B' : Mat n} (h : ReflStep B B') : ReflStep B' B := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨k, ?_, (mutate_mutate k B).symm⟩
  rcases hk with h | h
  · right; intro j; rw [mutate_apply_k_left]; linarith [h j]
  · left; intro j; rw [mutate_apply_k_left]; linarith [h j]

lemma reflTransGen_symm {B B' : Mat n} (h : Relation.ReflTransGen ReflStep B B') :
    Relation.ReflTransGen ReflStep B' B :=
  Relation.ReflTransGen.symmetric (fun _ _ h => reflStep_symm h) h

lemma reflStep_relabel {B B' : Mat n} (σ : Equiv.Perm (Fin n)) (h : ReflStep B B') :
    ReflStep (relabel σ B) (relabel σ B') := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨σ.symm k, ?_, ?_⟩
  · rcases hk with h | h
    · left; intro j; simp only [relabel_apply, Equiv.apply_symm_apply]; exact h _
    · right; intro j; simp only [relabel_apply, Equiv.apply_symm_apply]; exact h _
  · have := relabel_mutate σ (σ.symm k) B
    rwa [Equiv.apply_symm_apply] at this

lemma reflTransGen_relabel {B B' : Mat n} (σ : Equiv.Perm (Fin n))
    (h : Relation.ReflTransGen ReflStep B B') :
    Relation.ReflTransGen ReflStep (relabel σ B) (relabel σ B') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (reflStep_relabel σ hs)

lemma reflEquiv_refl (B : Mat n) : ReflEquiv B B := ⟨1, by rw [relabel_one]⟩

lemma reflEquiv_of_reflTransGen {B B' : Mat n} (h : Relation.ReflTransGen ReflStep B B') :
    ReflEquiv B B' := ⟨1, by simpa using h⟩

lemma reflEquiv_symm {B B' : Mat n} (h : ReflEquiv B B') : ReflEquiv B' B := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π.symm, ?_⟩
  have := reflTransGen_relabel π.symm (reflTransGen_symm hπ)
  rwa [relabel_symm] at this

lemma reflEquiv_trans {B B' B'' : Mat n} (h1 : ReflEquiv B B') (h2 : ReflEquiv B' B'') :
    ReflEquiv B B'' := by
  obtain ⟨π, hπ⟩ := h1
  obtain ⟨τ, hτ⟩ := h2
  refine ⟨π.trans τ, hπ.trans ?_⟩
  have := reflTransGen_relabel π hτ
  rwa [relabel_relabel] at this

lemma reflEquiv_relabel_right (B B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    ReflEquiv B (relabel σ B') ↔ ReflEquiv B B' := by
  constructor
  · rintro ⟨π, hπ⟩; exact ⟨π.trans σ, by rwa [relabel_relabel] at hπ⟩
  · rintro ⟨π, hπ⟩
    refine ⟨π.trans σ.symm, ?_⟩
    rw [relabel_relabel]
    convert hπ using 2
    ext x; simp

lemma reflEquiv_relabel_self (B : Mat n) (σ : Equiv.Perm (Fin n)) : ReflEquiv B (relabel σ B) :=
  (reflEquiv_relabel_right B B σ).2 (reflEquiv_refl B)

lemma reflEquiv_relabel_left (B B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    ReflEquiv (relabel σ B) B' ↔ ReflEquiv B B' := by
  have h0 := reflEquiv_relabel_self B σ
  exact ⟨fun h => reflEquiv_trans h0 h, fun h => reflEquiv_trans (reflEquiv_symm h0) h⟩

/-! ### Mutation equivalence: reflections and relabelling -/

lemma mutEquiv_of_reflTransGen {B B' : Mat n} (h : Relation.ReflTransGen ReflStep B B') :
    ∃ ks : List (Fin n), mutateSeq ks B = B' := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hs ih =>
    obtain ⟨ks, hks⟩ := ih
    obtain ⟨k, -, rfl⟩ := hs
    exact ⟨ks ++ [k], by rw [mutateSeq_append, hks]; rfl⟩

lemma mutEquiv_of_reflEquiv {B B' : Mat n} (h : ReflEquiv B B') : MutEquiv B B' := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨ks, hks⟩ := mutEquiv_of_reflTransGen hπ
  exact ⟨ks, π, hks⟩

lemma mutEquiv_relabel_left {Q Q' : Mat n} (h : MutEquiv Q Q') (σ : Equiv.Perm (Fin n)) :
    MutEquiv (relabel σ Q) Q' := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks.map σ.symm, σ.trans π, ?_⟩
  have := relabel_mutateSeq σ (ks.map σ.symm) Q
  rw [List.map_map] at this
  have hid : (σ ∘ σ.symm) = id := by funext x; simp
  rw [hid, List.map_id] at this
  rw [← this, hks, relabel_relabel]

lemma mutEquiv_relabel_right {Q Q' : Mat n} (h : MutEquiv Q Q') (τ : Equiv.Perm (Fin n)) :
    MutEquiv Q (relabel τ Q') := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks, π.trans τ.symm, ?_⟩
  rw [hks, relabel_relabel]
  congr 1; ext x; simp

lemma mutEquiv_relabel_self (Q : Mat n) (τ : Equiv.Perm (Fin n)) : MutEquiv Q (relabel τ Q) :=
  ⟨[], τ.symm, by rw [relabel_symm]; rfl⟩

end CKFin

end QuiverMutation
