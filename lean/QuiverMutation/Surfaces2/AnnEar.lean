import QuiverMutation.Surfaces2.Prop410All

/-!
# Attaching an ear; `B` of a subsurface is a full subquiver (SURF2, for [FN, Prop 16.10])

* `attachEar K b`: glue a new triangle `(0, 1, 2)` along its side `1` to the boundary segment `b` of `K` (the sides
  `0, 2` are new boundary segments).  It has an ear at `inr 0` whose removal is `K` (`earIso`).
* `Bmat_simple`: without self-folded triangles, `B(T)` is the signed count of consecutive arc sides.
* `Bmat_attachEar`: if `K` has no self-folded triangle, the arcs of `K` span a full subquiver of
  `B(attachEar K b)` equal to `B(K)`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- No folded darts (no self-folded triangles). -/
def NoSF (G : Gluing D) : Prop := ∀ d, ¬ G.Fold d

lemma NoSF.not_SF {G : Gluing D} (h : G.NoSF) (d : D) : ¬ G.SF d := by
  rintro (h1 | h1 | h1)
  · exact h d (Or.inl h1)
  · exact h (G.σ d) (Or.inl h1)
  · exact h (G.σ (G.σ d)) (Or.inl (by rw [h1, G.σ3]))

lemma NoSF.chi {G : Gluing D} (h : G.NoSF) (a : Arc G.α) (d : D) :
    G.chi a d = if arcOf G.α d = some a then 1 else 0 := by
  unfold Gluing.chi
  rw [G.piA_of_not_fold (h (rep a))]
  by_cases hd : arcOf G.α d = some a
  · rw [if_pos ⟨by rw [hd]; rfl, hd⟩, if_pos hd]
  · rw [if_neg (fun h' => hd h'.2), if_neg hd]

/-- `B(T)` without self-folded triangles. -/
lemma Bmat_simple {G : Gluing D} (h : G.NoSF) (a b : Arc G.α) :
    G.Bmat a b = ∑ d, ((if arcOf G.α d = some a then 1 else 0) * (if arcOf G.α (G.σ d) = some b then 1 else 0) -
      (if arcOf G.α d = some b then 1 else 0) * (if arcOf G.α (G.σ d) = some a then 1 else 0)) := by
  unfold Bmat
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [if_neg (h.not_SF d), h.chi, h.chi, h.chi, h.chi]

/-! ### Attaching an ear -/

/-- `α` of the ear attachment on old darts. -/
def eαO (K : Gluing D) (b d : D) : D ⊕ Fin 3 := if d = b then Sum.inr 1 else Sum.inl (K.α d)

/-- Attaching a triangle along its side `1` to the boundary segment `b`. -/
def attachEar (K : Gluing D) (b : D) (hb : K.α b = b) : Gluing (D ⊕ Fin 3) where
  σ := Sum.elim (fun d => Sum.inl (K.σ d)) (fun i => Sum.inr (hσ i))
  α := Sum.elim (K.eαO b) (fun i => ![Sum.inr 0, Sum.inl b, Sum.inr 2] i)
  σ3 := by
    rintro (d | i)
    · simp [K.σ3]
    · simp [hσ_three]
  σne := by
    rintro (d | i)
    · simp [K.σne]
    · simp [hσ_ne]
  α2 := by
    rintro (d | i)
    · simp only [Sum.elim_inl, eαO]
      by_cases h1 : d = b
      · subst h1; simp
      · have h2 : K.α d ≠ b := fun h => h1 ((K.α2 d).symm.trans ((congrArg K.α h).trans hb))
        simp [h1, h2, eαO, K.α2]
    · fin_cases i <;> simp [eαO]

variable (K : Gluing D) (b : D) (hb : K.α b = b)

@[simp] lemma attachEar_σ_inl (d : D) : (K.attachEar b hb).σ (Sum.inl d) = Sum.inl (K.σ d) := rfl
@[simp] lemma attachEar_σ_inr (i : Fin 3) : (K.attachEar b hb).σ (Sum.inr i) = Sum.inr (hσ i) := rfl
lemma attachEar_α_inl_of {d : D} (h : d ≠ b) : (K.attachEar b hb).α (Sum.inl d) = Sum.inl (K.α d) := by
  show K.eαO b d = _; unfold eαO; rw [if_neg h]
@[simp] lemma attachEar_α_b : (K.attachEar b hb).α (Sum.inl b) = Sum.inr 1 := by
  show K.eαO b b = _; unfold eαO; rw [if_pos rfl]
@[simp] lemma attachEar_α_inr0 : (K.attachEar b hb).α (Sum.inr 0) = Sum.inr 0 := rfl
@[simp] lemma attachEar_α_inr1 : (K.attachEar b hb).α (Sum.inr 1) = Sum.inl b := rfl
@[simp] lemma attachEar_α_inr2 : (K.attachEar b hb).α (Sum.inr 2) = Sum.inr 2 := rfl

/-- The three new darts. -/
def earSet : Finset (D ⊕ Fin 3) := {Sum.inr 0, Sum.inr 1, Sum.inr 2}

lemma mem_earSet (x : D ⊕ Fin 3) : x ∈ (earSet : Finset (D ⊕ Fin 3)) ↔ ∃ i, x = Sum.inr i := by
  unfold earSet
  constructor
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> exact ⟨_, h⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

lemma attachEar_isEar : IsEar (K.attachEar b hb) (Sum.inr 0) earSet where
  hs := rfl
  ha := rfl
  hu := by simp
  hT := fun d => by
    rw [mem_earSet]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (h | h | h) <;> exact ⟨_, h⟩

lemma inl_not_mem (d : D) : (Sum.inl d : D ⊕ Fin 3) ∉ (earSet : Finset (D ⊕ Fin 3)) := by
  rw [mem_earSet]; rintro ⟨i, h⟩; cases h

/-- Removing the attached ear gives back `K`. -/
def earIso : Iso (earRemove (K.attachEar_isEar b hb)) K where
  toEquiv :=
    { toFun := fun x => Sum.elim id (fun _ => b) x.1
      invFun := fun d => ⟨Sum.inl d, inl_not_mem d⟩
      left_inv := by
        rintro ⟨x | i, hx⟩
        · rfl
        · exact absurd ((mem_earSet _).mpr ⟨i, rfl⟩) hx
      right_inv := fun _ => rfl }
  map_σ := by
    rintro ⟨x | i, hx⟩
    · rfl
    · exact absurd ((mem_earSet _).mpr ⟨i, rfl⟩) hx
  map_α := by
    rintro ⟨x | i, hx⟩
    · show Sum.elim id (fun _ => b) ((earRemove (K.attachEar_isEar b hb)).α ⟨Sum.inl x, hx⟩).1 = K.α x
      unfold earRemove
      simp only
      by_cases h : x = b
      · subst h
        rw [dif_pos (by rw [attachEar_α_b, mem_earSet]; exact ⟨1, rfl⟩)]
        exact hb.symm
      · rw [dif_neg (by rw [attachEar_α_inl_of K b hb h]; exact inl_not_mem _)]
        show Sum.elim id (fun _ => b) ((K.attachEar b hb).α (Sum.inl x)) = K.α x
        rw [attachEar_α_inl_of K b hb h]; rfl
    · exact absurd ((mem_earSet _).mpr ⟨i, rfl⟩) hx

lemma earIso_symm_apply (d : D) : (K.earIso b hb).toEquiv.symm d = ⟨Sum.inl d, inl_not_mem d⟩ := rfl

lemma NoSF.attachEar {K : Gluing D} {b : D} (hb : K.α b = b) (h : K.NoSF) : (K.attachEar b hb).NoSF := by
  rintro (d | i) hf
  · rcases hf with hf | hf
    · by_cases h1 : d = b
      · subst h1; simp at hf
      · rw [attachEar_α_inl_of K b hb h1] at hf
        exact h d (Or.inl (Sum.inl_injective hf))
    · by_cases h1 : d = b
      · subst h1; simp at hf
      · rw [attachEar_α_inl_of K b hb h1] at hf
        exact h d (Or.inr (Sum.inl_injective hf))
  · fin_cases i <;> rcases hf with hf | hf <;> simp at hf

/-- The arcs of `K` as arcs of the ear attachment. -/
def inlArc (a : Arc K.α) : Arc (K.attachEar b hb).α :=
  ⟨Sym2.map Sum.inl a.1, by
    obtain ⟨d, hd, hda⟩ := a.2
    have hdb : d ≠ b := fun h => hd (h ▸ hb)
    refine ⟨Sum.inl d, by rw [attachEar_α_inl_of K b hb hdb]; exact fun h => hd (Sum.inl_injective h), ?_⟩
    rw [hda, attachEar_α_inl_of K b hb hdb]; rfl⟩

lemma inlArc_injective : Function.Injective (K.inlArc b hb) := by
  intro a a' h
  apply Subtype.ext
  have := congrArg Subtype.val h
  exact Sym2.map.injective Sum.inl_injective this

lemma arcOf_inl_iff (a : Arc K.α) (d : D) :
    arcOf (K.attachEar b hb).α (Sum.inl d) = some (K.inlArc b hb a) ↔ arcOf K.α d = some a := by
  rw [arcOf_eq_some_iff (K.attachEar b hb).α2, arcOf_eq_some_iff K.α2]
  obtain ⟨-, hra⟩ := rep_spec a
  have key : ∀ x : D ⊕ Fin 3, (x = rep (K.inlArc b hb a) ∨ x = (K.attachEar b hb).α (rep (K.inlArc b hb a))) ↔
      x ∈ (K.inlArc b hb a).1 := by
    intro x
    rw [(rep_spec (K.inlArc b hb a)).2]
    simp [Sym2.mem_iff]
  rw [key]
  show (Sum.inl d : D ⊕ Fin 3) ∈ Sym2.map Sum.inl a.1 ↔ _
  rw [Sym2.mem_map, hra]
  simp [Sym2.mem_iff]

lemma arcOf_inr_ne (a : Arc K.α) (i : Fin 3) :
    arcOf (K.attachEar b hb).α (Sum.inr i) ≠ some (K.inlArc b hb a) := by
  rw [Ne, arcOf_eq_some_iff (K.attachEar b hb).α2]
  have hmem : ∀ x : D ⊕ Fin 3, x ∈ (K.inlArc b hb a).1 → ∃ d, x = Sum.inl d := by
    intro x hx
    obtain ⟨d, -, rfl⟩ := Sym2.mem_map.mp hx
    exact ⟨d, rfl⟩
  intro h
  have h' : (Sum.inr i : D ⊕ Fin 3) ∈ (K.inlArc b hb a).1 := by
    rw [(rep_spec (K.inlArc b hb a)).2]
    rcases h with h | h <;> rw [h] <;> simp [Sym2.mem_iff]
  obtain ⟨d, hd⟩ := hmem _ h'
  cases hd

/-- **`B` of a subsurface**: attaching an ear to a triangulation without self-folded triangles keeps `B(K)` as
the full subquiver on the arcs of `K`. -/
theorem Bmat_attachEar (h : K.NoSF) (a a' : Arc K.α) :
    (K.attachEar b hb).Bmat (K.inlArc b hb a) (K.inlArc b hb a') = K.Bmat a a' := by
  rw [Bmat_simple (h.attachEar hb), Bmat_simple h, Fintype.sum_sum_type]
  have hr : ∀ i : Fin 3, ((if arcOf (K.attachEar b hb).α (Sum.inr i) = some (K.inlArc b hb a) then (1 : ℤ) else 0) *
      (if arcOf (K.attachEar b hb).α ((K.attachEar b hb).σ (Sum.inr i)) = some (K.inlArc b hb a') then 1 else 0) -
      (if arcOf (K.attachEar b hb).α (Sum.inr i) = some (K.inlArc b hb a') then 1 else 0) *
      (if arcOf (K.attachEar b hb).α ((K.attachEar b hb).σ (Sum.inr i)) = some (K.inlArc b hb a) then 1 else 0))
      = 0 := by
    intro i
    rw [if_neg (K.arcOf_inr_ne b hb a i), if_neg (K.arcOf_inr_ne b hb a' i)]
    ring
  rw [Finset.sum_eq_zero (fun i _ => hr i), add_zero]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [attachEar_σ_inl, arcOf_inl_iff]

end Gluing

end QuiverMutation.Surfaces
