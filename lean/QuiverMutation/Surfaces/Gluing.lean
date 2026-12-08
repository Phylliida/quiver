import QuiverMutation.Tang.GMat

/-!
# Triangulated surfaces as gluings of oriented triangles (SURF, milestone M1)

S. Fomin, M. Shapiro, D. Thurston, *Cluster algebras and triangulated surfaces. Part I: Cluster complexes*,
Acta Math. 201 (2008), arXiv math/0608367 — cited as [FST]. Blueprint: `docs/formalization-survey/surf/BLUEPRINT.md`.

## The encoding
[FST, Remark 2.8]: "An alternative approach to working with triangulated surfaces is to start with a finite
collection of disjoint oriented triangles, take a partial matching of their sides, then glue the triangles along
the matched sides, making sure that orientations match."  We encode exactly this.  A *gluing* on a finite type `D`
of *darts* (sides of the triangles, oriented by their triangle) consists of
* `σ : D → D` with `σ ∘ σ ∘ σ = id` and `σ d ≠ d`: the triangles are the `σ`-orbits (all of size 3) and `σ d` is
  the side following `d` in clockwise order (this fixes the orientation of every triangle);
* `α : D → D` with `α ∘ α = id`: the partial matching of sides; `α d = d` means that `d` is a boundary segment,
  otherwise `{d, α d}` is an arc of the triangulation.

The glued sides are the arcs of an ideal triangulation of the glued bordered surface with marked points (the
vertices); self-folded triangles are the triangles two of whose sides are glued to each other.

## Contents
* `Gluing`, `Arc` (arcs as unordered pairs `{d, α d}`), `arcOf`, `SF` (self-folded triangle), `piA` (the map
  `π_T` of [FST, Def 4.1]), `chi`, and the signed adjacency matrix `Bmat` ([FST, Def 4.1]).
* `Bmat_skew` and `abs_Bmat_le_two`: [FST, Def 4.1] "The matrix B is skew-symmetric, and all its entries are
  equal to 0, 1, −1, 2, or −2."
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

/-- A gluing of oriented triangles along a partial matching of their sides ([FST, Remark 2.8]). -/
structure Gluing (D : Type*) where
  /-- clockwise successor of a side inside its triangle -/
  σ : D → D
  /-- the gluing: `α d = d` for boundary segments, otherwise the side glued to `d` -/
  α : D → D
  σ3 : ∀ d, σ (σ (σ d)) = d
  σne : ∀ d, σ d ≠ d
  α2 : ∀ d, α (α d) = d

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Arcs of a gluing: the unordered pairs `{d, α d}` of glued sides.  Depends only on `α`, so flips (which change
`σ` only) do not change the index type. -/
abbrev Arc (α : D → D) := {s : Sym2 D // ∃ d, α d ≠ d ∧ s = s(d, α d)}

/-- The arc containing the dart `d` (`none` for a boundary segment). -/
def arcOf (α : D → D) (d : D) : Option (Arc α) :=
  if h : α d = d then none else some ⟨s(d, α d), d, h, rfl⟩

namespace Gluing

variable (G : Gluing D)

lemma σ_injective : Function.Injective G.σ := by
  intro a b h
  have := congrArg (fun x => G.σ (G.σ x)) h
  simpa [G.σ3] using this

lemma α_injective : Function.Injective G.α := by
  intro a b h
  have := congrArg G.α h
  simpa [G.α2] using this

lemma σσ_ne (d : D) : G.σ (G.σ d) ≠ d := by
  intro h
  apply G.σne d
  have := congrArg G.σ h
  rw [G.σ3] at this
  exact this.symm

lemma σ_ne_σσ (d : D) : G.σ d ≠ G.σ (G.σ d) := fun h => G.σne (G.σ d) h.symm

/-- The triangle of `d` is self-folded: two of its sides are glued to each other. -/
def SF (d : D) : Prop :=
  G.α d = G.σ d ∨ G.α (G.σ d) = G.σ (G.σ d) ∨ G.α (G.σ (G.σ d)) = d

instance (d : D) : Decidable (G.SF d) := by unfold SF; infer_instance

lemma SF_σ_iff (d : D) : G.SF (G.σ d) ↔ G.SF d := by
  unfold SF
  rw [G.σ3]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The dart `d` is a folded side of a self-folded triangle (its arc cannot be flipped, [FST, Def 3.5]). -/
def Fold (d : D) : Prop := G.α d = G.σ d ∨ G.α d = G.σ (G.σ d)

instance (d : D) : Decidable (G.Fold d) := by unfold Fold; infer_instance

/-- The value of `π_T` ([FST, Def 4.1]) on the arc of the dart `d`: the remaining side of the self-folded triangle
folded along it (`none` if that side is a boundary segment), and the arc itself otherwise. -/
def piD (d : D) : Option (Arc G.α) :=
  if G.α d = G.σ d then arcOf G.α (G.σ (G.σ d))
  else if G.α d = G.σ (G.σ d) then arcOf G.α (G.σ d)
  else arcOf G.α d

end Gluing

section arcs

variable {α : D → D}

lemma arcOf_eq_none_iff (d : D) : arcOf α d = none ↔ α d = d := by
  unfold arcOf; split_ifs with h <;> simp [h]

lemma arcOf_isSome_iff (d : D) : (arcOf α d).isSome ↔ α d ≠ d := by
  unfold arcOf; split_ifs with h <;> simp [h]

lemma arcOf_val {d : D} {a : Arc α} (h : arcOf α d = some a) : a.1 = s(d, α d) := by
  unfold arcOf at h
  split_ifs at h with h1
  cases h; rfl

lemma arcOf_ne {d : D} {a : Arc α} (h : arcOf α d = some a) : α d ≠ d := by
  unfold arcOf at h; split_ifs at h with h1; exact h1

lemma arcOf_alpha (hα : ∀ d, α (α d) = d) (d : D) : arcOf α (α d) = arcOf α d := by
  unfold arcOf
  by_cases h : α d = d
  · rw [dif_pos (by rw [h, h]), dif_pos h]
  · have h' : α (α d) ≠ α d := by rw [hα]; exact fun e => h e.symm
    rw [dif_neg h', dif_neg h]
    congr 1
    apply Subtype.ext
    simp only [hα]
    exact Sym2.eq_swap

/-- Two darts with the same arc are equal or glued. -/
lemma eq_or_eq_alpha_of_arcOf {d e : D} {a : Arc α} (hd : arcOf α d = some a) (he : arcOf α e = some a) :
    e = d ∨ e = α d := by
  have h1 := arcOf_val hd
  have h2 := arcOf_val he
  rw [h1] at h2
  rcases Sym2.eq_iff.mp h2 with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma arcOf_some_of_ne {d : D} (h : α d ≠ d) : ∃ a, arcOf α d = some a := by
  unfold arcOf; rw [dif_neg h]; exact ⟨_, rfl⟩

/-- A representative dart of an arc. -/
noncomputable def rep (a : Arc α) : D := a.2.choose

lemma rep_spec (a : Arc α) : α (rep a) ≠ rep a ∧ a.1 = s(rep a, α (rep a)) := a.2.choose_spec

lemma arcOf_rep (a : Arc α) : arcOf α (rep a) = some a := by
  unfold arcOf
  rw [dif_neg (rep_spec a).1]
  congr 1
  exact Subtype.ext (rep_spec a).2.symm

lemma arcOf_eq_some_iff (hα : ∀ d, α (α d) = d) (a : Arc α) (d : D) :
    arcOf α d = some a ↔ d = rep a ∨ d = α (rep a) := by
  constructor
  · intro h; exact eq_or_eq_alpha_of_arcOf (arcOf_rep a) h
  · rintro (rfl | rfl)
    · exact arcOf_rep a
    · rw [arcOf_alpha hα]; exact arcOf_rep a

end arcs

namespace Gluing

variable (G : Gluing D)

lemma piD_alpha (d : D) : G.piD (G.α d) = G.piD d := by
  unfold piD
  by_cases h1 : G.α d = G.σ d
  · -- e = α d = σ d; α e = d = σ² e
    have e1 : G.α (G.α d) ≠ G.σ (G.α d) := by
      rw [G.α2, h1]; exact fun h => G.σσ_ne d h.symm
    have e2 : G.α (G.α d) = G.σ (G.σ (G.α d)) := by rw [G.α2, h1, G.σ3]
    rw [if_neg e1, if_pos e2, if_pos h1, h1]
  · by_cases h2 : G.α d = G.σ (G.σ d)
    · have e1 : G.α (G.α d) = G.σ (G.α d) := by rw [G.α2, h2, G.σ3]
      rw [if_pos e1, if_neg h1, if_pos h2, h2, G.σ3]
    · have e1 : G.α (G.α d) ≠ G.σ (G.α d) := by
        rw [G.α2]; intro h
        apply h2
        have := congrArg (fun x => G.σ (G.σ x)) h
        simp only [G.σ3] at this
        exact this.symm
      have e2 : G.α (G.α d) ≠ G.σ (G.σ (G.α d)) := by
        rw [G.α2]; intro h
        apply h1
        have := congrArg G.σ h
        rw [G.σ3] at this
        exact this.symm
      rw [if_neg e1, if_neg e2, if_neg h1, if_neg h2, arcOf_alpha G.α2]

/-- The map `π_T` of [FST, Def 4.1] on arcs: `piA a = some r` if `a` is folded in a self-folded triangle whose
remaining side is the arc `r`, `piA a = none` if that remaining side is a boundary segment (then the surface
component is a once-punctured monogon and the row of `a` vanishes), and `piA a = some a` otherwise. -/
noncomputable def piA (a : Arc G.α) : Option (Arc G.α) := G.piD (rep a)

lemma piA_eq {a : Arc G.α} {d : D} (h : arcOf G.α d = some a) : G.piA a = G.piD d := by
  rcases eq_or_eq_alpha_of_arcOf (arcOf_rep a) h with rfl | rfl
  · rfl
  · rw [piD_alpha]; rfl

/-- `chi a d = 1` iff the side `d` is labelled `π_T(a)` (an arc), else `0`. -/
noncomputable def chi (a : Arc G.α) (d : D) : ℤ :=
  if (arcOf G.α d).isSome ∧ arcOf G.α d = G.piA a then 1 else 0

/-- The (generalized) signed adjacency matrix `B(T)` of [FST, Def 4.1]:
`B = Σ_Δ B^Δ` over the triangles `Δ` which are not self-folded, where `b^Δ_{ab} = 1` if `Δ` has sides labelled
`π(a)`, `π(b)` with `π(b)` following `π(a)` clockwise, `−1` if counter-clockwise, `0` otherwise.  The sum over the
three darts `d` of a non-self-folded triangle of `chi a d * chi b (σ d) − chi b d * chi a (σ d)` is exactly
`b^Δ_{ab}` (the three sides of such a triangle are pairwise distinct, so at most one dart carries each label). -/
noncomputable def Bmat : Matrix (Arc G.α) (Arc G.α) ℤ := fun a b =>
  ∑ d, if G.SF d then 0 else (G.chi a d * G.chi b (G.σ d) - G.chi b d * G.chi a (G.σ d))

/-- [FST, Def 4.1]: `B(T)` is skew-symmetric. -/
theorem Bmat_skew : Tang.GIsSkew G.Bmat := by
  intro a b
  unfold Bmat
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

lemma chi_nonneg (a : Arc G.α) (d : D) : 0 ≤ G.chi a d := by unfold chi; split_ifs <;> norm_num

lemma chi_le_one (a : Arc G.α) (d : D) : G.chi a d ≤ 1 := by unfold chi; split_ifs <;> norm_num

/-- The map `σ` as a permutation. -/
def σPerm : Equiv.Perm D where
  toFun := G.σ
  invFun := fun d => G.σ (G.σ d)
  left_inv := fun d => G.σ3 d
  right_inv := fun d => G.σ3 d

/-- Rewriting `B a b` as a sum over the darts labelled `π(a)`. -/
lemma Bmat_eq_sum (a b : Arc G.α) :
    G.Bmat a b = ∑ d, if G.SF d then 0 else G.chi a d * (G.chi b (G.σ d) - G.chi b (G.σ (G.σ d))) := by
  unfold Bmat
  have hre : (∑ d, if G.SF d then 0 else G.chi b d * G.chi a (G.σ d)) =
      ∑ d, if G.SF d then 0 else G.chi b (G.σ (G.σ d)) * G.chi a d := by
    refine Fintype.sum_equiv G.σPerm _ _ (fun d => ?_)
    simp only [σPerm, Equiv.coe_fn_mk, G.σ3, G.SF_σ_iff]
  have hsplit : (∑ d, if G.SF d then (0:ℤ) else (G.chi a d * G.chi b (G.σ d) - G.chi b d * G.chi a (G.σ d)))
      = (∑ d, if G.SF d then 0 else G.chi a d * G.chi b (G.σ d)) -
        ∑ d, if G.SF d then 0 else G.chi b d * G.chi a (G.σ d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [hsplit, hre, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

lemma chi_eq_zero_of_not_mem {a : Arc G.α} {d : D} (h : ∀ c, G.piA a = some c → d ≠ rep c ∧ d ≠ G.α (rep c)) :
    G.chi a d = 0 := by
  unfold chi
  rw [if_neg]
  rintro ⟨hs, he⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  rw [hc] at he
  have := (arcOf_eq_some_iff G.α2 c d).mp hc
  rcases this with h1 | h1
  · exact (h c he.symm).1 h1
  · exact (h c he.symm).2 h1

/-- [FST, Def 4.1]: all entries of `B(T)` are `0, ±1, ±2`. -/
theorem abs_Bmat_le_two (a b : Arc G.α) : |G.Bmat a b| ≤ 2 := by
  rw [Bmat_eq_sum]
  set f : D → ℤ := fun d =>
    if G.SF d then 0 else G.chi a d * (G.chi b (G.σ d) - G.chi b (G.σ (G.σ d))) with hf
  have hbound : ∀ d, |f d| ≤ G.chi a d := by
    intro d
    simp only [hf]
    split_ifs
    · simp [G.chi_nonneg]
    · have h1 := G.chi_nonneg b (G.σ d); have h2 := G.chi_le_one b (G.σ d)
      have h3 := G.chi_nonneg b (G.σ (G.σ d)); have h4 := G.chi_le_one b (G.σ (G.σ d))
      have h5 := G.chi_nonneg a d; have h6 := G.chi_le_one a d
      rw [abs_le]
      constructor <;> nlinarith
  calc |∑ d, f d| ≤ ∑ d, |f d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d, G.chi a d := Finset.sum_le_sum fun d _ => hbound d
    _ ≤ 2 := by
      cases hp : G.piA a with
      | none =>
        have : ∀ d, G.chi a d = 0 := fun d => G.chi_eq_zero_of_not_mem (by simp [hp])
        simp [this]
      | some c =>
        have hsub : ∀ d, d ∉ ({rep c, G.α (rep c)} : Finset D) → G.chi a d = 0 := by
          intro d hd
          apply G.chi_eq_zero_of_not_mem
          intro c' hc'
          rw [hp] at hc'; cases hc'
          simpa [not_or] using hd
        rw [← Finset.sum_subset (Finset.subset_univ ({rep c, G.α (rep c)} : Finset D))
          (fun d _ hd => hsub d hd)]
        calc ∑ d ∈ ({rep c, G.α (rep c)} : Finset D), G.chi a d
            ≤ ∑ d ∈ ({rep c, G.α (rep c)} : Finset D), (1 : ℤ) :=
              Finset.sum_le_sum fun d _ => G.chi_le_one a d
          _ = ({rep c, G.α (rep c)} : Finset D).card := by simp
          _ ≤ 2 := by exact_mod_cast Finset.card_le_two

end Gluing

end QuiverMutation.Surfaces
