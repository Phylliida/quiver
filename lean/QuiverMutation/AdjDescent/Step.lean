import QuiverMutation.AdjDescent.ClassLevel
import QuiverMutation.NoStuck

/-!
# A step of the adjacent descent exists (PROOF.md, "No stall")

`docs/adjacent-descent/PROOF.md`. In the situation of `ClassLevel.lean` (positive real roots `γ`
of `cartan B0` with upper unitriangular Euler Gram matrix), let `φ` be a functional with the
hypotheses of Lemma `nostuck` (generic, finite inversion set) that is positive on every `γ a`.

Main results (**Milestone C**):
* `exists_linExt_adjacent` (combinatorics of wiggles): for a wiggle-adjacent pair `a ≺ b` there is
  a reordering `π` that is a linear extension of `≺` in which `a, b` occupy consecutive positions.
  (Reorderings along linear extensions of `≺` keep the Gram matrix upper unitriangular,
  `isUnitri_comp_of_linExt`; they are what wiggles achieve.)
* `nostuck_pair`: for `a < b` with `α = χ_U(γ a, γ b) > 0`, one of the two Hurwitz directions lowers
  the height of the replaced vector: `|φ(s_{γ a} γ b)| < φ(γ b)` or `|φ(s_{γ b} γ a)| < φ(γ a)`
  (Lemma `nostuck`; the Cartan pairing equals `α` because the lower Gram triangle vanishes).
* `exists_wiggleAdj_step`: if some `a < b` has `χ_U(γ a, γ b) > 0`, some wiggle-adjacent pair has
  positive pairing and admits a height-lowering Hurwitz direction (Milestone B + `nostuck_pair`).
* `exists_step`: the same after reordering, with the Hurwitz moves `ST.hurwitz (cartan B0) (true, p)`
  (`(x, y) ↦ (s_x y, x)`) and `ST.hurwitz (cartan B0) (false, p)` (`(x, y) ↦ (y, s_y x)`) at
  consecutive positions `p, p + 1` of an upper unitriangular reordering.
-/

namespace QuiverMutation.AdjDescent

open Matrix

variable {n : ℕ}

/-! ### Bringing a wiggle-adjacent pair together -/

section Wiggles

variable {m : ℕ} {R : Fin m → Fin m → Prop} {a b : Fin m}

open Classical in
/-- Sorting class relative to the pair `(a, b)`: `1` for `a`, `2` for `b`, `3` for the other
successors of `a`, `0` for the rest. -/
noncomputable def sortClass (R : Fin m → Fin m → Prop) (a b x : Fin m) : ℕ :=
  if x = a then 1 else if x = b then 2 else if Prec R a x then 3 else 0

lemma sortClass_eq_one {x : Fin m} (h : sortClass R a b x = 1) : x = a := by
  unfold sortClass at h; split_ifs at h with h1 <;> first | exact h1 | omega

lemma sortClass_eq_two {x : Fin m} (h : sortClass R a b x = 2) : x = b := by
  unfold sortClass at h; split_ifs at h with h1 h2 <;> first | exact h2 | omega

lemma sortClass_a : sortClass R a b a = 1 := by simp [sortClass]

lemma sortClass_b (hab : a ≠ b) : sortClass R a b b = 2 := by simp [sortClass, hab.symm]

lemma sortClass_succ {x : Fin m} (hxa : x ≠ a) (hxb : x ≠ b) (h : Prec R a x) :
    sortClass R a b x = 3 := by simp [sortClass, hxa, hxb, h]

/-- The sorting class is monotone along `≺` when `a ≺ b` are wiggle-adjacent. -/
lemma sortClass_mono (hw : WiggleAdj R a b) (hab : Prec R a b) {x y : Fin m} (h : Prec R x y) :
    sortClass R a b x ≤ sortClass R a b y := by
  have hxy : x < y := h.lt
  have hab' : a < b := hw.1
  by_cases hxa : x = a
  · subst hxa
    have hya : y ≠ x := hxy.ne'
    rw [sortClass_a]
    by_cases hyb : y = b
    · subst hyb; rw [sortClass_b hya.symm]; omega
    · rw [sortClass_succ hya hyb h]; omega
  by_cases hxb : x = b
  · subst hxb
    have hya : y ≠ a := (hab'.trans hxy).ne'
    rw [sortClass_b (Ne.symm hxa), sortClass_succ hya hxy.ne' (hab.trans h)]; omega
  by_cases hax : Prec R a x
  · have hya : y ≠ a := ((Prec.lt hax).trans hxy).ne'
    have hyb : y ≠ b := by
      rintro rfl; exact hw.2 ⟨x, hax, h⟩
    rw [sortClass_succ hxa hxb hax, sortClass_succ hya hyb (hax.trans h)]
  · have : sortClass R a b x = 0 := by simp [sortClass, hxa, hxb, hax]
    omega

/-- **Wiggles.** If `a ≺ b` are wiggle-adjacent, some linear extension `π` of `≺` (position `p`
holds `π p`) puts `a` and `b` at consecutive positions. -/
theorem exists_linExt_adjacent (hw : WiggleAdj R a b) (hab : Prec R a b) :
    ∃ π : Equiv.Perm (Fin m), (∀ x y, Prec R x y → π.symm x < π.symm y) ∧
      ∃ (p : ℕ) (hp : p + 1 < m), π ⟨p, by omega⟩ = a ∧ π ⟨p + 1, hp⟩ = b := by
  let f : Fin m → ℕ ×ₗ ℕ := fun x => toLex (sortClass R a b x, (x : ℕ))
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Fin.ext (congrArg (fun z => (ofLex z).2) hxy)
  obtain ⟨π, hπ⟩ := ST.exists_perm_lt_iff_of_injective f hinj
  have hlt : ∀ x y, f x < f y ↔ π.symm x < π.symm y := by
    intro x y; rw [← hπ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hf : ∀ x y, f x < f y ↔ sortClass R a b x < sortClass R a b y ∨
      (sortClass R a b x = sortClass R a b y ∧ (x : ℕ) < y) := fun x y => Prod.Lex.toLex_lt_toLex
  have hab' : a < b := hw.1
  refine ⟨π, fun x y h => (hlt x y).1 ((hf x y).2 ?_), ?_⟩
  · rcases lt_or_eq_of_le (sortClass_mono hw hab h) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h.lt⟩
  · have hpq : π.symm a < π.symm b :=
      (hlt a b).1 ((hf a b).2 (Or.inl (by rw [sortClass_a, sortClass_b hab'.ne]; omega)))
    have hpq' : (π.symm a : ℕ) < π.symm b := hpq
    have hq : (π.symm b : ℕ) = π.symm a + 1 := by
      by_contra hne
      have hr : (π.symm a : ℕ) + 1 < m := by omega
      set r : Fin m := ⟨π.symm a + 1, hr⟩ with hrdef
      have h1 : π.symm a < π.symm (π r) := by
        rw [Equiv.symm_apply_apply]; exact Fin.lt_def.2 (by simp [r])
      have h2 : π.symm (π r) < π.symm b := by
        rw [Equiv.symm_apply_apply]; exact Fin.lt_def.2 (by simp [r]; omega)
      have e1 := (hf _ _).1 ((hlt _ _).2 h1)
      have e2 := (hf _ _).1 ((hlt _ _).2 h2)
      rw [sortClass_a] at e1
      rw [sortClass_b hab'.ne] at e2
      have hc1 : sortClass R a b (π r) = 1 ∨ sortClass R a b (π r) = 2 := by omega
      rcases hc1 with hc | hc
      · have := sortClass_eq_one hc
        rw [← this, Equiv.symm_apply_apply] at h1
        exact lt_irrefl _ h1
      · have := sortClass_eq_two hc
        rw [← this, Equiv.symm_apply_apply] at h2
        exact lt_irrefl _ h2
    refine ⟨π.symm a, by omega, ?_, ?_⟩
    · simp
    · have : (⟨(π.symm a : ℕ) + 1, by omega⟩ : Fin m) = π.symm b := Fin.ext hq.symm
      rw [this, Equiv.apply_symm_apply]

end Wiggles

/-! ### The Gram matrix under reorderings, Cartan vs Euler pairing -/

variable {B0 : Mat n}

/-- Reordering along a linear extension of the precedence keeps the Gram matrix upper
unitriangular. -/
lemma isUnitri_comp_of_linExt {m : ℕ} {γ : Fin m → Vec n}
    (hdiag : ∀ a, bil (companion B0) (γ a) (γ a) = 1)
    (hlow : ∀ a b, b < a → bil (companion B0) (γ a) (γ b) = 0)
    (π : Equiv.Perm (Fin m)) (hπ : ∀ x y, Prec (clsRel B0 γ) x y → π.symm x < π.symm y) :
    (∀ p, bil (companion B0) (γ (π p)) (γ (π p)) = 1) ∧
      ∀ p q, q < p → bil (companion B0) (γ (π p)) (γ (π q)) = 0 := by
  refine ⟨fun p => hdiag _, fun p q hqp => ?_⟩
  by_contra hne
  rcases lt_trichotomy (π p) (π q) with h | h | h
  · have := hπ _ _ (Relation.TransGen.single ⟨h, hne⟩)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact lt_asymm hqp this
  · exact hqp.ne (π.injective h).symm
  · exact hne (hlow _ _ h)

lemma bil_cartan_eq (hskew : IsSkew B0) (hup : UpperLabelled B0) (x y : Vec n) :
    bil (cartan B0) x y = bil (companion B0) x y + bil (companion B0) y x := by
  rw [cartan_eq_companion_add hskew hup]
  simp only [bil, Matrix.add_mulVec, dotProduct_add]
  congr 1
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-! ### `nostuck` for a pair -/

/-- **One of the two Hurwitz directions lowers a height** (Lemma `nostuck`). For `a < b` with
`α = χ_U(γ a, γ b) > 0` in a family with upper unitriangular Gram matrix and positive heights:
`|φ(s_{γ a} γ b)| < φ(γ b)` (the move `(x, y) ↦ (s_x y, x)` lowers the height of `y`) or
`|φ(s_{γ b} γ a)| < φ(γ a)` (the move `(x, y) ↦ (y, s_y x)` lowers the height of `x`). Here
`s_{γ a} γ b = γ b - α γ a` and `s_{γ b} γ a = γ a - α γ b` (`reflMat_mulVec_pair`). -/
theorem nostuck_pair (hskew : IsSkew B0) (hup : UpperLabelled B0) {m : ℕ} (γ : Fin m → Vec n)
    (hroot : ∀ a, IsRealRoot (cartan B0) (γ a))
    (hdiag : ∀ a, bil (companion B0) (γ a) (γ a) = 1)
    (hlow : ∀ a b, b < a → bil (companion B0) (γ a) (γ b) = 0)
    {φ : Fin n → ℝ} (hgen : Generic B0 φ) (hfin : (InvSet B0 φ).Finite)
    (hφ : ∀ a, 0 < ev φ (γ a)) {a b : Fin m} (hab : a < b)
    (hα : 0 < bil (companion B0) (γ a) (γ b)) :
    |ev φ (reflMat (cartan B0) (γ a) *ᵥ γ b)| < ev φ (γ b) ∨
      |ev φ (reflMat (cartan B0) (γ b) *ᵥ γ a)| < ev φ (γ a) := by
  have hc : bil (cartan B0) (γ a) (γ b) = bil (companion B0) (γ a) (γ b) := by
    rw [bil_cartan_eq hskew hup, hlow b a hab, add_zero]
  have hc' : bil (cartan B0) (γ b) (γ a) = bil (companion B0) (γ a) (γ b) := by
    rw [bil_comm (isCartanLike_cartan hskew), hc]
  have hne : γ a ≠ γ b := by
    intro h
    have h1 := hlow b a hab
    rw [h, hdiag] at h1
    exact one_ne_zero h1
  have key := nostuck hskew hgen hfin ⟨hroot a, hφ a⟩ ⟨hroot b, hφ b⟩ hne (hc ▸ hα)
  have e1 : ev φ (reflMat (cartan B0) (γ a) *ᵥ γ b) =
      ev φ (γ b) - (bil (cartan B0) (γ a) (γ b) : ℝ) * ev φ (γ a) := by
    rw [reflMat_mulVec, sub_eq_add_neg, ev_add, ev_neg, ev_smul, ← sub_eq_add_neg]
  have e2 : ev φ (reflMat (cartan B0) (γ b) *ᵥ γ a) =
      ev φ (γ a) - (bil (cartan B0) (γ a) (γ b) : ℝ) * ev φ (γ b) := by
    rw [reflMat_mulVec, sub_eq_add_neg, ev_add, ev_neg, ev_smul, ← sub_eq_add_neg, hc', hc]
  rw [e1, e2]
  exact key.symm

/-- The two Hurwitz images of a pair `a < b` with zero lower Gram entry, explicitly. -/
lemma reflMat_mulVec_pair (hskew : IsSkew B0) (hup : UpperLabelled B0) {m : ℕ}
    (γ : Fin m → Vec n) {a b : Fin m} (hlow : bil (companion B0) (γ b) (γ a) = 0) :
    reflMat (cartan B0) (γ a) *ᵥ γ b = γ b - bil (companion B0) (γ a) (γ b) • γ a ∧
      reflMat (cartan B0) (γ b) *ᵥ γ a = γ a - bil (companion B0) (γ a) (γ b) • γ b := by
  have hc : bil (cartan B0) (γ a) (γ b) = bil (companion B0) (γ a) (γ b) := by
    rw [bil_cartan_eq hskew hup, hlow, add_zero]
  have hc' : bil (cartan B0) (γ b) (γ a) = bil (companion B0) (γ a) (γ b) := by
    rw [bil_comm (isCartanLike_cartan hskew), hc]
  exact ⟨by rw [reflMat_mulVec, hc], by rw [reflMat_mulVec, hc']⟩

/-! ### Milestone C -/

/-- **Milestone C (no stall, with the step).** In the situation of `exists_wiggleAdj_pos`, with `φ`
generic, of finite inversion set and positive on every `γ a`: if some `a < b` has
`χ_U(γ a, γ b) > 0`, some wiggle-adjacent pair `a < b` has `χ_U(γ a, γ b) > 0` and one of its two
Hurwitz directions lowers the height of the replaced vector. -/
theorem exists_wiggleAdj_step (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (γ : Fin n → Vec n) (hroot : ∀ a, IsRealRoot (cartan B0) (γ a)) (hpos : ∀ a, Nonneg (γ a))
    (hgram : IsUnitri (Matrix.of fun a b => bil (companion B0) (γ a) (γ b)))
    {φ : Fin n → ℝ} (hgen : Generic B0 φ) (hfin : (InvSet B0 φ).Finite)
    (hφ : ∀ a, 0 < ev φ (γ a))
    (h : ∃ a b, a < b ∧ 0 < bil (companion B0) (γ a) (γ b)) :
    ∃ a b, WiggleAdj (clsRel B0 γ) a b ∧ 0 < bil (companion B0) (γ a) (γ b) ∧
      (|ev φ (reflMat (cartan B0) (γ a) *ᵥ γ b)| < ev φ (γ b) ∨
        |ev φ (reflMat (cartan B0) (γ b) *ᵥ γ a)| < ev φ (γ a)) := by
  obtain ⟨a, b, hw, hα⟩ := exists_wiggleAdj_pos hskew hup γ hroot hpos hgram h
  refine ⟨a, b, hw, hα, nostuck_pair hskew hup γ hroot (fun a => by simpa using hgram.diag a)
    (fun a b h => by simpa using hgram.lower a b h) hgen hfin hφ hw.1 hα⟩

/-- **Milestone C, adjacent form.** Under the hypotheses of `exists_wiggleAdj_step`, there is a
reordering `π` along a linear extension of the precedence (so the reordered Gram matrix is again
upper unitriangular: what wiggles achieve) and a position `p` with positive pairing between the
terms at `p` and `p + 1`, such that one of the Hurwitz moves `σ_p : (x, y) ↦ (s_x y, x)` or
`σ_p⁻¹ : (x, y) ↦ (y, s_y x)` (`ST.hurwitz (cartan B0) (true/false, p)`) strictly lowers the height
of the replaced vector (after the sign flip, the height of `v` is `|φ(v)|`). -/
theorem exists_step (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (γ : Fin n → Vec n) (hroot : ∀ a, IsRealRoot (cartan B0) (γ a)) (hpos : ∀ a, Nonneg (γ a))
    (hgram : IsUnitri (Matrix.of fun a b => bil (companion B0) (γ a) (γ b)))
    {φ : Fin n → ℝ} (hgen : Generic B0 φ) (hfin : (InvSet B0 φ).Finite)
    (hφ : ∀ a, 0 < ev φ (γ a))
    (h : ∃ a b, a < b ∧ 0 < bil (companion B0) (γ a) (γ b)) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ x y, Prec (clsRel B0 γ) x y → π.symm x < π.symm y) ∧
      IsUnitri (Matrix.of fun p q => bil (companion B0) (γ (π p)) (γ (π q))) ∧
      ∃ (p : ℕ) (hp : p + 1 < n),
        0 < bil (companion B0) (γ (π ⟨p, by omega⟩)) (γ (π ⟨p + 1, hp⟩)) ∧
        (|ev φ (ST.hurwitz (cartan B0) (true, p) (γ ∘ π) ⟨p, by omega⟩)| <
            ev φ (γ (π ⟨p + 1, hp⟩)) ∨
          |ev φ (ST.hurwitz (cartan B0) (false, p) (γ ∘ π) ⟨p + 1, hp⟩)| <
            ev φ (γ (π ⟨p, by omega⟩))) := by
  have hdiag : ∀ a, bil (companion B0) (γ a) (γ a) = 1 := fun a => by simpa using hgram.diag a
  have hlow : ∀ a b, b < a → bil (companion B0) (γ a) (γ b) = 0 :=
    fun a b h => by simpa using hgram.lower a b h
  obtain ⟨a, b, hw, hα, hstep⟩ :=
    exists_wiggleAdj_step hskew hup γ hroot hpos hgram hgen hfin hφ h
  have hab : Prec (clsRel B0 γ) a b := Relation.TransGen.single ⟨hw.1, hα.ne'⟩
  obtain ⟨π, hπ, p, hp, hpa, hpb⟩ := exists_linExt_adjacent hw hab
  obtain ⟨hd', hl'⟩ := isUnitri_comp_of_linExt hdiag hlow π hπ
  refine ⟨π, hπ, ⟨fun q => by simpa using hd' q, fun q r h => by simpa using hl' q r h⟩, p, hp,
    by rw [hpa, hpb]; exact hα, ?_⟩
  have e1 : ST.hurwitz (cartan B0) (true, p) (γ ∘ π) ⟨p, by omega⟩ =
      reflMat (cartan B0) (γ a) *ᵥ γ b := by
    simp only [ST.hurwitz, dif_pos hp, if_true, Function.comp_apply, hpa, hpb]
  have e2 : ST.hurwitz (cartan B0) (false, p) (γ ∘ π) ⟨p + 1, hp⟩ =
      reflMat (cartan B0) (γ b) *ᵥ γ a := by
    simp only [ST.hurwitz, dif_pos hp, Function.comp_apply, hpa, hpb]
    simp
  rw [e1, e2, hpa, hpb]
  exact hstep

end QuiverMutation.AdjDescent
