import QuiverMutation.BMR.RelDescent

/-!
# BMR, step 3: the end state of the relative descent is acyclic

`docs/formalization-survey/bmr/BLUEPRINT.md` §5, **Proposition A**. Let the seed `t` be realized by
a noncrossing family `V` (`B = Cᵀ B₀ C`, `c`-vectors = classes), and let `f : Fin m ↪ Fin n`. If no
Hom-pair of `V` lies inside `range f`, then all `Hom` between distinct terms of `range f` vanish and
`t.B a b = ±(Ext¹(X_a, X_b) - Ext¹(X_b, X_a))` there (`bil_skew_cls`). Ordering the terms of
`range f` as "negative terms by exceptional position, then positive terms by exceptional position"
makes `t.B.submatrix f f` upper labelled.
-/

namespace QuiverMutation.BMR

open Matrix QuiverMutation.ST

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-- Entries of the exchange matrix of a seed realized by a family: `b_xy = ω([V x], [V y])`. -/
lemma seed_B_apply_eq_bil {t : Seed n} {V : Fin n → SRep k B0} (hB : t.B = t.Cᵀ * B0 * t.C)
    (hc : ∀ a, t.cvec a = (V a).cls) (x y : Fin n) :
    t.B x y = bil B0 (V x).cls (V y).cls := by
  rw [hB, transpose_mul_mul_apply_eq_dotProduct, hc, hc]
  rfl

/-- **Proposition A** (BLUEPRINT §5): if no Hom-pair lies inside `range f`, the full subquiver of
`t.B` on `range f` is acyclic. -/
theorem isAcyclic_submatrix_of_no_homPair (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {t : Seed n} {V : Fin n → SRep k B0} (hV : IsNoncrossing V) (hB : t.B = t.Cᵀ * B0 * t.C)
    (hc : ∀ a, t.cvec a = (V a).cls) {m : ℕ} (f : Fin m ↪ Fin n)
    (hno : ∀ a b, ¬ IsHomPair V (f a) (f b)) : IsAcyclic (t.B.submatrix f f) := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  -- the ranking `ρ`: negative terms first, each block by exceptional position
  let ρ : Fin m → ℕ := fun a => (if (V (f a)).s = 0 then n else 0) + (τ.symm (f a) : ℕ)
  have hρlt : ∀ a, (τ.symm (f a) : ℕ) < n := fun a => (τ.symm (f a)).isLt
  have hρinj : Function.Injective ρ := by
    intro a b hab
    have ha := hρlt a
    have hb := hρlt b
    simp only [ρ] at hab
    have hpos : (τ.symm (f a) : ℕ) = τ.symm (f b) := by
      split_ifs at hab <;> omega
    exact f.injective (τ.symm.injective (Fin.ext hpos))
  -- the key inequality
  have key : ∀ a b, ρ a < ρ b → 0 ≤ t.B (f a) (f b) := by
    intro a b hab
    have hne : a ≠ b := fun e => by rw [e] at hab; exact lt_irrefl _ hab
    have hfne : f a ≠ f b := f.injective.ne hne
    rw [seed_B_apply_eq_bil hB hc, bil_skew_cls hskew hup]
    have ha := hρlt a
    have hb := hρlt b
    -- exceptional order: an earlier position receives no `Hom`/`Ext¹` from a later one
    have hexc : (τ.symm (f a) : ℕ) < τ.symm (f b) →
        homDim (V (f b)).X (V (f a)).X = 0 ∧ extDim1 (V (f b)).X (V (f a)).X = 0 := by
      intro hlt
      have := hτ.2 (τ.symm (f a)) (τ.symm (f b)) (Fin.lt_def.2 hlt)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
    rcases hV.s_eq (f a) with ha0 | ha1 <;> rcases hV.s_eq (f b) with hb0 | hb1
    · -- both positive: `b_ab = Ext¹(X_a, X_b)`
      have hlt : (τ.symm (f a) : ℕ) < τ.symm (f b) := by
        simp only [ρ, ha0, hb0, if_true] at hab; omega
      obtain ⟨h1, h2⟩ := hexc hlt
      have h3 := hV.homDim_eq_zero_of_s_eq hfne (ha0.trans hb0.symm)
      rw [ha0, hb0, h1, h2, h3]
      simp
    · -- positive before negative is impossible in the ranking
      exfalso
      simp only [ρ, ha0, hb1, if_true] at hab
      norm_num at hab
      omega
    · -- negative `a`, positive `b`: `b_ab = Ext¹(X_b, X_a)`
      have h1 : homDim (V (f b)).X (V (f a)).X = 0 := by
        by_contra h
        exact hno b a ⟨hb0, ha1, h⟩
      obtain ⟨h2, h3⟩ := hV.homDim_eq_zero_of_neg_pos ha1 hb0
      rw [ha1, hb0, h1, h2, h3]
      simp
    · -- both negative: `b_ab = Ext¹(X_a, X_b)`
      have hlt : (τ.symm (f a) : ℕ) < τ.symm (f b) := by
        simp only [ρ, ha1, hb1] at hab; norm_num at hab; omega
      obtain ⟨h1, h2⟩ := hexc hlt
      have h3 := hV.homDim_eq_zero_of_s_eq hfne (ha1.trans hb1.symm)
      rw [ha1, hb1, h1, h2, h3]
      simp
  -- sort by `ρ`
  obtain ⟨π, hπ⟩ := exists_perm_lt_iff_of_injective ρ hρinj
  refine ⟨π, fun a b hab => ?_⟩
  simp only [relabel_apply, submatrix_apply]
  exact key _ _ ((hπ a b).2 hab)

end QuiverMutation.BMR
