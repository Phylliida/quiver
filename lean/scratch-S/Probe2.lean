import QuiverMutation.WordProblem.BaseGroup
open WordProblem

/-- `a = of 0`, `b = of 1`; `aW i = b^{-i} a b^{i}`. -/
def aW (i : ℕ) : FreeGroup (Fin 2) := (FreeGroup.of 1)^(-(i:ℤ)) * FreeGroup.of 0 * (FreeGroup.of 1)^(i:ℤ)

def fA (k : ℕ) : FreeGroup (Fin (k+1)) →* FreeGroup (Fin 2) := FreeGroup.lift fun i => aW i.val

def ρ : FreeGroup (Fin 2) →* G := FreeGroup.lift ![T0, X]

theorem ρ_aW (i : ℕ) : ρ (aW i) = tt i 0 := by
  simp [aW, ρ, tt_eq]

theorem fA_inj (k : ℕ) : Function.Injective (fA k) := by
  have h : ρ.comp (fA k) =
      (SemidirectProduct.inl).comp (FreeGroup.map fun i : Fin (k+1) => ((i.val : ℤ), (0:ℤ))) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, fA, FreeGroup.lift_apply_of, ρ_aW, FreeGroup.map.of]; rfl
  have hinj : Function.Injective ((SemidirectProduct.inl (φ := shiftAut)).comp
      (FreeGroup.map fun i : Fin (k+1) => ((i.val : ℤ), (0:ℤ)))) := by
    refine SemidirectProduct.inl_injective.comp (FreeGroup.map_injective ?_)
    intro i j hij; simp at hij; exact Fin.ext (by exact_mod_cast hij)
  intro x y hxy
  apply hinj
  have := congrArg ρ hxy
  simpa [← h] using this

-- The B side inside `P ∗ F(a,b)`.
variable {P : Type} [Group P]

def bW (g : ℕ → P) (i : ℕ) : Monoid.Coprod P (FreeGroup (Fin 2)) :=
  Monoid.Coprod.inl (g i) * Monoid.Coprod.inr
    ((FreeGroup.of 0)^(-(i:ℤ)) * FreeGroup.of 1 * (FreeGroup.of 0)^(i:ℤ))

def fB (g : ℕ → P) (hg : g 0 = 1) (k : ℕ) : FreeGroup (Fin (k+1)) →* Monoid.Coprod P (FreeGroup (Fin 2)) :=
  FreeGroup.lift fun i => bW g i.val

def ρ' : FreeGroup (Fin 2) →* G := FreeGroup.lift ![X, T0]

theorem fB_inj (g : ℕ → P) (hg : g 0 = 1) (k : ℕ) : Function.Injective (fB g hg k) := by
  have h : (ρ'.comp Monoid.Coprod.snd).comp (fB g hg k) =
      (SemidirectProduct.inl).comp (FreeGroup.map fun i : Fin (k+1) => ((i.val : ℤ), (0:ℤ))) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    have : ρ' ((FreeGroup.of 0)^(-(i.val:ℤ)) * FreeGroup.of 1 * (FreeGroup.of 0)^(i.val:ℤ)) = tt i.val 0 := by
      simp [ρ', tt_eq]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, fB, FreeGroup.lift_apply_of, bW, map_mul,
      Monoid.Coprod.snd_apply_inl, Monoid.Coprod.snd_apply_inr, one_mul, this]
    simp only [MonoidHom.comp_apply, FreeGroup.map.of]; rfl
  have hinj : Function.Injective ((SemidirectProduct.inl (φ := shiftAut)).comp
      (FreeGroup.map fun i : Fin (k+1) => ((i.val : ℤ), (0:ℤ)))) := by
    refine SemidirectProduct.inl_injective.comp (FreeGroup.map_injective ?_)
    intro i j hij; simp at hij; exact Fin.ext (by exact_mod_cast hij)
  intro x y hxy
  apply hinj
  have := congrArg (ρ'.comp Monoid.Coprod.snd) hxy
  simpa [← h] using this
