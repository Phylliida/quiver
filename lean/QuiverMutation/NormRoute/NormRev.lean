import QuiverMutation.NormRoute.NormDefs

/-!
# The norm theorem, reverse direction (norm route, N2)

`docs/size-reduction/NORM-ROUTE-BRIEF.md`. Put `S = ψ(R) ∪ σJ(ψ(R)) ⊆ J` (`ψ = subst hJn ∘ tau`) and
`C = J / ⟨⟨S⟩⟩`; `σJ` induces an involution `σC` of `C`. The auxiliary group is
`(C × C) ⋊ ℤ` with the generator acting by `ρ(x, y) = (σC y, x)` (`ρ⁴ = 1`), and `F(T, G)` maps to it by
`T ↦ t`, `G ↦ (c̄, 1)` (`Ev`). Then `Ev ∘ κ = (1, ·) ∘ iota`, every norm relator `θ(g) g` (`g ∈ TLN`) maps to `1`
(`N_le_ker`), and `z_u ↦ (1, ψ[x, u])`. With the σ-symmetric CEP (`symm_twist_mem_iff`):

* **`norm_rev`**: `z_u ∈ ⟨⟨θ(g) g : g ∈ TLN⟩⟩ → u = 1`.
-/

namespace NormRoute

open SmallCancel SmallCancel.Embed SmallCancel.FP SmallCancel.TheoremJ Tang WordProblem Monoid Multiplicative
open scoped commutatorElement

theorem σJ_σJ (x : J) : σJ (σJ x) = x := by
  have : σJ.comp σJ = MonoidHom.id J := by
    refine CoprodI.ext_hom _ _ fun i => MonoidHom.ext fun y => ?_
    simp [σJ, σL_σL]
  exact DFunLike.congr_fun this x

theorem tJ_cancel (i : Fin 3) (x : J) : tJ i * (tJ i * x) = x := by
  rw [← mul_assoc, tJ_mul_self, one_mul]

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

/-- `ψ = subst hJn ∘ tau`. -/
def ψn : FreeGroup (Fin (k + 1)) →* J := (Embed.subst (hJn ξ)).comp tau

/-- `S = ψ(R) ∪ σJ(ψ(R))`. -/
def Sn : Set J := ψn ξ '' relSet (liftRels rels) ∪ σJ '' (ψn ξ '' relSet (liftRels rels))

/-- `C = J / ⟨⟨S⟩⟩`. -/
abbrev CN := J ⧸ Subgroup.normalClosure (Sn rels ξ)

theorem σJ_Sn : ∀ s ∈ Sn rels ξ, σJ s ∈ Sn rels ξ := by
  rintro s (hs | ⟨t, ht, rfl⟩)
  · exact Or.inr ⟨s, hs, rfl⟩
  · rw [σJ_σJ]; exact Or.inl ht

/-- The involution of `C`. -/
def σC : CN rels ξ →* CN rels ξ :=
  QuotientGroup.map _ _ σJ (normalClosure_le_comap σJ (σJ_Sn rels ξ))

theorem σC_mk (x : J) : σC rels ξ (QuotientGroup.mk x) = QuotientGroup.mk (σJ x) := rfl

theorem σC_σC (x : CN rels ξ) : σC rels ξ (σC rels ξ x) = x := by
  induction x using QuotientGroup.induction_on with
  | H y => rw [σC_mk, σC_mk, σJ_σJ]

/-- `ρ(x, y) = (σC y, x)`. -/
def ρC : MulAut (CN rels ξ × CN rels ξ) where
  toFun p := (σC rels ξ p.2, p.1)
  invFun p := (p.2, σC rels ξ p.1)
  left_inv p := by simp [σC_σC]
  right_inv p := by simp [σC_σC]
  map_mul' p q := by simp

theorem ρC_apply (p : CN rels ξ × CN rels ξ) : ρC rels ξ p = (σC rels ξ p.2, p.1) := rfl

theorem ρC_inv_apply (p : CN rels ξ × CN rels ξ) : (ρC rels ξ)⁻¹ p = (p.2, σC rels ξ p.1) := rfl

/-- The auxiliary group `(C × C) ⋊ ℤ`. -/
abbrev AN := (CN rels ξ × CN rels ξ) ⋊[zpowersHom (MulAut (CN rels ξ × CN rels ξ)) (ρC rels ξ)] Multiplicative ℤ

/-- `T ↦ t`. -/
def tN : AN rels ξ := SemidirectProduct.inr (ofAdd 1)

/-- `c̄ = s₁s₀ ∈ C`. -/
def cbar : CN rels ξ := QuotientGroup.mk (tJ 1 * tJ 0)

/-- `G ↦ (c̄, 1)`. -/
def gN : AN rels ξ := SemidirectProduct.inl (cbar rels ξ, 1)

/-- `F(T, G) → (C × C) ⋊ ℤ`. -/
def Ev : FreeGroup (Fin 2) →* AN rels ξ := FreeGroup.lift ![tN rels ξ, gN rels ξ]

theorem Ev_T : Ev rels ξ (FreeGroup.of 0) = tN rels ξ := by simp [Ev]

theorem Ev_G : Ev rels ξ (FreeGroup.of 1) = gN rels ξ := by simp [Ev]

theorem tN_conj (p : CN rels ξ × CN rels ξ) :
    tN rels ξ * SemidirectProduct.inl p * (tN rels ξ)⁻¹ = SemidirectProduct.inl (ρC rels ξ p) := by
  rw [tN, ← map_inv, ← SemidirectProduct.inl_aut]
  simp

theorem tN_conj' (p : CN rels ξ × CN rels ξ) :
    (tN rels ξ)⁻¹ * SemidirectProduct.inl p * tN rels ξ = SemidirectProduct.inl ((ρC rels ξ)⁻¹ p) := by
  have h := tN_conj rels ξ ((ρC rels ξ)⁻¹ p)
  rw [show ρC rels ξ ((ρC rels ξ)⁻¹ p) = p from MulEquiv.apply_symm_apply _ _] at h
  rw [← h]
  group

theorem tN_pow_conj (p : CN rels ξ × CN rels ξ) :
    (tN rels ξ ^ 4)⁻¹ * SemidirectProduct.inl p * tN rels ξ ^ 4 = SemidirectProduct.inl p := by
  have h1 : tN rels ξ ^ 4 * SemidirectProduct.inl p * (tN rels ξ ^ 4)⁻¹ = SemidirectProduct.inl p := by
    have e : tN rels ξ ^ 4 * SemidirectProduct.inl p * (tN rels ξ ^ 4)⁻¹ =
        tN rels ξ * (tN rels ξ * (tN rels ξ * (tN rels ξ * SemidirectProduct.inl p * (tN rels ξ)⁻¹) *
          (tN rels ξ)⁻¹) * (tN rels ξ)⁻¹) * (tN rels ξ)⁻¹ := by
      rw [show tN rels ξ ^ 4 = tN rels ξ * tN rels ξ * tN rels ξ * tN rels ξ by simp [pow_succ]]
      group
    rw [e, tN_conj, tN_conj, tN_conj, tN_conj]
    congr 1
    simp [ρC_apply, σC_σC]
  calc (tN rels ξ ^ 4)⁻¹ * SemidirectProduct.inl p * tN rels ξ ^ 4
      = (tN rels ξ ^ 4)⁻¹ * (tN rels ξ ^ 4 * SemidirectProduct.inl p * (tN rels ξ ^ 4)⁻¹) * tN rels ξ ^ 4 := by
        rw [h1]
    _ = SemidirectProduct.inl p := by group

/-- The quotient map `J → C`. -/
abbrev mkC : J →* CN rels ξ := QuotientGroup.mk' _

theorem mkC_tJ2 : σC rels ξ (cbar rels ξ) = mkC rels ξ (tJ 2 * tJ 0) := by
  rw [cbar, σC_mk, map_mul, σJ_tJ, σJ_tJ]; rfl

/-- **`Ev ∘ κ = (1, ·) ∘ iota`.** -/
theorem Ev_κ : (Ev rels ξ).comp κ =
    (SemidirectProduct.inl.comp (MonoidHom.inr _ _)).comp ((mkC rels ξ).comp iota) := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i
  · show Ev rels ξ (FreeGroup.mk [(0, true), (1, true), (0, false)]) = _
    rw [show FreeGroup.mk [((0 : Fin 2), true), (1, true), (0, false)] =
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ from rfl, map_mul, map_mul, map_inv, Ev_T, Ev_G,
      gN, tN_conj, ρC_apply]
    simp [iota, cbar]
  · show Ev rels ξ (FreeGroup.mk [(0, false), (1, true), (0, true)]) = _
    rw [show FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true)] =
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 from rfl, map_mul, map_mul, map_inv, Ev_T, Ev_G,
      gN, tN_conj', ρC_inv_apply]
    simp only [map_one, mkC_tJ2]
    simp [iota]

theorem Ev_κ_apply (w : FreeGroup (Fin 2)) :
    Ev rels ξ (κ w) = SemidirectProduct.inl (1, mkC rels ξ (iota w)) := by
  have := DFunLike.congr_fun (Ev_κ rels ξ) w
  simpa using this

theorem σL_zero : σL 0 = 0 := by decide
theorem σL_one : σL 1 = 2 := by decide
theorem σL_two : σL 2 = 1 := by decide

theorem iota_of0 : iota (FreeGroup.of 0) = tJ 1 * tJ 0 := by simp [iota]
theorem iota_of1 : iota (FreeGroup.of 1) = tJ 2 * tJ 0 := by simp [iota]

/-- **`Ev ∘ θ ∘ κ = (1, ·) ∘ (conj s₀ ∘ σJ) ∘ iota`.** -/
theorem Ev_θκ : ((Ev rels ξ).comp thetaA).comp κ =
    (SemidirectProduct.inl.comp (MonoidHom.inr _ _)).comp
      ((mkC rels ξ).comp (((MulAut.conj (tJ 0)).toMonoidHom.comp σJ).comp iota)) := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have hθ : thetaA (FreeGroup.mk [((0 : Fin 2), true), (1, true), (0, false)]) =
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 := by
      rw [show FreeGroup.mk [((0 : Fin 2), true), (1, true), (0, false)] =
        FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ from rfl]
      simp [thetaA_of]
    have hJ1 : (σJ (tJ 1 * tJ 0))⁻¹ = tJ 0 * σJ (iota (FreeGroup.of 0)) * (tJ 0)⁻¹ := by
      simp [iota_of0, σJ_tJ, σL_zero, σL_one, tJ_inv, mul_assoc, tJ_cancel, tJ_mul_self]
    show Ev rels ξ (thetaA (FreeGroup.mk [(0, true), (1, true), (0, false)])) = _
    calc Ev rels ξ (thetaA (FreeGroup.mk [(0, true), (1, true), (0, false)]))
        = (tN rels ξ)⁻¹ * SemidirectProduct.inl ((cbar rels ξ, 1)⁻¹) * tN rels ξ := by
          rw [hθ, map_mul, map_mul, map_inv, map_inv, Ev_T, Ev_G, gN, ← map_inv]
      _ = SemidirectProduct.inl ((1 : CN rels ξ), mkC rels ξ ((σJ (tJ 1 * tJ 0))⁻¹)) := by
          rw [tN_conj', ρC_inv_apply]
          simp [cbar, σC_mk]
      _ = SemidirectProduct.inl ((1 : CN rels ξ), mkC rels ξ (tJ 0 * σJ (iota (FreeGroup.of 0)) * (tJ 0)⁻¹)) := by
          rw [hJ1]
  · have hθ : thetaA (FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true)]) =
        FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ := by
      rw [show FreeGroup.mk [((0 : Fin 2), false), (1, true), (0, true)] =
        (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 from rfl]
      simp [thetaA_of]
    have hJ1 : (tJ 1 * tJ 0)⁻¹ = tJ 0 * σJ (iota (FreeGroup.of 1)) * (tJ 0)⁻¹ := by
      simp [iota_of1, σJ_tJ, σL_zero, σL_two, tJ_inv, mul_assoc, tJ_cancel, tJ_mul_self]
    show Ev rels ξ (thetaA (FreeGroup.mk [(0, false), (1, true), (0, true)])) = _
    calc Ev rels ξ (thetaA (FreeGroup.mk [(0, false), (1, true), (0, true)]))
        = tN rels ξ * SemidirectProduct.inl ((cbar rels ξ, 1)⁻¹) * (tN rels ξ)⁻¹ := by
          rw [hθ, map_mul, map_mul, map_inv, map_inv, Ev_T, Ev_G, gN, ← map_inv]
      _ = SemidirectProduct.inl ((1 : CN rels ξ), mkC rels ξ ((tJ 1 * tJ 0)⁻¹)) := by
          rw [tN_conj, ρC_apply]
          simp [cbar]
      _ = SemidirectProduct.inl ((1 : CN rels ξ), mkC rels ξ (tJ 0 * σJ (iota (FreeGroup.of 1)) * (tJ 0)⁻¹)) := by
          rw [hJ1]

theorem Ev_θκ_apply (w : FreeGroup (Fin 2)) :
    Ev rels ξ (thetaA (κ w)) =
      SemidirectProduct.inl (1, mkC rels ξ (tJ 0 * σJ (iota w) * (tJ 0)⁻¹)) := by
  have := DFunLike.congr_fun (Ev_θκ rels ξ) w
  simpa using this

/-! ### The norm relators die -/

theorem J_acd : tJ 0 * σJ (iota (FreeGroup.of 0 * FreeGroup.of 1)) * (tJ 0)⁻¹ *
    iota (FreeGroup.of 0 * FreeGroup.of 1) = 1 := by
  simp [map_mul, iota_of0, iota_of1, σJ_tJ, σL_zero, σL_one, σL_two, tJ_inv, mul_assoc, tJ_cancel, tJ_mul_self]

theorem J_adc : tJ 0 * σJ (iota (FreeGroup.of 1 * FreeGroup.of 0)) * (tJ 0)⁻¹ *
    iota (FreeGroup.of 1 * FreeGroup.of 0) = 1 := by
  simp [map_mul, iota_of0, iota_of1, σJ_tJ, σL_zero, σL_one, σL_two, tJ_inv, mul_assoc, tJ_cancel, tJ_mul_self]

theorem Ev_aX (X : FreeGroup (Fin 2)) (hX : tJ 0 * σJ (iota X) * (tJ 0)⁻¹ * iota X = 1) :
    Ev rels ξ (thetaA (FreeGroup.of 1 * κ X) * (FreeGroup.of 1 * κ X)) = 1 := by
  calc Ev rels ξ (thetaA (FreeGroup.of 1 * κ X) * (FreeGroup.of 1 * κ X))
      = Ev rels ξ ((FreeGroup.of 1)⁻¹ * thetaA (κ X) * (FreeGroup.of 1 * κ X)) := by
        rw [map_mul thetaA, thetaA_of]
    _ = (gN rels ξ)⁻¹ * Ev rels ξ (thetaA (κ X)) * (gN rels ξ * Ev rels ξ (κ X)) := by
        simp only [map_mul, map_inv, Ev_G]
    _ = SemidirectProduct.inl ((cbar rels ξ, (1 : CN rels ξ))⁻¹) *
          SemidirectProduct.inl (1, mkC rels ξ (tJ 0 * σJ (iota X) * (tJ 0)⁻¹)) *
          (SemidirectProduct.inl (cbar rels ξ, 1) * SemidirectProduct.inl (1, mkC rels ξ (iota X))) := by
        rw [Ev_θκ_apply, Ev_κ_apply, gN, ← map_inv]
    _ = SemidirectProduct.inl (((cbar rels ξ, (1 : CN rels ξ))⁻¹ *
          (1, mkC rels ξ (tJ 0 * σJ (iota X) * (tJ 0)⁻¹))) * ((cbar rels ξ, 1) * (1, mkC rels ξ (iota X)))) := by
        rw [← map_mul SemidirectProduct.inl, ← map_mul SemidirectProduct.inl, ← map_mul SemidirectProduct.inl]
    _ = SemidirectProduct.inl 1 := by
        congr 1
        have hX' : mkC rels ξ (tJ 0 * σJ (iota X) * (tJ 0)⁻¹) * mkC rels ξ (iota X) = 1 := by
          rw [← map_mul, hX, map_one]
        ext
        · simp
        · simp only [Prod.snd_mul, Prod.snd_inv, inv_one, one_mul, Prod.snd_one]
          exact hX'
    _ = 1 := map_one _

theorem mem_Sn_rel {r : Word k} (hr : r ∈ rels) :
    iota (FreeGroup.mk (relJW (hFn ξ) r)) ∈ Subgroup.normalClosure (Sn rels ξ) := by
  rw [relJW, mk_substJ, show iota (sigma (hFn ξ) (FreeGroup.mk (Embed.liftW r))) =
    ψn ξ (FreeGroup.mk (Embed.liftW r)) from DFunLike.congr_fun (iota_sigma ξ) _]
  refine Subgroup.subset_normalClosure ?_
  left
  exact ⟨FreeGroup.mk (Embed.liftW r), ⟨Embed.liftW r, List.mem_map_of_mem hr, rfl⟩, rfl⟩

theorem mem_Sn_σrel {r : Word k} (hr : r ∈ rels) :
    tJ 0 * σJ (iota (FreeGroup.mk (relJW (hFn ξ) r))) * (tJ 0)⁻¹ ∈ Subgroup.normalClosure (Sn rels ξ) := by
  rw [relJW, mk_substJ, show iota (sigma (hFn ξ) (FreeGroup.mk (Embed.liftW r))) =
    ψn ξ (FreeGroup.mk (Embed.liftW r)) from DFunLike.congr_fun (iota_sigma ξ) _]
  refine (Subgroup.normalClosure_normal).conj_mem _ (Subgroup.subset_normalClosure ?_) _
  right
  exact ⟨_, ⟨FreeGroup.mk (Embed.liftW r), ⟨Embed.liftW r, List.mem_map_of_mem hr, rfl⟩, rfl⟩, rfl⟩

/-- **Every norm relator maps to `1`.** -/
theorem Ev_norm (w : W2) (hw : w ∈ TLN rels ξ) :
    Ev rels ξ (thetaA (FreeGroup.mk w) * FreeGroup.mk w) = 1 := by
  simp only [TLN, List.mem_cons, List.mem_map] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩
  · rw [show FreeGroup.mk [((0 : Fin 2), true)] = FreeGroup.of 0 from rfl, thetaA_of, inv_mul_cancel, map_one]
  · rw [show FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.of 1 from rfl, thetaA_of, inv_mul_cancel, map_one]
  · rw [show FreeGroup.mk t4gW = FreeGroup.of 0 ^ 4 * FreeGroup.of 1 by
      simp [t4gW, pow_succ]; rfl]
    simp only [map_mul, map_pow, thetaA_of, map_inv, Ev_T, Ev_G, gN]
    calc ((tN rels ξ)⁻¹ ^ 4 * (SemidirectProduct.inl (cbar rels ξ, 1))⁻¹) *
          (tN rels ξ ^ 4 * SemidirectProduct.inl (cbar rels ξ, 1))
        = ((tN rels ξ ^ 4)⁻¹ * SemidirectProduct.inl ((cbar rels ξ, (1 : CN rels ξ))⁻¹) * tN rels ξ ^ 4) *
            SemidirectProduct.inl (cbar rels ξ, 1) := by rw [map_inv, inv_pow]; group
      _ = 1 := by rw [tN_pow_conj, ← map_mul, inv_mul_cancel, map_one]
  · rw [show FreeGroup.mk acdW = FreeGroup.of 1 * κ (FreeGroup.of 0 * FreeGroup.of 1) by
      rw [acdW, show ((1 : Fin 2), true) :: tgW [(0, true), (1, true)] = [(1, true)] ++ tgW [(0, true), (1, true)]
        from rfl, ← FreeGroup.mul_mk, mk_tgW]; rfl]
    exact Ev_aX rels ξ _ J_acd
  · rw [show FreeGroup.mk adcW = FreeGroup.of 1 * κ (FreeGroup.of 1 * FreeGroup.of 0) by
      rw [adcW, show ((1 : Fin 2), true) :: tgW [(1, true), (0, true)] = [(1, true)] ++ tgW [(1, true), (0, true)]
        from rfl, ← FreeGroup.mul_mk, mk_tgW]; rfl]
    exact Ev_aX rels ξ _ J_adc
  · set W := FreeGroup.mk (relJW (hFn ξ) r)
    rw [show FreeGroup.mk (qTW ξ r) = κ W * FreeGroup.of 0 by rw [qTW, ← FreeGroup.mul_mk, mk_tgW]; rfl]
    have hB : mkC rels ξ (iota W) = 1 := (QuotientGroup.eq_one_iff _).2 (mem_Sn_rel rels ξ hr)
    have hA : mkC rels ξ (tJ 0 * σJ (iota W) * (tJ 0)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (mem_Sn_σrel rels ξ hr)
    calc Ev rels ξ (thetaA (κ W * FreeGroup.of 0) * (κ W * FreeGroup.of 0))
        = Ev rels ξ (thetaA (κ W) * (FreeGroup.of 0)⁻¹ * (κ W * FreeGroup.of 0)) := by
          rw [map_mul thetaA, thetaA_of]
      _ = Ev rels ξ (thetaA (κ W)) * ((tN rels ξ)⁻¹ * Ev rels ξ (κ W) * tN rels ξ) := by
          simp only [map_mul, map_inv, Ev_T]; group
      _ = SemidirectProduct.inl (1, mkC rels ξ (tJ 0 * σJ (iota W) * (tJ 0)⁻¹)) *
            SemidirectProduct.inl ((ρC rels ξ)⁻¹ (1, mkC rels ξ (iota W))) := by
          rw [Ev_θκ_apply, Ev_κ_apply, tN_conj']
      _ = 1 := by
          rw [hA, hB, ρC_inv_apply, map_one, ← map_mul]
          rw [show ((1 : CN rels ξ), (1 : CN rels ξ)) * ((1 : CN rels ξ), (1 : CN rels ξ)) = 1 from by
            ext <;> simp]
          exact map_one _

/-- **The norm subgroup lies in the kernel.** -/
theorem N_le_ker : NsubJ (TLN rels ξ) ≤ (Ev rels ξ).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact Ev_norm rels ξ w hw

/-- **The norm theorem, reverse direction.** -/
theorem norm_rev {n L : ℕ} (hW : WinHyp (hh (hJn ξ)) n L) (hred : ∀ j, (hJn ξ j).IsChain (· ≠ ·))
    (u : Word k) (h : FreeGroup.mk (zW ξ u) ∈ NsubJ (TLN rels ξ)) : IsTrivial rels u := by
  have h1 := N_le_ker rels ξ h
  rw [MonoidHom.mem_ker, zW, mk_tgW, Ev_κ_apply, ← map_one SemidirectProduct.inl] at h1
  have h2 : mkC rels ξ (iota (FreeGroup.mk (commJW (hFn ξ) u))) = 1 :=
    congrArg Prod.snd (SemidirectProduct.inl_injective h1)
  have h3 := (QuotientGroup.eq_one_iff _).1 h2
  rw [mk_commJW, map_commutatorElement, ← MonoidHom.comp_apply iota (sigma (hFn ξ)),
    ← MonoidHom.comp_apply iota (sigma (hFn ξ)), iota_sigma, ← map_commutatorElement] at h3
  exact isTrivial_of_comm rels u ((symm_twist_mem_iff (hJn ξ) hW hred rels _).1 h3)

end NormRoute
