import QuiverMutation.NormRoute.NormRev

/-!
# The norm theorem, forward direction, and the theorem (norm route, N2)

`docs/size-reduction/NORM-ROUTE-BRIEF.md`. In `V = F / N` (`N = ⟨⟨θ(g) g : g ∈ TLN⟩⟩`), with `R = ⟨κ(cd), κ(dc)⟩` and
`L = ⟨G, T²GT⁻²⟩`:

* `N(T⁴G)` gives `[T⁴, G] = 1`, `N(acd)`, `N(adc)` give `[G, κ(cd)] = [G, κ(dc)] = 1`; conjugating by `T²` gives
  `[L, R] = 1` (`commute_LR`);
* `η = Int(T) ∘ θ` maps `R` into `L` (`ηF_RF`), so `N(q T) = 1` makes `q ∈ R` central in `R` (`q_central`);
* hence `u = 1` implies `z_u = 1` in `V` (`norm_fwd`).

**`normThm`**: `IsTrivial rels u ↔ z_u ∈ ⟨⟨θ(g) g : g ∈ TLN rels ξ⟩⟩` (given the window certificate).
-/

namespace NormRoute

open SmallCancel SmallCancel.Embed SmallCancel.FP SmallCancel.TheoremJ Tang WordProblem Monoid
open scoped commutatorElement

/-! ### Commuting closures -/

theorem commute_closure {M : Type*} [Group M] {A B : Set M} (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    {x y : M} (hx : x ∈ Subgroup.closure A) (hy : y ∈ Subgroup.closure B) : x * y = y * x := by
  have hB : Subgroup.closure B ≤ Subgroup.centralizer A := by
    rw [Subgroup.closure_le]
    intro b hb
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro a ha
    exact h a ha b hb
  have hA : Subgroup.closure A ≤ Subgroup.centralizer {y} := by
    rw [Subgroup.closure_le]
    intro a ha
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact ((Subgroup.mem_centralizer_iff.1 (hB hy)) a ha).symm
  exact ((Subgroup.mem_centralizer_iff.1 (hA hx)) y rfl).symm

/-! ### The subgroups `R` and `L` of `F(T, G)` -/

/-- `T`. -/
abbrev Tf : FreeGroup (Fin 2) := FreeGroup.of 0
/-- `G`. -/
abbrev Gf : FreeGroup (Fin 2) := FreeGroup.of 1

theorem κ_c : κ (FreeGroup.of 0) = Tf * Gf * Tf⁻¹ := by
  rw [κ, FreeGroup.lift_apply_of]; rfl

theorem κ_d : κ (FreeGroup.of 1) = Tf⁻¹ * Gf * Tf := by
  rw [κ, FreeGroup.lift_apply_of]; rfl

theorem θκ_c : thetaA (κ (FreeGroup.of 0)) = (κ (FreeGroup.of 1))⁻¹ := by
  rw [κ_c, κ_d]; simp [thetaA_of, mul_assoc]

theorem θκ_d : thetaA (κ (FreeGroup.of 1)) = (κ (FreeGroup.of 0))⁻¹ := by
  rw [κ_c, κ_d]; simp [thetaA_of, mul_assoc]

/-- `R = ⟨κ(cd), κ(dc)⟩`. -/
def RF : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.closure {κ (FreeGroup.of 0 * FreeGroup.of 1), κ (FreeGroup.of 1 * FreeGroup.of 0)}

/-- `L = ⟨G, T²GT⁻²⟩`. -/
def LF : Subgroup (FreeGroup (Fin 2)) := Subgroup.closure {Gf, Tf ^ 2 * Gf * (Tf ^ 2)⁻¹}

/-- `η = Int(T) ∘ θ`. -/
def ηF : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := (MulAut.conj Tf).toMonoidHom.comp thetaA

theorem ηF_apply (x : FreeGroup (Fin 2)) : ηF x = Tf * thetaA x * Tf⁻¹ := rfl

theorem ηF_RF {q : FreeGroup (Fin 2)} (hq : q ∈ RF) : ηF q ∈ LF := by
  have h : RF ≤ LF.comap ηF := by
    rw [RF, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, ηF_apply, map_mul, map_mul, θκ_c, θκ_d, κ_c, κ_d]
      have e : Tf * ((Tf⁻¹ * Gf * Tf)⁻¹ * (Tf * Gf * Tf⁻¹)⁻¹) * Tf⁻¹ = Gf⁻¹ * (Tf ^ 2 * Gf * (Tf ^ 2)⁻¹)⁻¹ := by
        have key : ∀ t g : FreeGroup (Fin 2),
            t * ((t⁻¹ * g * t)⁻¹ * (t * g * t⁻¹)⁻¹) * t⁻¹ = g⁻¹ * (t ^ 2 * g * (t ^ 2)⁻¹)⁻¹ := by
          intro t g; simp [pow_two, mul_assoc]
        exact key _ _
      rw [e]
      exact mul_mem (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
        (inv_mem (Subgroup.subset_closure (Or.inr rfl)))
    · rw [SetLike.mem_coe, Subgroup.mem_comap, ηF_apply, map_mul, map_mul, θκ_c, θκ_d, κ_c, κ_d]
      have e : Tf * ((Tf * Gf * Tf⁻¹)⁻¹ * (Tf⁻¹ * Gf * Tf)⁻¹) * Tf⁻¹ = (Tf ^ 2 * Gf * (Tf ^ 2)⁻¹)⁻¹ * Gf⁻¹ := by
        have key : ∀ t g : FreeGroup (Fin 2),
            t * ((t * g * t⁻¹)⁻¹ * (t⁻¹ * g * t)⁻¹) * t⁻¹ = (t ^ 2 * g * (t ^ 2)⁻¹)⁻¹ * g⁻¹ := by
          intro t g; simp [pow_two, mul_assoc]
        exact key _ _
      rw [e]
      exact mul_mem (inv_mem (Subgroup.subset_closure (Or.inr rfl)))
        (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
  exact h hq

theorem κ_cdL_mem (q : Fin 4) : κ (FreeGroup.mk (cdL q)) ∈ RF := by
  have h1 : κ (FreeGroup.of 0 * FreeGroup.of 1) ∈ RF := Subgroup.subset_closure (Or.inl rfl)
  have h2 : κ (FreeGroup.of 1 * FreeGroup.of 0) ∈ RF := Subgroup.subset_closure (Or.inr rfl)
  fin_cases q
  · exact h1
  · exact h2
  · show κ ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) ∈ RF
    rw [← mul_inv_rev]; rw [map_inv]; exact inv_mem h1
  · show κ ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ∈ RF
    rw [← mul_inv_rev]; rw [map_inv]; exact inv_mem h2

theorem κ_cdW_mem (ξ : XYWord) : κ (FreeGroup.mk (cdW ξ)) ∈ RF := by
  induction ξ with
  | nil => exact one_mem _
  | cons q ξ ih =>
    rw [cdW, List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, ← cdW]
    exact mul_mem (κ_cdL_mem q) ih

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

theorem κ_hFn_mem (g : Fin (k + 1)) : κ (FreeGroup.mk (hFn ξ g)) ∈ RF := by
  induction g using Fin.lastCases with
  | last => simp only [hFn, Fin.lastCases_last]; exact κ_cdW_mem _
  | cast j =>
    simp only [hFn, Fin.lastCases_castSucc]
    rw [← FreeGroup.mul_mk, map_mul, mk_invA, map_inv]
    exact mul_mem (κ_cdW_mem _) (inv_mem (κ_cdW_mem _))

theorem κ_sigma_mem (y : FreeGroup (Fin (k + 1))) : κ (sigma (hFn ξ) y) ∈ RF := by
  induction y using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one]; exact one_mem _
  | of g => rw [sigma, FreeGroup.lift_apply_of]; exact κ_hFn_mem ξ g
  | inv_of g h => rw [map_inv, map_inv]; exact inv_mem h
  | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy

/-! ### The quotient `V` -/

/-- `V = F / N`. -/
abbrev VN := FreeGroup (Fin 2) ⧸ NsubJ (TLN rels ξ)

/-- `F → V`. -/
abbrev πN : FreeGroup (Fin 2) →* VN rels ξ := QuotientGroup.mk' _

theorem πN_norm {w : W2} (hw : w ∈ TLN rels ξ) :
    πN rels ξ (thetaA (FreeGroup.mk w)) * πN rels ξ (FreeGroup.mk w) = 1 := by
  rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨FreeGroup.mk w, ⟨w, hw, rfl⟩, rfl⟩

theorem comm_of_norm {a b : VN rels ξ} (h : a⁻¹ * b⁻¹ * a * b = 1) : a * b = b * a := by
  calc a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
    _ = b * a := by rw [h, mul_one]

/-- `[T⁴, G] = 1` in `V`. -/
theorem comm_T4G : πN rels ξ (Tf ^ 4) * πN rels ξ Gf = πN rels ξ Gf * πN rels ξ (Tf ^ 4) := by
  have h := πN_norm rels ξ (w := t4gW) (by simp [TLN])
  rw [show FreeGroup.mk t4gW = Tf ^ 4 * Gf by simp [t4gW, pow_succ]; rfl, ← map_mul] at h
  have e : thetaA (Tf ^ 4 * Gf) * (Tf ^ 4 * Gf) = (Tf ^ 4)⁻¹ * Gf⁻¹ * Tf ^ 4 * Gf := by
    simp only [map_mul, map_pow, thetaA_of, Tf, Gf, inv_pow]; group
  rw [e, map_mul, map_mul, map_mul, map_inv, map_inv] at h
  exact comm_of_norm rels ξ h

/-- `[G, κ X] = 1` in `V` from `N(G κ X)` when `θ(κ X) = (κ X)⁻¹`. -/
theorem comm_G_of (X : FreeGroup (Fin 2)) (hX : thetaA (κ X) = (κ X)⁻¹)
    (h : πN rels ξ (thetaA (Gf * κ X)) * πN rels ξ (Gf * κ X) = 1) :
    πN rels ξ Gf * πN rels ξ (κ X) = πN rels ξ (κ X) * πN rels ξ Gf := by
  rw [map_mul thetaA, thetaA_of, hX] at h
  simp only [map_mul, map_inv] at h
  refine comm_of_norm rels ξ ?_
  rw [← h]; group

theorem θκ_cd : thetaA (κ (FreeGroup.of 0 * FreeGroup.of 1)) = (κ (FreeGroup.of 0 * FreeGroup.of 1))⁻¹ := by
  rw [map_mul κ, map_mul thetaA, θκ_c, θκ_d, mul_inv_rev]

theorem θκ_dc : thetaA (κ (FreeGroup.of 1 * FreeGroup.of 0)) = (κ (FreeGroup.of 1 * FreeGroup.of 0))⁻¹ := by
  rw [map_mul κ, map_mul thetaA, θκ_c, θκ_d, mul_inv_rev]

theorem comm_G_cd : πN rels ξ Gf * πN rels ξ (κ (FreeGroup.of 0 * FreeGroup.of 1)) =
    πN rels ξ (κ (FreeGroup.of 0 * FreeGroup.of 1)) * πN rels ξ Gf := by
  refine comm_G_of rels ξ _ θκ_cd ?_
  have h := πN_norm rels ξ (w := acdW) (by simp [TLN])
  rwa [show FreeGroup.mk acdW = Gf * κ (FreeGroup.of 0 * FreeGroup.of 1) by
    rw [acdW, show ((1 : Fin 2), true) :: tgW [(0, true), (1, true)] = [(1, true)] ++ tgW [(0, true), (1, true)]
      from rfl, ← FreeGroup.mul_mk, mk_tgW]; rfl] at h

theorem comm_G_dc : πN rels ξ Gf * πN rels ξ (κ (FreeGroup.of 1 * FreeGroup.of 0)) =
    πN rels ξ (κ (FreeGroup.of 1 * FreeGroup.of 0)) * πN rels ξ Gf := by
  refine comm_G_of rels ξ _ θκ_dc ?_
  have h := πN_norm rels ξ (w := adcW) (by simp [TLN])
  rwa [show FreeGroup.mk adcW = Gf * κ (FreeGroup.of 1 * FreeGroup.of 0) by
    rw [adcW, show ((1 : Fin 2), true) :: tgW [(1, true), (0, true)] = [(1, true)] ++ tgW [(1, true), (0, true)]
      from rfl, ← FreeGroup.mul_mk, mk_tgW]; rfl] at h

/-- Conjugation by `T²` swaps `κ(cd)` and `κ(dc)` in `V`. -/
theorem conj_T2_c : πN rels ξ (Tf ^ 2 * κ (FreeGroup.of 0) * (Tf ^ 2)⁻¹) = πN rels ξ (κ (FreeGroup.of 1)) := by
  have hc := comm_T4G rels ξ
  have h4 : πN rels ξ (Tf ^ 4 * Gf * (Tf ^ 4)⁻¹) = πN rels ξ Gf := by
    rw [map_mul, map_mul, map_inv, hc, mul_inv_cancel_right]
  rw [κ_c, κ_d]
  have e : Tf ^ 2 * (Tf * Gf * Tf⁻¹) * (Tf ^ 2)⁻¹ = Tf⁻¹ * (Tf ^ 4 * Gf * (Tf ^ 4)⁻¹) * Tf := by
    simp only [Tf, Gf]; group
  rw [e, map_mul, map_mul, h4, ← map_mul, ← map_mul]

theorem conj_T2_d : πN rels ξ (Tf ^ 2 * κ (FreeGroup.of 1) * (Tf ^ 2)⁻¹) = πN rels ξ (κ (FreeGroup.of 0)) := by
  rw [κ_c, κ_d]
  congr 1
  simp only [Tf, Gf]; group

theorem conj_T2_cd : πN rels ξ (Tf ^ 2 * κ (FreeGroup.of 1 * FreeGroup.of 0) * (Tf ^ 2)⁻¹) =
    πN rels ξ (κ (FreeGroup.of 0 * FreeGroup.of 1)) := by
  have e : Tf ^ 2 * κ (FreeGroup.of 1 * FreeGroup.of 0) * (Tf ^ 2)⁻¹ =
      (Tf ^ 2 * κ (FreeGroup.of 1) * (Tf ^ 2)⁻¹) * (Tf ^ 2 * κ (FreeGroup.of 0) * (Tf ^ 2)⁻¹) := by
    rw [map_mul]; group
  rw [e, map_mul, conj_T2_c, conj_T2_d, ← map_mul, ← map_mul]

theorem conj_T2_dc : πN rels ξ (Tf ^ 2 * κ (FreeGroup.of 0 * FreeGroup.of 1) * (Tf ^ 2)⁻¹) =
    πN rels ξ (κ (FreeGroup.of 1 * FreeGroup.of 0)) := by
  have e : Tf ^ 2 * κ (FreeGroup.of 0 * FreeGroup.of 1) * (Tf ^ 2)⁻¹ =
      (Tf ^ 2 * κ (FreeGroup.of 0) * (Tf ^ 2)⁻¹) * (Tf ^ 2 * κ (FreeGroup.of 1) * (Tf ^ 2)⁻¹) := by
    rw [map_mul]; group
  rw [e, map_mul, conj_T2_c, conj_T2_d, ← map_mul, ← map_mul]

/-- `b = T²GT⁻²` commutes with `κ X` when `G` commutes with `T⁻²(κ X)T²`. -/
theorem comm_b_of {Y Y' : FreeGroup (Fin 2)}
    (hY : πN rels ξ (Tf ^ 2 * Y' * (Tf ^ 2)⁻¹) = πN rels ξ Y)
    (hG : πN rels ξ Gf * πN rels ξ Y' = πN rels ξ Y' * πN rels ξ Gf) :
    πN rels ξ (Tf ^ 2 * Gf * (Tf ^ 2)⁻¹) * πN rels ξ Y = πN rels ξ Y * πN rels ξ (Tf ^ 2 * Gf * (Tf ^ 2)⁻¹) := by
  rw [← hY]
  simp only [map_mul, map_inv]
  calc πN rels ξ (Tf ^ 2) * πN rels ξ Gf * (πN rels ξ (Tf ^ 2))⁻¹ *
        (πN rels ξ (Tf ^ 2) * πN rels ξ Y' * (πN rels ξ (Tf ^ 2))⁻¹)
      = πN rels ξ (Tf ^ 2) * (πN rels ξ Gf * πN rels ξ Y') * (πN rels ξ (Tf ^ 2))⁻¹ := by group
    _ = πN rels ξ (Tf ^ 2) * (πN rels ξ Y' * πN rels ξ Gf) * (πN rels ξ (Tf ^ 2))⁻¹ := by rw [hG]
    _ = _ := by group

/-- **`[L, R] = 1` in `V`.** -/
theorem commute_LR {l r : FreeGroup (Fin 2)} (hl : l ∈ LF) (hr : r ∈ RF) :
    πN rels ξ l * πN rels ξ r = πN rels ξ r * πN rels ξ l := by
  have hl' : πN rels ξ l ∈ Subgroup.closure (πN rels ξ '' {Gf, Tf ^ 2 * Gf * (Tf ^ 2)⁻¹}) := by
    rw [← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem _ hl
  have hr' : πN rels ξ r ∈ Subgroup.closure (πN rels ξ '' {κ (FreeGroup.of 0 * FreeGroup.of 1),
      κ (FreeGroup.of 1 * FreeGroup.of 0)}) := by
    rw [← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem _ hr
  refine commute_closure ?_ hl' hr'
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact comm_G_cd rels ξ
  · exact comm_G_dc rels ξ
  · exact comm_b_of rels ξ (conj_T2_cd rels ξ) (comm_G_dc rels ξ)
  · exact comm_b_of rels ξ (conj_T2_dc rels ξ) (comm_G_cd rels ξ)

/-- **`N(q T) = 1` makes `q ∈ R` central in `R`.** -/
theorem q_central {r : Word k} (hr : r ∈ rels) {y : FreeGroup (Fin 2)} (hy : y ∈ RF) :
    πN rels ξ (κ (FreeGroup.mk (relJW (hFn ξ) r))) * πN rels ξ y =
      πN rels ξ y * πN rels ξ (κ (FreeGroup.mk (relJW (hFn ξ) r))) := by
  set q := κ (FreeGroup.mk (relJW (hFn ξ) r))
  have hq : q ∈ RF := by
    show κ (FreeGroup.mk (relJW (hFn ξ) r)) ∈ RF
    rw [relJW, mk_substJ]; exact κ_sigma_mem ξ _
  have h := πN_norm rels ξ (w := qTW ξ r) (by
    simp only [TLN]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))))))
  rw [show FreeGroup.mk (qTW ξ r) = q * Tf by rw [qTW, ← FreeGroup.mul_mk, mk_tgW]; rfl] at h
  -- `η(q) q = 1` in `V`
  have h2 : πN rels ξ (ηF q) * πN rels ξ q = 1 := by
    rw [map_mul thetaA, thetaA_of] at h
    simp only [map_mul, map_inv] at h
    rw [ηF_apply]
    simp only [map_mul, map_inv]
    calc πN rels ξ Tf * πN rels ξ (thetaA q) * (πN rels ξ Tf)⁻¹ * πN rels ξ q
        = πN rels ξ Tf * (πN rels ξ (thetaA q) * (πN rels ξ Tf)⁻¹ * (πN rels ξ q * πN rels ξ Tf)) *
            (πN rels ξ Tf)⁻¹ := by group
      _ = 1 := by rw [h]; group
  have hq' : πN rels ξ q = (πN rels ξ (ηF q))⁻¹ := eq_inv_of_mul_eq_one_right h2
  rw [hq']
  have := commute_LR rels ξ (ηF_RF hq) hy
  calc (πN rels ξ (ηF q))⁻¹ * πN rels ξ y
      = (πN rels ξ (ηF q))⁻¹ * (πN rels ξ y * πN rels ξ (ηF q)) * (πN rels ξ (ηF q))⁻¹ := by group
    _ = (πN rels ξ (ηF q))⁻¹ * (πN rels ξ (ηF q) * πN rels ξ y) * (πN rels ξ (ηF q))⁻¹ := by rw [this]
    _ = πN rels ξ y * (πN rels ξ (ηF q))⁻¹ := by group

/-! ### The forward direction -/

/-- `χ = π ∘ κ ∘ σ`. -/
def χN : FreeGroup (Fin (k + 1)) →* VN rels ξ := (πN rels ξ).comp (κ.comp (sigma (hFn ξ)))

/-- The centralizer of `π(R)`. -/
def ZN : Subgroup (VN rels ξ) := Subgroup.centralizer ((RF.map (πN rels ξ) : Subgroup _) : Set (VN rels ξ))

theorem χN_mem (y : FreeGroup (Fin (k + 1))) : χN rels ξ y ∈ RF.map (πN rels ξ) :=
  Subgroup.mem_map_of_mem _ (κ_sigma_mem ξ y)

theorem relSet_le_ZN : Subgroup.normalClosure (relSet (liftRels rels)) ≤ (ZN rels ξ).comap (χN rels ξ) := by
  have hnorm : ((ZN rels ξ).comap (χN rels ξ)).Normal := by
    refine ⟨fun w hw g => ?_⟩
    rw [Subgroup.mem_comap] at hw ⊢
    have hg := χN_mem rels ξ g
    have hc : χN rels ξ g * χN rels ξ w = χN rels ξ w * χN rels ξ g :=
      ((Subgroup.mem_centralizer_iff.1 hw) _ hg)
    rw [map_mul, map_mul, map_inv, hc, mul_inv_cancel_right]
    exact hw
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨_, hr, rfl⟩
  obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
  rw [SetLike.mem_coe, Subgroup.mem_comap, ZN, Subgroup.mem_centralizer_iff]
  rintro _ ⟨y, hy, rfl⟩
  show πN rels ξ y * χN rels ξ (FreeGroup.mk (Embed.liftW r)) = χN rels ξ (FreeGroup.mk (Embed.liftW r)) * πN rels ξ y
  have e : χN rels ξ (FreeGroup.mk (Embed.liftW r)) = πN rels ξ (κ (FreeGroup.mk (relJW (hFn ξ) r))) := by
    rw [χN, MonoidHom.comp_apply, MonoidHom.comp_apply, relJW, mk_substJ]
  rw [e]
  exact (q_central rels ξ hr' hy).symm

/-- **The norm theorem, forward direction.** -/
theorem norm_fwd (u : Word k) (hu : IsTrivial rels u) : FreeGroup.mk (zW ξ u) ∈ NsubJ (TLN rels ξ) := by
  have h1 : lam (FreeGroup.mk u) ∈ Subgroup.normalClosure (relSet (liftRels rels)) := by
    refine normalClosure_le_comap lam ?_ hu
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨Embed.liftW r, List.mem_map_of_mem hr, (lam_mk r).symm⟩
  have h2 := relSet_le_ZN rels ξ h1
  rw [Subgroup.mem_comap, ZN, Subgroup.mem_centralizer_iff] at h2
  have h3 := h2 _ (χN_mem rels ξ (FreeGroup.of (Fin.last k)))
  rw [← QuotientGroup.eq_one_iff (N := NsubJ (TLN rels ξ)), ← QuotientGroup.mk'_apply, zW, mk_tgW, mk_commJW,
    map_commutatorElement, map_commutatorElement]
  change ⁅χN rels ξ (FreeGroup.of (Fin.last k)), χN rels ξ (lam (FreeGroup.mk u))⁆ = 1
  rw [commutatorElement_def, h3]
  group

/-- **The norm theorem**: `u = 1` in `⟨Fin k | rels⟩` iff `z_u ∈ ⟨⟨θ(g) g : g ∈ TLN rels ξ⟩⟩`. -/
theorem normThm {n L : ℕ} (hW : WinHyp (hh (hJn ξ)) n L) (hred : ∀ j, (hJn ξ j).IsChain (· ≠ ·)) (u : Word k) :
    IsTrivial rels u ↔ FreeGroup.mk (zW ξ u) ∈ NsubJ (TLN rels ξ) :=
  ⟨norm_fwd rels ξ u, norm_rev rels ξ hW hred u⟩

end NormRoute
