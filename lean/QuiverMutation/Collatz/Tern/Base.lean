import QuiverMutation.Collatz.Tern.Graph

/-!
# The ternary base group `B3 = F(Γ) ⋊ Γ ≅ BS(1,3) ∗ ⟨b⟩` and the maps `θ3 M c`

`docs/collatz/BAND-BLUEPRINT.md`, §2 (B1.2); the ternary analogue of `Collatz/Base.lean`.

`Γ = ℤ[1/3] ⋊ ℤ` acts on the basis of `FreeGroup Γ` by left multiplication; `bb3 γ = inl (of γ) = γ b γ⁻¹`,
`A3 = inr aΓ`, `P3 = inr pΓ`, `b3 = bb3 1`.

* `θΓ M : Γ →* Γ` (`a ↦ a^M`, `p ↦ p`), `eaff M c γ = θΓ M γ · a^c` (on `(x, k)`: `(M x + 3^k c, k)`);
* `θ3 M c : B3 →* B3` (`a ↦ a^M`, `p ↦ p`, `b ↦ b_{a^c}`, so `bb3 γ ↦ bb3 (eaff M c γ)`), injective for `M ≠ 0`;
* `Cl3 S`, `retr3 S`, `TS3 S = inl (Cl3 S)` and the goodness criterion **`θ3_mem_TS3_iff_of_preimage`**.
-/

namespace Collatz.Tern

open Multiplicative

/-! ### The group `B3` -/

/-- `Γ` acts on `FreeGroup Γ` by left multiplication of the basis. -/
noncomputable def lact : Γ →* MulAut (FreeGroup Γ) where
  toFun γ := FreeGroup.freeGroupCongr (Equiv.mulLeft γ)
  map_one' := by
    apply MulEquiv.ext; intro x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of w => simp [FreeGroup.freeGroupCongr_apply]
    | mul x y hx hy => simp_all
    | inv_of w => simp [FreeGroup.freeGroupCongr_apply]
  map_mul' γ δ := by
    apply MulEquiv.ext; intro x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of w => simp [FreeGroup.freeGroupCongr_apply, MulAut.mul_apply, mul_assoc]
    | mul x y hx hy => simp_all
    | inv_of w => simp [FreeGroup.freeGroupCongr_apply, MulAut.mul_apply, mul_assoc]

theorem lact_of (γ w : Γ) : lact γ (FreeGroup.of w) = FreeGroup.of (γ * w) := by
  simp [lact, FreeGroup.freeGroupCongr_apply]

/-- The base group `B3 ≅ BS(1,3) ∗ ⟨b⟩`. -/
abbrev B3 := FreeGroup Γ ⋊[lact] Γ

/-- `b_γ = γ b γ⁻¹`. -/
noncomputable def bb3 (γ : Γ) : B3 := SemidirectProduct.inl (FreeGroup.of γ)
/-- The generator `a`. -/
noncomputable def A3 : B3 := SemidirectProduct.inr aΓ
/-- The generator `p`. -/
noncomputable def P3 : B3 := SemidirectProduct.inr pΓ
/-- The generator `b`. -/
noncomputable def b3 : B3 := bb3 1

theorem bb3_eq (γ : Γ) : bb3 γ = SemidirectProduct.inr γ * b3 * (SemidirectProduct.inr γ)⁻¹ := by
  rw [b3, bb3, bb3, ← map_inv, ← SemidirectProduct.inl_aut, lact_of, mul_one]

theorem P3_A3 : P3 * A3 * P3⁻¹ = A3 ^ (3 : ℤ) := by
  rw [P3, A3, ← map_mul, ← map_inv, ← map_mul, pΓ_aΓ, map_zpow]

/-! ### The maps `θΓ` and `θ3` -/

/-- `x ↦ M x` on `Multiplicative ℤ[1/3]`. -/
noncomputable def scaleZ (M : ℤ) : Multiplicative Z3 →* Multiplicative Z3 where
  toFun x := ofAdd ((M : Z3) * toAdd x)
  map_one' := by simp
  map_mul' x y := by simp [mul_add]

theorem scaleZ_injective {M : ℤ} (hM : M ≠ 0) : Function.Injective (scaleZ M) := by
  intro x y h
  have h1 := congrArg (fun z => ((toAdd z : Z3) : ℚ)) h
  simp only [scaleZ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Subring.coe_mul,
    Subring.coe_intCast] at h1
  apply toAdd.injective
  apply Subtype.ext
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  exact mul_left_cancel₀ hM' h1

/-- `θΓ M`: `a ↦ a^M`, `p ↦ p`. -/
noncomputable def θΓ (M : ℤ) : Γ →* Γ :=
  SemidirectProduct.map (scaleZ M) (MonoidHom.id _) (by
    intro g
    refine MonoidHom.ext fun x => ?_
    apply toAdd.injective
    apply Subtype.ext
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.id_apply,
      sc3_apply, scaleZ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul3_coe, Subring.coe_mul]
    ring)

theorem θΓ_left (M : ℤ) (γ : Γ) : (θΓ M γ).left = scaleZ M γ.left := rfl

theorem θΓ_right (M : ℤ) (γ : Γ) : (θΓ M γ).right = γ.right := rfl

theorem θΓ_injective {M : ℤ} (hM : M ≠ 0) : Function.Injective (θΓ M) := by
  intro g h hgh
  have hl := congrArg SemidirectProduct.left hgh
  have hr := congrArg SemidirectProduct.right hgh
  rw [θΓ_left, θΓ_left] at hl
  rw [θΓ_right, θΓ_right] at hr
  exact SemidirectProduct.ext (scaleZ_injective hM hl) hr

theorem θΓ_aΓ (M : ℤ) : θΓ M aΓ = aΓ ^ M := by
  rw [aΓ_zpow, aΓ, θΓ, SemidirectProduct.map_inl]
  congr 1
  apply toAdd.injective
  simp [scaleZ]

theorem θΓ_pΓ (M : ℤ) : θΓ M pΓ = pΓ := by
  rw [pΓ, θΓ, SemidirectProduct.map_inr]; rfl

/-- `a^c ∈ Γ`. -/
noncomputable def cΓ (c : ℤ) : Γ := aΓ ^ c

/-- The affine map of the basis: `γ ↦ θΓ M γ · a^c`. -/
noncomputable def eaff (M c : ℤ) (γ : Γ) : Γ := θΓ M γ * cΓ c

theorem eaff_injective {M : ℤ} (c : ℤ) (hM : M ≠ 0) : Function.Injective (eaff M c) := by
  intro γ γ' h
  exact θΓ_injective hM (mul_right_cancel h)

theorem eaff_right (M c : ℤ) (γ : Γ) : (eaff M c γ).right = γ.right := by
  rw [eaff, SemidirectProduct.mul_right, θΓ_right, cΓ, aΓ_zpow, SemidirectProduct.right_inl, mul_one]

theorem eaff_left (M c : ℤ) (γ : Γ) :
    ((toAdd (eaff M c γ).left : Z3) : ℚ) =
      M * ((toAdd γ.left : Z3) : ℚ) + (3 : ℚ) ^ (toAdd γ.right) * c := by
  simp [eaff, cΓ, aΓ_zpow, θΓ_left, θΓ_right, scaleZ, sc3_apply, mul3_coe]

/-- `θ3 M c : a ↦ a^M, p ↦ p, b ↦ b_{a^c}`. -/
noncomputable def θ3 (M c : ℤ) : B3 →* B3 :=
  SemidirectProduct.map (FreeGroup.map (eaff M c)) (θΓ M) (by
    intro g
    apply FreeGroup.ext_hom; intro w
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, lact_of,
      FreeGroup.map.of, eaff, map_mul, mul_assoc])

theorem θ3_left (M c : ℤ) (g : B3) : (θ3 M c g).left = FreeGroup.map (eaff M c) g.left := rfl

theorem θ3_right (M c : ℤ) (g : B3) : (θ3 M c g).right = θΓ M g.right := rfl

theorem θ3_bb3 (M c : ℤ) (γ : Γ) : θ3 M c (bb3 γ) = bb3 (eaff M c γ) := by
  simp [θ3, bb3]

theorem θ3_A3 (M c : ℤ) : θ3 M c A3 = A3 ^ M := by
  rw [A3, θ3, SemidirectProduct.map_inr, ← map_zpow]
  congr 1
  exact θΓ_aΓ M

theorem θ3_P3 (M c : ℤ) : θ3 M c P3 = P3 := by
  rw [P3, θ3, SemidirectProduct.map_inr, θΓ_pΓ]

theorem θ3_b3 (M c : ℤ) : θ3 M c b3 = bb3 (cΓ c) := by
  rw [b3, θ3_bb3, eaff, map_one, one_mul]

theorem θ3_injective {M : ℤ} (c : ℤ) (hM : M ≠ 0) : Function.Injective (θ3 M c) := by
  intro g h hgh
  have hl := congrArg SemidirectProduct.left hgh
  have hr := congrArg SemidirectProduct.right hgh
  rw [θ3_left, θ3_left] at hl
  rw [θ3_right, θ3_right] at hr
  apply SemidirectProduct.ext
  · exact FreeGroup.map_injective (eaff_injective c hM) hl
  · exact θΓ_injective hM hr

/-! ### Subgroups generated by basis subsets -/

/-- The subgroup of `FreeGroup Γ` generated by `of '' S`. -/
noncomputable def Cl3 (S : Set Γ) : Subgroup (FreeGroup Γ) := Subgroup.closure (FreeGroup.of '' S)

open Classical in
/-- The retraction onto `Cl3 S`. -/
noncomputable def retr3 (S : Set Γ) : FreeGroup Γ →* FreeGroup Γ :=
  FreeGroup.lift fun w => if w ∈ S then FreeGroup.of w else 1

theorem retr3_of_mem {S : Set Γ} {w : Γ} (hw : w ∈ S) : retr3 S (FreeGroup.of w) = FreeGroup.of w := by
  simp [retr3, FreeGroup.lift_apply_of, hw]

theorem retr3_of_not_mem {S : Set Γ} {w : Γ} (hw : w ∉ S) : retr3 S (FreeGroup.of w) = 1 := by
  simp [retr3, FreeGroup.lift_apply_of, hw]

theorem retr3_mem (S : Set Γ) (f : FreeGroup Γ) : retr3 S f ∈ Cl3 S := by
  induction f using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact one_mem _
  | of w =>
    by_cases hw : w ∈ S
    · rw [retr3_of_mem hw]; exact Subgroup.subset_closure ⟨w, hw, rfl⟩
    · rw [retr3_of_not_mem hw]; exact one_mem _
  | inv_of w hw => rw [map_inv]; exact inv_mem hw
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

theorem retr3_eq_of_mem {S : Set Γ} {f : FreeGroup Γ} (hf : f ∈ Cl3 S) : retr3 S f = f := by
  have hle : Cl3 S ≤ MonoidHom.eqLocus (retr3 S) (MonoidHom.id _) := by
    rw [Cl3, Subgroup.closure_le]
    rintro _ ⟨w, hw, rfl⟩
    exact retr3_of_mem hw
  exact hle hf

theorem mem_Cl3_iff (S : Set Γ) (f : FreeGroup Γ) : f ∈ Cl3 S ↔ retr3 S f = f :=
  ⟨retr3_eq_of_mem, fun h => h ▸ retr3_mem S f⟩

theorem of_mem_Cl3_iff (S : Set Γ) (w : Γ) : FreeGroup.of w ∈ Cl3 S ↔ w ∈ S := by
  refine ⟨fun h => ?_, fun hw => Subgroup.subset_closure ⟨w, hw, rfl⟩⟩
  by_contra hw
  rw [mem_Cl3_iff, retr3_of_not_mem hw] at h
  exact FreeGroup.of_ne_one w h.symm

theorem retr3_comp_map (e : Γ → Γ) (S : Set Γ) :
    (retr3 S).comp (FreeGroup.map e) = (FreeGroup.map e).comp (retr3 (e ⁻¹' S)) := by
  apply FreeGroup.ext_hom; intro w
  simp only [MonoidHom.comp_apply, FreeGroup.map.of]
  by_cases hw : e w ∈ S
  · rw [retr3_of_mem hw, retr3_of_mem (show w ∈ e ⁻¹' S from hw), FreeGroup.map.of]
  · rw [retr3_of_not_mem hw, retr3_of_not_mem (show w ∉ e ⁻¹' S from hw), map_one]

theorem map_mem_Cl3_iff {e : Γ → Γ} (he : Function.Injective e) (S : Set Γ) (f : FreeGroup Γ) :
    FreeGroup.map e f ∈ Cl3 S ↔ f ∈ Cl3 (e ⁻¹' S) := by
  have hc := DFunLike.congr_fun (retr3_comp_map e S) f
  simp only [MonoidHom.comp_apply] at hc
  rw [mem_Cl3_iff, mem_Cl3_iff, hc]
  exact (FreeGroup.map_injective he).eq_iff

/-- `T_S`: the subgroup generated by the `b_γ`, `γ ∈ S`. -/
noncomputable def TS3 (S : Set Γ) : Subgroup B3 := (Cl3 S).map SemidirectProduct.inl

theorem mem_TS3_iff (S : Set Γ) (x : B3) : x ∈ TS3 S ↔ x.right = 1 ∧ x.left ∈ Cl3 S := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨rfl, hf⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x.left, h2, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact h1.symm

theorem bb3_mem_TS3 (S : Set Γ) (γ : Γ) : bb3 γ ∈ TS3 S ↔ γ ∈ S := by
  rw [mem_TS3_iff]
  exact ⟨fun h => (of_mem_Cl3_iff S _).1 h.2, fun h => ⟨rfl, (of_mem_Cl3_iff S _).2 h⟩⟩

theorem θΓ_eq_one_iff {M : ℤ} (hM : M ≠ 0) (γ : Γ) : θΓ M γ = 1 ↔ γ = 1 :=
  ⟨fun h => θΓ_injective hM (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩

theorem θ3_mem_TS3_iff (S : Set Γ) {M : ℤ} (c : ℤ) (hM : M ≠ 0) (g : B3) :
    θ3 M c g ∈ TS3 S ↔ g.right = 1 ∧ g.left ∈ Cl3 (eaff M c ⁻¹' S) := by
  rw [mem_TS3_iff, θ3_left, θ3_right, θΓ_eq_one_iff hM, map_mem_Cl3_iff (eaff_injective c hM)]

/-- **Goodness criterion.** -/
theorem θ3_mem_TS3_iff_of_preimage (S : Set Γ) {M₁ c₁ M₂ c₂ : ℤ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0)
    (hpre : eaff M₁ c₁ ⁻¹' S = eaff M₂ c₂ ⁻¹' S) (g : B3) :
    θ3 M₁ c₁ g ∈ TS3 S ↔ θ3 M₂ c₂ g ∈ TS3 S := by
  rw [θ3_mem_TS3_iff S c₁ hM₁, θ3_mem_TS3_iff S c₂ hM₂, hpre]

end Collatz.Tern
