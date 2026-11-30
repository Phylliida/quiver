import Mathlib

namespace WPProbe

/-- `ofAdd v` acts on `FreeGroup (ℤ × ℤ)` by `of w ↦ of (w - v)`. -/
def shiftAut : Multiplicative (ℤ × ℤ) →* MulAut (FreeGroup (ℤ × ℤ)) where
  toFun v := FreeGroup.freeGroupCongr (Equiv.subRight (Multiplicative.toAdd v))
  map_one' := by
    apply MulEquiv.ext; intro x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of w => simp [FreeGroup.freeGroupCongr_apply]
    | mul x y hx hy => simp_all
    | inv_of w => simp [FreeGroup.freeGroupCongr_apply]
  map_mul' v w := by
    apply MulEquiv.ext; intro x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of u => simp [FreeGroup.freeGroupCongr_apply, MulAut.mul_apply, sub_sub, add_comm]
    | mul x y hx hy => simp_all
    | inv_of u => simp [FreeGroup.freeGroupCongr_apply, MulAut.mul_apply, sub_sub, add_comm]

abbrev G := FreeGroup (ℤ × ℤ) ⋊[shiftAut] Multiplicative (ℤ × ℤ)

def tt (α β : ℤ) : G := SemidirectProduct.inl (FreeGroup.of (α, β))
def X : G := SemidirectProduct.inr (Multiplicative.ofAdd (1, 0))
def Y : G := SemidirectProduct.inr (Multiplicative.ofAdd (0, 1))
def T0 : G := tt 0 0

theorem inr_zpow (v : ℤ × ℤ) (n : ℤ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd v) : G) ^ n = SemidirectProduct.inr (Multiplicative.ofAdd (n • v)) := by
  rw [← map_zpow]; rfl

theorem tt_eq (α β : ℤ) : tt α β = X ^ (-α) * Y ^ (-β) * T0 * Y ^ β * X ^ α := by
  have h1 : X ^ (-α) * Y ^ (-β) = SemidirectProduct.inr (Multiplicative.ofAdd (-α, -β)) := by
    simp only [X, Y, inr_zpow, ← map_mul]; congr 1; ext <;> simp
  have h2 : Y ^ β * X ^ α = SemidirectProduct.inr (Multiplicative.ofAdd (α, β)) := by
    simp only [X, Y, inr_zpow, ← map_mul]; congr 1; ext <;> simp
  rw [mul_assoc _ (Y ^ β), h2, h1]
  have hinv : (SemidirectProduct.inr (Multiplicative.ofAdd (α, β)) : G) =
      SemidirectProduct.inr (Multiplicative.ofAdd (-α, -β))⁻¹ := by
    rw [map_inv, ← map_inv]; congr 1; ext <;> simp
  rw [hinv, T0]; unfold tt; rw [← SemidirectProduct.inl_aut]
  simp [shiftAut, FreeGroup.freeGroupCongr_apply]

/-- the canonical map θ^{MN}_{ab} : G → G -/
def θ (M N a b : ℤ) : G →* G :=
  SemidirectProduct.map (FreeGroup.map fun w => (M * w.1 + a, N * w.2 + b))
    { toFun := fun v => Multiplicative.ofAdd (M * (Multiplicative.toAdd v).1, N * (Multiplicative.toAdd v).2)
      map_one' := by simp
      map_mul' := by intro v w; simp [mul_add]; rfl }
    (by
      intro g
      apply FreeGroup.ext_hom; intro w
      simp [shiftAut, FreeGroup.freeGroupCongr_apply]
      congr 1; ext <;> simp <;> ring)

theorem θ_tt (M N a b u v : ℤ) : θ M N a b (tt u v) = tt (M * u + a) (N * v + b) := by
  simp [θ, tt]

theorem θ_injective (M N a b : ℤ) (hM : M ≠ 0) (hN : N ≠ 0) : Function.Injective (θ M N a b) := by
  intro g h hgh
  have hl := congrArg SemidirectProduct.left hgh
  have hr := congrArg SemidirectProduct.right hgh
  simp only [θ, SemidirectProduct.map_left, SemidirectProduct.map_right] at hl hr
  apply SemidirectProduct.ext
  · refine FreeGroup.map_injective ?_ hl
    intro w w' hw; simp only [Prod.mk.injEq] at hw
    ext
    · exact mul_left_cancel₀ hM (by linarith [hw.1])
    · exact mul_left_cancel₀ hN (by linarith [hw.2])
  · simp only [MonoidHom.coe_mk, OneHom.coe_mk] at hr
    have := congrArg Multiplicative.toAdd hr
    simp only [toAdd_ofAdd, Prod.mk.injEq] at this
    apply Multiplicative.toAdd.injective
    ext
    · exact mul_left_cancel₀ hM this.1
    · exact mul_left_cancel₀ hN this.2

end WPProbe
