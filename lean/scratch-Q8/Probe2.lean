import Mathlib
open Matrix
example (g : SpecialLinearGroup (Fin 2) ℤ) :
    ((g⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate := by
  rw [SpecialLinearGroup.coe_inv]
example (g h : SpecialLinearGroup (Fin 2) ℤ) :
    ((g * h : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ) * h := by
  rw [SpecialLinearGroup.coe_mul]
example (g h : SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    ((g * h : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ((h : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) := by
  simp [mulVec_mulVec]
