import Mathlib
open TensorProduct Module

variable (k F F' E : Type) [Field k] [Field F] [Field F'] [Field E]
  [Algebra k F] [Algebra k F'] [Algebra k E] [Algebra F E] [Algebra F' E]
  [IsScalarTower k F E] [IsScalarTower k F' E]
  [FiniteDimensional k F] [FiniteDimensional k F'] [FiniteDimensional k E]

variable (X Y : Type) [AddCommGroup X] [Module F X] [Module k X] [IsScalarTower k F X] [FiniteDimensional F X]
  [AddCommGroup Y] [Module F' Y] [Module k Y] [IsScalarTower k F' Y] [FiniteDimensional F' Y]

instance : SMulCommClass F' F E := by
  constructor; intro a b e; simp only [Algebra.smul_def]; ring

example : IsScalarTower F' E (E ⊗[F] X) := inferInstance
example : Module.Finite E (E ⊗[F] X) := inferInstance
example : FiniteDimensional F' E := FiniteDimensional.right k F' E
example (f : X →ₗ[F] X) : (E ⊗[F] X) →ₗ[E] (E ⊗[F] X) := TensorProduct.AlgebraTensorModule.lTensor E E f
example : IsScalarTower k F' ((E ⊗[F] X) →ₗ[F'] Y) := inferInstance
example : Module.finrank E (E ⊗[F] X) = Module.finrank F X := Module.finrank_baseChange
