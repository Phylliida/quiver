import Mathlib
variable {F : Type} [Field F] {m : ℕ}
example (U V : Submodule F (Fin m → F)) : Module.Free F (U →ₗ[F] V) := inferInstance
example (U : Submodule F (Fin m → F)) (W : Submodule F U) (V : Submodule F (Fin m → F)) : Module.Free F (W →ₗ[F] V) := inferInstance
example (U : Submodule F (Fin m → F)) (W : Submodule F U) (V : Submodule F (Fin m → F)) : Module.Finite F (W →ₗ[F] V) := inferInstance
#check @Module.Free.linearMap
