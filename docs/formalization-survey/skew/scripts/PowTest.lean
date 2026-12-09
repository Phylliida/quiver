import QuiverMutation.Skew.ST.RepS2
import Mathlib.LinearAlgebra.TensorProduct.Pi
open QuiverMutation QuiverMutation.Skew TensorProduct
variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n}

noncomputable def RepS.pow' (X : RepS S) (q : ℕ) : RepS S where
  V j := Fin q → X.V j
  arr p := LinearMap.piMap (fun _ => X.arr p) ∘ₗ
    ((TensorProduct.piRight (S.F (S.src p)) (S.E p) (S.E p) fun _ : Fin q => X.V (S.src p)).restrictScalars (S.F (S.tgt p)) : _ →ₗ[S.F (S.tgt p)] _)

example (X : RepS S) (q : ℕ) (p : S.Arr) :
    (S.E p ⊗[S.F (S.src p)] (RepS.pow' X q).V (S.src p)) = (S.E p ⊗[S.F (S.src p)] (Fin q → X.V (S.src p))) := rfl

example (X : RepS S) (q : ℕ) (p : S.Arr) :
    S.E p ⊗[S.F (S.src p)] (RepS.pow' X q).V (S.src p) →ₗ[S.F (S.tgt p)] (Fin q → S.E p ⊗[S.F (S.src p)] X.V (S.src p)) :=
  ((TensorProduct.piRight (S.F (S.src p)) (S.E p) (S.E p) fun _ : Fin q => X.V (S.src p)).restrictScalars (S.F (S.tgt p)) : _ →ₗ[S.F (S.tgt p)] _)
