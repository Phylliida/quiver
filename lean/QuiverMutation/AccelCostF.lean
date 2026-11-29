import QuiverMutation.AccelCost
import QuiverMutation.Affine.CostPoly

/-!
# The cost of the computable ACCEL-R with the fueled affine macro, on every input

`cost_accelC_le` with the affine macro `Affine.affMacroF … X`, whose cost on capped states is
`Affine.cost_affMacroF_le_poly`: the whole loop with budget `b` on `I` costs at most
`cIter n Co E (CFP n a (size E) X Co) Ub · ((b+1)(|I|+1) + |I|)`, whatever the oracle answers, when every oracle
call on vectors with entries `≤ V` costs `≤ Co` and `V` dominates both query bounds `qV` and `Vq`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace Accel

/-- **The cost of ACCEL-R with the fueled affine macro, on every input.** -/
theorem cost_accelC_affF {φ : Fin n → ℝ} (O : Oracle φ) {A : Mat n} {a Co V E X : ℕ}
    (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
    (hquad : ∀ x y p q : Vec n, Small V x → Small V y → Small V p → Small V q → (O.quad x y p q).cost ≤ Co)
    (hV1 : qV n a E ≤ V) (hV2 : Affine.Vq n a E X ≤ V) (Ub budget : ℕ) (I : Finset (Fin n))
    (Γ : Fin n → Vec n) :
    (accelC O A (fun S y => Affine.affMacroF A O S y X) (capOK E) E Ub budget I Γ).cost ≤
      cIter n Co E (Affine.CFP n a (Nat.size E) X Co) Ub * ((budget + 1) * (I.card + 1) + I.card) :=
  (cost_accelC_le O hlin hquad hA (fun _ hc i => capOK_small hc i)
    (fun S y _ P hc => Affine.cost_affMacroF_le_poly A O S y (fun v hv => hlin v hv) hA hV2
      (fun i => capOK_small hc i) P) hV1 Ub budget I Γ).1

end Accel

end QuiverMutation
