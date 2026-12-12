import QuiverMutation.SkewUG.AccelInputCS
import QuiverMutation.SkewUG.AccelCSCost

/-!
# The cost of the input-frame ACCEL-R at the certificate-stage parameters (SKEWAFF5)

The input pairing `C + Cᵀ` (`C = companionAtS d B' σ`) has entries `≤ aS β D = 2D(β+1)` (`abs_gram_le`). For an
oracle whose queries on vectors with entries `≤ VaccS n a Bn` cost `≤ Co`, the loop `accelCS` with the parameters
of `accel_at_goodS` costs `≤ cAccS n a Bn Co` on every input (`cost_accel_at_goodS`, from `cost_accelCS_capOK`).
The closed polynomial bound on `cAccS` is in `AccelGoodPolyS.lean`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ}

/-- The entry bound of the input pairing. -/
def aS (β D : ℕ) : ℕ := 2 * D * (β + 1)

/-- The bound on the entries of the vectors queried by the input-frame run. -/
def VaccS (n a Bn : ℕ) : ℕ :=
  qV n a (eS n Bn) + VR n a (eS n Bn) Bn + VwS n a (VL n a (eS n Bn) * (2 ^ Nat.size Bn + 1))

/-- The cost bound of the input-frame run. -/
def cAccS (n a Bn Co : ℕ) : ℕ :=
  cIterS n Co Bn (fuelR2 Bn) (CFS n a (VL n a (eS n Bn)) (Nat.size Bn) Co) (ubdS n Bn) *
    ((budS n Bn + 1) * (n + 1) + n)

/-- **The entries of the input pairing** `C + Cᵀ` are at most `2D(β+1)`. -/
lemma abs_gram_le {d : Fin n → ℤ} {B' : Mat n} (hd : IsSymz d B') {β D : ℕ} (hβ : ∀ i j, |B' i j| ≤ β)
    (hD : ∀ i, d i ≤ D) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    |(companionAtS d B' σ + (companionAtS d B' σ)ᵀ) i j| ≤ ((aS β D : ℕ) : ℤ) := by
  have hdp : ∀ k, |d k| ≤ D := fun k => by rw [abs_of_pos (hd.1 k)]; exact hD k
  have hc : ∀ a b, |companionAtS d B' σ a b| ≤ (D : ℤ) * (β + 1) := by
    intro a b
    have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
    have hβ0 : (0 : ℤ) ≤ β := Nat.cast_nonneg β
    simp only [companionAtS, companionS, Function.comp_apply, relabel, submatrix_apply]
    split_ifs
    · calc |d (σ a)| ≤ D := hdp _
        _ ≤ (D : ℤ) * (β + 1) := by nlinarith
    · rw [abs_neg, abs_mul]
      calc |d (σ a)| * |B' (σ a) (σ b)| ≤ D * β := mul_le_mul (hdp _) (hβ _ _) (abs_nonneg _) hD0
        _ ≤ (D : ℤ) * (β + 1) := by nlinarith
    · simp only [abs_zero]; positivity
  rw [Matrix.add_apply, Matrix.transpose_apply]
  calc |companionAtS d B' σ i j + companionAtS d B' σ j i|
      ≤ |companionAtS d B' σ i j| + |companionAtS d B' σ j i| := abs_add_le _ _
    _ ≤ (D : ℤ) * (β + 1) + D * (β + 1) := add_le_add (hc i j) (hc j i)
    _ = ((aS β D : ℕ) : ℤ) := by unfold aS; push_cast; ring

/-- **The cost of the input-frame ACCEL-R on every input**, with the parameters of `accel_at_goodS`. -/
theorem cost_accel_at_goodS {d : Fin n → ℤ} {B' : Mat n} (hd : IsSymz d B') {β D : ℕ}
    (hβ : ∀ i j, |B' i j| ≤ β) (hD : ∀ i, d i ≤ D) (σ : Equiv.Perm (Fin n)) (Bn : ℕ) (O : RawO n) {Co : ℕ}
    (hlin : ∀ v : Vec n, Small (VaccS n (aS β D) Bn) v → (O.lin v).cost ≤ Co)
    (hquad : ∀ x y p q : Vec n, Small (VaccS n (aS β D) Bn) x → Small (VaccS n (aS β D) Bn) y →
      Small (VaccS n (aS β D) Bn) p → Small (VaccS n (aS β D) Bn) q → (O.quad x y p q).cost ≤ Co)
    (Γ : Fin n → Vec n) :
    (accelCS (companionAtS d B' σ + (companionAtS d B' σ)ᵀ) O (Nat.size Bn) (capOK (eS n Bn)) Bn (fuelR2 Bn)
      (ubdS n Bn) (budS n Bn) Finset.univ Γ).cost ≤ cAccS n (aS β D) Bn Co := by
  have h := cost_accelCS_capOK (companionAtS d B' σ + (companionAtS d B' σ)ᵀ) O (a := aS β D) (Co := Co)
    (V := VaccS n (aS β D) Bn) (E := eS n Bn) (X := Nat.size Bn) (R := Bn) (F := fuelR2 Bn)
    (abs_gram_le hd hβ hD σ) hlin
    hquad (by unfold VaccS; omega) (by unfold VaccS; omega) (by unfold VaccS; omega) (ubdS n Bn) (budS n Bn)
    Finset.univ Γ
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

end QuiverMutation.SkewUG.AccS
