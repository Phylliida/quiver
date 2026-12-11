import QuiverMutation.SkewUG.RootTestCostS

/-!
# The real-root test for skew-symmetrizable `B` (SKEWAFF2)

The interface to M0 (`Roots.lean`, `Skew/`): `IsRR` agrees with `IsRealRoot` over `Fin n`
(`isRR_iff_isRealRoot`), the Cartan companion of a skew-symmetrizable `B` is a symmetrizable GCM
(`sgcm_cartan`), hence **`rootTestCS_iff_cartan`**: `rootTestCS (cartan B)` decides `IsRealRoot (cartan B)`.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix

variable {n : ℕ}

lemma e_eq_simple (i : Fin n) : UGFinite.e i = simple i := by
  funext b
  simp only [e_apply, simple, Pi.single_apply]

lemma rr_eq_reflMat (S : Mat n) (i : Fin n) (v : Vec n) : rr S i v = reflMat S (simple i) *ᵥ v := by
  rw [show reflMat S (simple i) = Kac.r S i from rfl, Kac.r_mulVec, ← e_eq_simple]
  rfl

/-- `IsRR` is `IsRealRoot` over `Fin n`. -/
theorem isRR_iff_isRealRoot (S : Mat n) (v : Vec n) : IsRR S v ↔ IsRealRoot S v := by
  constructor
  · intro h
    induction h with
    | simple i => rw [e_eq_simple]; exact IsRealRoot.simple i
    | refl i _ ih => rw [rr_eq_reflMat]; exact IsRealRoot.reflect i ih
  · intro h
    induction h with
    | simple i => rw [← e_eq_simple]; exact IsRR.simple i
    | reflect i _ ih => rw [← rr_eq_reflMat]; exact IsRR.refl i ih

/-- The Cartan companion of a skew-symmetrizable matrix is a symmetrizable GCM. -/
lemma sgcm_cartan {B : Mat n} {d : Fin n → ℤ} (hB : SignCohSym.IsSymz d B) : SGCM (cartan B) d where
  diag i := by simp [cartan]
  off i j hij := by simp [cartan, hij]
  pos := hB.1
  sym i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [cartan, if_neg hij, if_neg (Ne.symm hij)]
      have h0 := congrArg abs (hB.2 i j)
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (hB.1 i), abs_of_pos (hB.1 j)] at h0
      linarith

/-- **The real-root test decides real roots of skew-symmetrizable `B`** (in polynomially many steps,
`cost_rootTestCS_poly`). -/
theorem rootTestCS_iff_cartan {B : Mat n} {d : Fin n → ℤ} (hB : SignCohSym.IsSymz d B) (v : Vec n) :
    (rootTestCS (cartan B) v).val = true ↔ IsRealRoot (cartan B) v := by
  rw [rootTestCS_iff (sgcm_cartan hB), isRR_iff_isRealRoot]

end SkewUG

end QuiverMutation
