import QuiverMutation.GMat
import QuiverMutation.Derived
import QuiverMutation.Coxeter

/-!
# `g`-vectors and the dual basis of the `c`-vectors

`gvec` and `dvec` are the columns of `gmat` and `dualBasis` (`GMat.lean`); `Uᵀ d = g`. Lemma D in
sign form (every `d_a` is `≤ 0` or a projective class) is proved in `Comb/DualSign.lean`; the object
form (minus the classes of the cluster-tilting summands, from Fu–Keller) is archived in `lean/old/`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The `k`-th `g`-vector of the seed `seedOf B0 ks`. -/
def gvec (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) : Vec n := fun i => gmat B0 ks i k

/-- The `k`-th vector of the right `χ₀`-dual basis of the `c`-vectors. -/
noncomputable def dvec (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) : Vec n :=
  fun i => dualBasis B0 ks i k

lemma companion_transpose_mulVec_dvec (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    (companion B0)ᵀ *ᵥ dvec B0 ks k = gvec B0 ks k := by
  ext i
  have := congrFun (congrFun (companion_transpose_mul_dualBasis B0 ks) i) k
  simpa [mulVec, dotProduct, mul_apply, dvec, gvec] using this

lemma companion_transpose_mulVec_injective (B0 : Mat n) {x y : Vec n}
    (h : (companion B0)ᵀ *ᵥ x = (companion B0)ᵀ *ᵥ y) : x = y := by
  have hU : IsUnit ((companion B0)ᵀ).det := by
    rw [det_transpose, det_eq_one_of_unitri (companion_isUnitri B0)]; exact isUnit_one
  have := congrArg (fun v => ((companion B0)ᵀ)⁻¹ *ᵥ v) h
  simpa [mulVec_mulVec, nonsing_inv_mul _ hU] using this

end QuiverMutation
