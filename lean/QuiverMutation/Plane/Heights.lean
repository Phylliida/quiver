import QuiverMutation.DyadicDecide.PosOrder
import QuiverMutation.Plane.Budget

/-! # The height `A + F` of draft 6.1, with no infinitesimal

Use integer polynomials and evaluate signs at the Coxeter eigenvalue with
`Dyadic.sgnR`. The oracle has meaningful semantics on a transported order;
`Plane.check_sound` does not require any such assumption on its input.
-/
namespace QuiverMutation.Plane
open Matrix Dyadic
variable {n : ℕ}

/-- `-adj(tI - Φ)ᵀ U`. -/
def kernelPoly (U : Mat n) (i j : Fin n) : List ℤ :=
  sumF fun k => LP.scale (-U k j) (lpPoly U k i)

noncomputable def kernelAt (U : Mat n) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(adjugate (scalar (Fin n) ρ - toReal (Dyadic.phiU U)))ᵀ * toReal U

lemma eval_kernelPoly (U : Mat n) (i j : Fin n) (ρ : ℝ) :
    LP.eval ρ (kernelPoly U i j) = kernelAt U ρ i j := by
  rw [kernelPoly, lp_eval_sumF, kernelAt, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp_eval_scale, lpPoly, adjL, Sel.eval_adjEntry, neg_apply, transpose_apply]
  change ↑(-U k j) * _ = _ * (U k j : ℝ)
  push_cast; ring

def heightPoly (U : Mat n) (a : Fin n) (i : Fin n) : List ℤ :=
  let σ : ℤ := if sgnR U (kernelPoly U a a) = -1 then -1 else 1
  LP.add (kernelPoly U i a) (LP.scale σ (kernelPoly U a i))

/-- Query this single row on an arbitrary vector, e.g. `w - k • v`. -/
def queryPoly (U : Mat n) (a : Fin n) (x : Vec n) : List ℤ :=
  sumF fun i => LP.scale (x i) (heightPoly U a i)

def oracle (U : Mat n) (a : Fin n) (x : Vec n) : SignType := sgnR U (queryPoly U a x)

noncomputable def heightRow (U : Mat n) (a : Fin n) (ρ : ℝ) (i : Fin n) : ℝ :=
  let K := kernelAt U ρ
  K i a + (if SignType.sign (K a a) = -1 then (-1 : ℝ) else 1) * K a i

section Positive
variable {Q L U : Mat n} (hs : IsSkew Q) (hu : UpperLabelled Q) (sd : SpectralData Q)
  (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U)
include hs hu hg ht

lemma eval_heightPoly (a i : Fin n) :
    LP.eval sd.ρ (heightPoly U a i) = heightRow U a sd.ρ i := by
  simp only [heightPoly, heightRow, lp_eval_add, lp_eval_scale, sgnR_eq hs hu sd hg ht,
    eval_kernelPoly]
  split <;> simp

lemma eval_queryPoly (a : Fin n) (x : Vec n) :
    LP.eval sd.ρ (queryPoly U a x) = ev (heightRow U a sd.ρ) x := by
  rw [queryPoly, lp_eval_sumF, ev]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp_eval_scale, eval_heightPoly hs hu sd hg ht, mul_comm]

/-- Every sign, including an exact zero, agrees with the real height. -/
theorem oracle_spec (a : Fin n) (x : Vec n) :
    oracle U a x = SignType.sign (ev (heightRow U a sd.ρ) x) := by
  rw [oracle, sgnR_eq hs hu sd hg ht, eval_queryPoly hs hu sd hg ht]

end Positive
end QuiverMutation.Plane
