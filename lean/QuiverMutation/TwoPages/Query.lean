import QuiverMutation.TwoPages.Pencil
import QuiverMutation.Plane.Bit.Prepare

namespace QuiverMutation.TwoPages
open Plane Matrix Dyadic Plane.Bit Plane.Laurent Costed
variable {n : ℕ} {Q U L : Mat n}

/-- Clear the denominator n+2. For a zero-based trial index j the
quadratic multiplier is (n+1-j) + (j+1) X². -/
def rowP (K : PMat n) (a : Fin n) (s : SignType) (j : Fin (n+1)) (i : Fin n) : Poly :=
  let v := LP.scale (if s = -1 then -1 else 1) (K a i)
  LP.add (LP.scale (n+2:ℤ) (K i a)) (LP.add (LP.scale ((n:ℤ)+1-j.val) v)
      (0 :: 0 :: LP.scale ((j.val:ℤ)+1) v))

def polys (U : Mat n) (a : Fin n) (j : Fin (n+1)) :=
  rowP (data U).K a (sgnR U (kernelPoly U a a)) j

def ask (U : Mat n) (a : Fin n) (j : Fin (n+1)) : Query n :=
  fun v => sgnR U (sumF fun i => LP.scale (v i) (polys U a j i))

variable (hq : Base Q) (sd : SpectralData Q) (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U)
include hq hg ht
lemma eval_polys (a i : Fin n) (j : Fin (n+1)) :
    LP.eval sd.ρ (polys U a j i) = ((n:ℝ)+2) * line U a sd.ρ (point sd.ρ j) i := by
  simp only [polys,rowP,data,Matrix.of_apply,lp_eval_add,lp_eval_scale,sgnR_eq hq.sk hq.up sd hg ht,
    eval_kernelPoly,line]
  simp only [LP.eval]
  rw [lp_eval_scale,lp_eval_scale,eval_kernelPoly,map_zero]
  unfold point step
  split <;> push_cast <;> field_simp <;> ring

theorem ask_exact (a : Fin n) (j : Fin (n+1)) :
    ExactHeight (ask U a j) (line U a sd.ρ (point sd.ρ j)) := by
  intro v
  rw [ask,sgnR_eq hq.sk hq.up sd hg ht,lp_eval_sumF]
  have eq : ∑ i, LP.eval sd.ρ (LP.scale (v i) (polys U a j i)) =
      ((n:ℝ)+2) * ev (line U a sd.ρ (point sd.ρ j)) v := by
    rw [ev_eq_sum_simple, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lp_eval_scale,eval_polys hq sd hg ht];ring
  rw [eq, sign_mul,sign_eq_one_iff.mpr (by positivity),one_mul]
end QuiverMutation.TwoPages
