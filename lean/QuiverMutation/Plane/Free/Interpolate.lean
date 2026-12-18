import QuiverMutation.Plane.Free.Padding
import QuiverMutation.Plane.Bit.Prepare
import QuiverMutation.Plane.Bit.Buffers
import Mathlib.LinearAlgebra.Lagrange
/-!
Evaluate cleared determinants at successive integers. Interpolate over ℚ,
returning the original integer list (including every trailing zero).
The padding is structural, not a degree guessed by a numerical test.
-/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Laurent Dyadic Exact Polynomial
variable {n : ℕ}

def linear (i j : ℕ) : List ℚ := LP.scale ((i:ℚ)-j)⁻¹ [-(j:ℚ),1]
def partBasis (l i : ℕ) := (((List.range l).filter fun j => j != i).map (linear i)).foldr LP.mul [1]
def combine (l : ℕ) (values : ℕ → ℚ) :=
  ((List.range l).map fun i => LP.scale (values i) (partBasis l i)).foldr LP.add []

lemma linear_eq (i j : ℕ) : LP.toPoly (linear i j) = Lagrange.basisDivisor (i:ℚ) j := by
  rw [linear,LP.toPoly_scale,Lagrange.basisDivisor];congr 1;simp [LP.toPoly];ring

lemma basis_eq (l i : ℕ) : LP.toPoly (partBasis l i) =
    Lagrange.basis (Finset.range l) (fun j => (j:ℚ)) i := by
  have prod (t : List ℕ) : LP.toPoly ((t.map (linear i)).foldr LP.mul [1]) =
      (t.map fun j : ℕ => Lagrange.basisDivisor (i:ℚ) (j:ℚ)).prod := by
    induction t with
    | nil => simp [LP.toPoly]
    | cons j t ih => rw [List.map_cons,List.foldr_cons,LP.toPoly_mul,linear_eq,ih,List.map_cons,List.prod_cons]
  unfold partBasis;rw [prod,←List.prod_toFinset _ (List.nodup_range.filter _),List.toFinset_filter,
    List.toFinset_range,Lagrange.basis]
  simp [Finset.filter_ne']

lemma combine_eq (l : ℕ) (v : ℕ → ℚ) : LP.toPoly (combine l v) =
    Lagrange.interpolate (Finset.range l) (fun j => (j:ℚ)) v := by
  rw [Lagrange.interpolate_apply,←LinAlg.list_sum_range];unfold combine
  induction List.range l with
  | nil => rfl
  | cons i t ih => rw [List.map_cons,List.foldr_cons,LP.toPoly_add,LP.toPoly_scale,basis_eq,ih,List.map_cons,List.sum_cons]

/-- One integer determinant, using the buffered scalar Krylov iteration. -/
def value (A : PMat n) (i : ℕ) : ℤ :=
  let M := table (A.map (LP.eval (i:ℤ)))
  (-1:ℤ)^n * (fastBerk n M).val.getD 0 0

lemma value_eq (A : PMat n) (i : ℕ) : value A i = (LP.toPoly (detP A)).eval (i:ℤ) := by
  have intcast (p : Laurent.Poly) : (LP.eval (i:ℤ) p : ℤ) = (LP.toPoly p).eval (i:ℤ) := by
    rw [LP.eval_eq,aeval_def];simp
  have conv (p : Laurent.Poly) : ((LP.eval (i:ℤ) p : ℤ):ℝ) = LP.eval (i:ℝ) p := by
    rw [intcast,LP.eval_eq,aeval_def]
    simp
  rw [value,table_eq,fastBerk_eq,LinAlg.val_berkC,LinAlg.berk_getD,←intcast]
  apply Int.cast_injective (α:=ℝ)
  rw [conv,detP_eval,←show _ = (-1:ℤ)^n * _ from
    (show (A.map (LP.eval (i:ℤ))).det = (-1:ℤ)^n * (A.map (LP.eval (i:ℤ))).charpoly.coeff 0 by
      rw [Matrix.det_eq_sign_charpoly_coeff,Fintype.card_fin]),Int.cast_det]
  congr 1;ext j k;exact conv _

/-- Charge independently for the length calculation. Evaluation and
interpolation may use this exact list length, even if the top coefficients vanish. -/
def rebuild (A : PMat n) : Laurent.Poly :=
  let l := padding A
  let t := ((List.range (l+1)).map (value A)).toArray
  let p := combine (l+1) (fun i => (t.getD i 0 : ℚ))
  (List.range l).map fun i => (p.getD i 0).num

theorem rebuild_eq (A : PMat n) : rebuild A = detP A := by
  let l := padding A
  let t := ((List.range (l+1)).map (value A)).toArray
  let v := fun i => (t.getD i 0 : ℚ)
  have e : (LP.toPoly (detP A)).map (Int.castRingHom ℚ) = LP.toPoly (combine (l+1) v) := by
    rw [combine_eq]
    apply Lagrange.eq_interpolate_of_eval_eq
    · intro i _ j _ eq;exact Nat.cast_injective (R:=ℚ) eq
    · rw [Finset.card_range]
      apply lt_of_le_of_lt degree_le_natDegree
      have le := (natDegree_map_le (f:=Int.castRingHom ℚ)).trans (natDegree_toPoly_le (detP A))
      exact_mod_cast (show _ < l+1 from lt_of_le_of_lt le (by simp [l,padding_spec]))
    intro i hi
    have lt := Finset.mem_range.mp hi
    have tv : t.getD i 0 = value A i := by simp [t,Array.getD,lt]
    unfold v;rw [tv,value_eq]
    simp
  have eq (i : ℕ) : ((detP A).getD i 0 : ℚ) = (combine (l+1) v).getD i 0 := by
    simpa only [coeff_map,LP.coeff_toPoly,Int.coe_castRingHom] using congrArg (fun g => Polynomial.coeff g i) e
  change (List.range l).map (fun i => ((combine (l+1) v).getD i 0).num) = _
  apply List.ext_getElem
  · simp [l,padding_spec]
  intro i h k
  rw [List.getElem_map,List.getElem_range,←eq,Rat.num_intCast];simp [List.getD_eq_getElem?_getD,k]
end QuiverMutation.Plane.Free.Arithmetic
