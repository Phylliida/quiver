import QuiverMutation.Plane.Laurent.Cochain
import QuiverMutation.Plane.Laurent.Det
import QuiverMutation.Plane.Kernel

/-! The Laurent pencil. Vertex labels are preserved throughout. The executable
matrix has all entries multiplied by t^n to avoid negative exponents. -/
namespace QuiverMutation.Plane.Laurent
open Matrix Polynomial
variable {m n : ℕ} {B : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}

def parity (k : ℤ) : ℤ := (-1:ℤ)^k.natAbs
lemma parity_cast (k : ℤ) : (parity k : ℝ) = (-1:ℝ)^k := by
  unfold parity; push_cast
  rw [←zpow_natCast,Int.natCast_natAbs]
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, _root_.zpow_neg,← _root_.inv_zpow,inv_neg,inv_one]

def sym (B : Mat (m+1)) : Mat (m+1) := fun i j =>
  if i = j then 2 else -B i j * parity (power B i j)

def cleared (B : Mat (m+1)) : PMat (m+1) := Matrix.of fun i j =>
  if i = j then LP.add (Exact.mono (m+1) 1) (Exact.mono (m+2) 1)
  else Exact.mono (((m:ℤ)+1+power B i j).toNat) (-B i j * parity (power B i j))

noncomputable def mat (B : Mat (m+1)) (t : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j => if i = j then 1+t else -(B i j:ℝ)*(-t)^power B i j

lemma at_one (B : Mat (m+1)) : mat B 1 = toReal (sym B) := by
  ext i j; change _ = (sym B i j:ℝ)
  simp only [mat,sym];split <;> simp [parity_cast]; norm_num

lemma clear_eq (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o) {t : ℝ} (ht : t ≠ 0) :
    atR (cleared B) t = t^(m+1) • mat B t := by
  ext i j
  rw [atR,Matrix.map_apply,cleared,of_apply,Matrix.smul_apply,smul_eq_mul,mat]
  by_cases e : i = j
  · rw [if_pos e,if_pos e,Dyadic.lp_eval_add,Exact.eval_mono,Exact.eval_mono,pow_succ t (m+1)]
    simp;ring
  rw [if_neg e,if_neg e,Exact.eval_mono]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Int.cast_mul,Int.cast_neg,parity_cast]
  by_cases nz : B i j = 0
  · simp [nz]
  have lo : 0 ≤ (m:ℤ)+1+power B i j := by
    have h := abs_le.mp (coeff_spec hb co ho nz).2
    unfold power;split <;> omega
  rw [←zpow_natCast t ((m:ℤ)+1+power B i j).toNat,Int.toNat_of_nonneg lo,
    zpow_add₀ ht _ (power B i j),show (m:ℤ)+1 = ↑(m+1:ℕ) by simp,zpow_natCast]
  rw [show (-t)^power B i j = (-1:ℝ)^power B i j*t^power B i j by rw [←mul_zpow,neg_one_mul]]
  ring

noncomputable def tri (U : Mat n) (t : ℝ) := toReal U + t • (toReal U)ᵀ
noncomputable def d (B : Mat (m+1)) (o : Equiv.Perm (Fin (m+1))) (t : ℝ) (i : Fin (m+1)) :=
  (-t)^gauge B o i

lemma dn {t : ℝ} (ht : t ≠ 0) (i : Fin (m+1)) : d B o t i ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr ht)

lemma entry (hb : IsSkew B) (o : Equiv.Perm (Fin (m+1))) (t : ℝ) {i j : Fin (m+1)} (ne : i ≠ j) :
    tri (companionAt B o) t (o.symm i) (o.symm j) =
      -(B i j:ℝ)*(-t)^(if opos o i < opos o j then (0:ℤ) else 1) := by
  change (companionAt B o (o.symm i) (o.symm j):ℝ) + t * (companionAt B o (o.symm j) (o.symm i):ℝ) = _
  rw [←compV_eq_companionAt,←compV_eq_companionAt,compV,compV,if_neg ne,if_neg ne.symm,hb i j]
  have p : opos o i ≠ opos o j := fun h => ne (o.symm.injective (Fin.ext h))
  split_ifs <;> first | omega | (push_cast;simp <;> ring)

theorem gauge_eq (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o) {t : ℝ} (ht : t ≠ 0) :
    mat B t = diagonal (d B o t) *
      (tri (companionAt B o) t).submatrix o.symm o.symm * diagonal (fun i => (d B o t i)⁻¹) := by
  ext i j
  rw [mul_diagonal,diagonal_mul,submatrix_apply,mat]
  by_cases ne : i = j
  · subst j;rw [if_pos rfl]
    have h : tri (companionAt B o) t (o.symm i) (o.symm i) = 1+t := by
      change (companionAt B o (o.symm i) (o.symm i):ℝ) + t * (companionAt B o (o.symm i) (o.symm i):ℝ) = _
      rw [(show IsUnitri (companionAt B o) from companion_isUnitri _).diag];simp
    rw [h,mul_comm (d B o t i),mul_assoc,mul_inv_cancel₀ (dn ht _),mul_one]
  rw [if_neg ne,entry hb o t ne]
  by_cases nz : B i j = 0
  · simp [nz]
  rw [power_eq hb co ho nz,zpow_add₀ (neg_ne_zero.mpr ht),zpow_sub₀ (neg_ne_zero.mpr ht)]
  unfold d;rw [div_eq_mul_inv];ring

lemma gauges_inv (B : Mat (m+1)) (o : Equiv.Perm (Fin (m+1))) {t : ℝ} (ht : t ≠ 0) :
    diagonal (d B o t) * diagonal (fun i => (d B o t i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal];simp only [mul_inv_cancel₀ (dn ht _),diagonal_one]

lemma tri_factor {U : Mat n} (ht : IsUnitri U) (t : ℝ) :
    tri U t = (toReal U * (scalar (Fin n) t - toReal (Dyadic.phiU U)))ᵀ := by
  have eq : toReal U * toReal (Dyadic.phiU U) = -(toReal U)ᵀ := by
    rw [←toReal_mul,Dyadic.phiU,mul_reflProd_simple ht,toReal_neg,toReal_transpose]
  rw [tri,mul_sub,eq,scalar_eq_smul_one,Matrix.mul_smul,mul_one,sub_neg_eq_add,
    transpose_add,transpose_smul,transpose_transpose,add_comm]

lemma unit_det {U : Mat n} (ht : IsUnitri U) : (toReal U).det = 1 := by
  rw [show (toReal U).det = (U.det:ℝ) from (RingHom.map_det (Int.castRingHom ℝ) U).symm,
    ST.det_of_isUnitri ht,Int.cast_one]

lemma det_gauge (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o) {t : ℝ} (ht : t ≠ 0) :
    (mat B t).det = eval t (toReal (Dyadic.phiU (companionAt B o))).charpoly := by
  have ut : IsUnitri (companionAt B o) := companion_isUnitri _
  rw [gauge_eq hb co ho ht,det_mul,det_mul,mul_comm (det (diagonal (d B o t))),mul_assoc,←det_mul,
    gauges_inv B o ht,det_one,mul_one,det_submatrix_equiv_self,tri_factor ut,
    det_transpose,det_mul,unit_det ut,one_mul,eval_charpoly]

lemma adj_gauge (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o) {t : ℝ} (ht : t ≠ 0)
    (i j : Fin (m+1)) :
    adjugate (mat B t) i j = d B o t i * adjugate (tri (companionAt B o) t) (o.symm i) (o.symm j) *
        (d B o t j)⁻¹ := by
  have hi := gauges_inv B o ht
  rw [gauge_eq hb co ho ht, adjugate_conj (mul_eq_one_comm.mp hi) hi,
    mul_diagonal,diagonal_mul,adjugate_submatrix_equiv_self,submatrix_apply]
end QuiverMutation.Plane.Laurent
