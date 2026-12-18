import QuiverMutation.Plane.Free.Solid
import QuiverMutation.Plane.Free.Conditional
/-! # Both directions for the cap-free implementation
No hypothesis on a hidden frame, spectral simplicity, or charges. -/
namespace QuiverMutation.Plane.Free
open Matrix ST DyadicDescent
variable {n : ℕ} {Q : Mat n} {v w : Vec n} {r : ℝ}

lemma rank_two (hq : Base Q) (sd : SpectralData Q) : 2 ≤ n := by
  let i : Fin n := ⟨0,pos_of_spectralData sd⟩
  obtain ⟨j,e⟩ := exists_nbr hq.sk hq.up hq.co hq.wi i
  have ne : i ≠ j := by intro eq;rw [←eq] at e;have := hq.sk i i;omega
  omega

lemma num_rank (hn : 2 ≤ n) : (2:ℝ)^(n-1) * (2*(2*(n:ℝ)+1))^2 ≤ 16^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
    have le : (2*(2*((n+1:ℕ):ℝ)+1))^2 ≤ 8*(2*(2*(n:ℝ)+1))^2 := by push_cast;nlinarith
    rw [show n+1-1 = (n-1)+1 by omega,pow_succ,pow_succ (16:ℝ)]
    linarith only [mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^(n-1)),ih]

lemma threshold (hn : 2 ≤ n) (hr : 1 < r) :
    (1+r)^2 * tau n r ^ 2 ≤ floorH n r * r := by
  have rp : 0 < r := by linarith
  have p : 0 < 1+r := by linarith
  have g : (4*r)^2 ≤ (1+r)^4 := by
    rw [show (1+r)^4 = ((1+r)^2)^2 by ring];gcongr;nlinarith [sq_nonneg (r-1)]
  have bound : (2:ℝ)^(n-1) * (2*(2*(n:ℝ)+1))^2 * r^(2*n) ≤ ((1+r)^4)^n := by
    calc _ ≤ 16^n * r^(2*n) := by gcongr;exact num_rank hn
         _ = ((4*r)^2)^n := by rw [pow_mul,←mul_pow];ring
         _ ≤ _ := by gcongr
  unfold tau floorH sep eps
  rw [pow_add,pow_succ r (2*n),div_pow (1:ℝ),one_pow,pow_mul,pow_mul]
  field_simp
  convert mul_le_mul_of_nonneg_left bound (sq_nonneg (r-1)) using 1 <;> simp only [←pow_mul] <;> ring

lemma strong (h : Base Q) (sd : SpectralData Q) (s : Solid Q v) :
    tau n sd.ρ ^ 2 ≤ |massK sd v| := by
  exact (mul_le_mul_iff_right₀ (by have := sd.one_lt;positivity : (0:ℝ) < (1+sd.ρ)^2)).mp
    ((threshold (rank_two h sd) sd.one_lt).trans (s.floor h sd))

lemma ceiling (h : Base Q) (sd : SpectralData Q) (hv : IsRealRoot (cartan Q) v) :
    -(1+sd.ρ)^(n-1) ≤ massK sd v := by
  rcases lt_or_ge (massK sd v) 0 with neg|pos
  · linarith only [(space_bounds h hv neg).2]
  · have := sd.one_lt;exact (neg_nonpos.mpr (by positivity)).trans pos

lemma quad_lower {x y z d : ℝ} (le : ∀ m : ℕ, d ≤ x + m*y + (m:ℝ)^2*z) : 0 ≤ z := by
  by_contra! neg
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 ((|x-d|+|y|)/(-z)))
  rw [max_lt_iff,div_lt_iff₀ (neg_pos.mpr neg)] at hm
  have one := hm.1
  have a := mul_lt_mul_of_pos_left hm.2 (show (0:ℝ) < m by linarith)
  linarith only [le m,a,le_abs_self (x-d),le_mul_of_one_le_left (abs_nonneg (x-d)) one.le,
    mul_le_mul_of_nonneg_left (le_abs_self y) (Nat.cast_nonneg m)]

/-- All Kronecker string terms are real roots. The common lower bound on
their signed mass forces the leading coefficient to be nonnegative. -/
lemma diff_nonneg (h : Base Q) (sd : SpectralData Q) (hv : IsRealRoot (cartan Q) v)
    (hw : IsRealRoot (cartan Q) w) (pair : bil (cartan Q) v w = 2) : 0 ≤ massK sd (w-v) := by
  apply quad_lower (d:=-(1+sd.ρ)^(n-1)) (x:=massK sd v)
    (y:=residue sd * (ev (pF sd) v * ev (qF sd) (w-v) + ev (pF sd) (w-v) * ev (qF sd) v))
  intro m
  apply (ceiling h sd (kron_string (isCartanLike_cartan h.sk) hv hw pair m).1).trans
  apply le_of_eq;simp only [massK,ev_sub',ev_smul,Int.cast_natCast];ring

theorem bounds (h : Base Q) (sd : SpectralData Q) : Bounds sd where
  root v hv := ⟨strong h sd (solid_root h hv),ceiling h sd hv⟩
  diff v w hv hw ne pair := by
    rw [←abs_of_nonneg (diff_nonneg h sd hv hw pair)]
    exact strong h sd (solid_diff h hv hw ne pair)

theorem realGeometry : RealGeometry := fun h sd => ⟨bounds h sd,periods h sd⟩

theorem components_iff (bill : Tariff) {B : Mat n} (hb : IsSkew B) :
    (components bill n B).val = true ↔ MutationAcyclic B := iff_of_geometry realGeometry bill hb
end QuiverMutation.Plane.Free
