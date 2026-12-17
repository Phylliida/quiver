import QuiverMutation.Plane.Rays
/-! The mixed estimate compares the projection of an input root with a
simple root in the strict cut. Squaring eliminates both normalizations. -/
namespace QuiverMutation.Plane
open Matrix ST
variable {n : ℕ}

lemma root_of_sq {a b : ℝ} (e : a^2 ≤ b^2) (hb : 0 ≤ b) : |a| ≤ b := by
  rw [abs_le]; constructor <;> nlinarith

/-- If `|p/q| ≤ |a/b|` then the two diagonal lower bounds and the
two within-system upper bounds also control a cross-system entry. -/
lemma mixed {c H T a b p q x y : ℝ} (hc : 0 < c) (ht : 0 ≤ T) (slope : |p| *|b| ≤ |a| *|q|)
    (lo : 1 ≤ |-c*a*b| *T) (lo' : 1 ≤ |-c*p*q| *T)
    (hi : |-c*x*q| ≤ H) (hi' : |-c*a*y| ≤ H) : |-c*x*y| ≤ H^2*T := by
  have nn := (abs_nonneg _).trans hi
  apply root_of_sq _ (by positivity)
  have pr := one_le_mul_of_one_le_of_one_le lo lo'
  have e : (-c*x*y)^2 * (|-c*a*b| *T * (|-c*p*q| *T)) ≤ (|-c*x*q| * |-c*a*y| * T)^2 := by
    rw [←sq_abs]
    simp only [abs_mul,abs_neg,abs_of_pos hc]
    calc _ = (c^4 * |x|^2 * |y|^2 * |a| * |q| * T^2) * (|p| * |b|) := by ring
         _ ≤ (c^4 * |x|^2 * |y|^2 * |a| * |q| * T^2) * (|a| * |q|) :=
           mul_le_mul_of_nonneg_left slope (by positivity)
         _ = _ := by ring
  apply (le_mul_of_one_le_right (sq_nonneg _) pr).trans (e.trans _)
  rw [sq H];gcongr

lemma mixed_pair {p q a b : Fin n → ℝ} {u c H : ℝ} (h : Rays p q u)
    {K V : Matrix (Fin n) (Fin n) ℝ} (hk : Envelope n H K) (hv : Envelope n H V)
    (hc : 0 < c) (ek : ∀ i j, K i j = -c * p i * q j) (ev : ∀ i j, V i j = -c * a i * b j)
    {z i j : Fin n} (ea : a z ≠ 0) (eb : b z ≠ 0) (ratio : u * |b z| = |a z|)
    (ei : |p i| ≤ u * |q i|) (ej : u * |q j| ≤ |p j|) (s l : Fin n) :
    |-c * p s * b l| ≤ H^2 * H^(n-1) ∧ |-c * a l * q s| ≤ H^2 * H^(n-1) := by
  have hh := (abs_nonneg _).trans (hk.upper i j)
  have lk (i) : 1 ≤ |-c * p i * q i| * H^(n-1) := by
    rw [←ek];apply hk.lower;rw [ek]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne') (h.nz i).1) (h.nz i).2
  have lv : 1 ≤ |-c * a z * b z| * H^(n-1) := by
    rw [←ev];apply hv.lower;rw [ev];exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne') ea) eb
  have uk (i j) : |-c * p i * q j| ≤ H := ek i j ▸ hk.upper i j
  have uv (i j) : |-c * a i * b j| ≤ H := ev i j ▸ hv.upper i j
  constructor
  · refine mixed hc (by positivity) ?_ lv (lk i) (uk s i) (uv z l)
    calc _ ≤ u * |q i| * |b z| := mul_le_mul_of_nonneg_right ei (abs_nonneg _)
         _ = _ := by rw [←ratio];ring
  · have swap (a b : ℝ) : -c * b * a = -c*a*b := by ring
    have ineq : |q j| *|a z| ≤ |b z| *|p j| := by
      rw [←ratio,←mul_assoc,mul_comm (|q j|),mul_comm (|b z|)]
      exact mul_le_mul_of_nonneg_right ej (abs_nonneg _)
    rw [swap (q s) (a l)]
    apply mixed hc (by positivity) ineq
    · rw [swap];exact lv
    · rw [swap];exact lk j
    · rw [swap];exact uk j s
    · rw [swap];exact uv l z

lemma area_sum {p q : Fin n → ℝ} {c : ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (ek : ∀ i j, K i j = -c * p i * q j) (v : Vec n) (i j : Fin n) :
    ev (area K i j) v = (-c * ev p v * q i - (-c * p i * ev q v)) +
                          (-c * p j * ev q v - (-c * ev p v * q j)) := by
  simp only [area,ev,ek,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro l _;ring

lemma area_mass {H : ℝ} (hH : 1 ≤ H) {K : Matrix (Fin n) (Fin n) ℝ} (hk : Envelope n H K)
    {i j : Fin n} (ha : ∀ l, 0 < area K i j l) {v : Vec n}
    (sg : Nonneg v ∨ ∀ k, v k ≤ 0) (he : |ev (area K i j) v| ≤ 4*(H^2*H^(n-1))) :
    ∑ l, (|v l| : ℝ) ≤ 4^n * H^(3*n) := by
  have nn : 0 < H := by linarith
  have mul : (∑ l, (|v l| : ℝ) * area K i j l) = |ev (area K i j) v| := by
    rw [ev_eq_sum_simple]
    rcases sg with g|g
    · rw [abs_of_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (by exact_mod_cast g l) (ha l).le)]
      exact Finset.sum_congr rfl fun l _ => by rw [abs_of_nonneg (show (0:ℝ) ≤ v l by exact_mod_cast g l)]
    · rw [abs_of_nonpos (Finset.sum_nonpos fun l _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast g l) (ha l).le),←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [abs_of_nonpos (show (v l:ℝ) ≤ 0 by exact_mod_cast g l),neg_mul]
  have hn : 0 < n := Fin.pos i
  calc _ ≤ ∑ l, (|v l|:ℝ) * area K i j l * (4*H)^(n-1) := by
           apply Finset.sum_le_sum;intro l _;rw [mul_assoc]
           exact le_mul_of_one_le_right (by positivity) (hk.area i j l (ha l))
       _ = |ev (area K i j) v| * (4*H)^(n-1) := by rw [←Finset.sum_mul,mul]
       _ ≤ 4*(H^2*H^(n-1)) * (4*H)^(n-1) := mul_le_mul_of_nonneg_right he (by positivity)
       _ = 4^n * H^(2*n) := by cases n with
          | zero => omega
          | succ m => simp only [Nat.succ_sub_one];ring
       _ ≤ 4^n * H^(3*n) := by gcongr; omega
end QuiverMutation.Plane
