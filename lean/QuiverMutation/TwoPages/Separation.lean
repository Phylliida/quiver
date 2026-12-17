import QuiverMutation.TwoPages.Grid
import QuiverMutation.Plane.Pencil

namespace QuiverMutation.TwoPages
open Plane Matrix
variable {n : ℕ} {r D H : ℝ}

/-- The two endpoints constrain the slope. An arbitrarily bad choice of
scale in either eigenspace cannot make the centre height too small. -/
lemma mixed_floor {x y t d : ℝ} (hn : 0 < n) (hh : 1 ≤ H) (ht : 0 ≤ t)
    (tu : 1+t ≤ H) (hd : 1 ≤ d * H^n)
    (prod : 1 ≤ |x*y| * (H^(n-1))^2)
    (lo : 0 ≤ x + (t-d)*y) (hi : 0 ≤ x + (t+d)*y) :
    1 ≤ (x + t*y) * H^(2*n) := by
  let p := x + t*y
  have hp : 0 ≤ p := by unfold p; linarith
  have h0 : 0 < H := lt_of_lt_of_le zero_lt_one hh
  have h1 : d*|y| ≤ p := by unfold p; rcases le_total 0 y with h|h
                                      <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h]] <;> linarith
  have hy : |y| ≤ p * H^n := calc
    _ ≤ |y| *(d*H^n) := le_mul_of_one_le_right (by positivity) hd
    _ = (d*|y|)*H^n := by ring
    _ ≤ _ := by gcongr
  have hx : |x| ≤ p * H^n * H := calc
    _ = |p-t*y| := by simp [p]
    _ ≤ |p| + |t*y| := abs_sub _ _
    _ ≤ p * H^n + t*(p * H^n) := by
      rw [abs_mul,abs_of_nonneg hp,abs_of_nonneg ht]
      exact add_le_add (le_mul_of_one_le_right hp (one_le_pow₀ hh)) (by gcongr)
    _ = p * H^n * (1+t) := by ring
    _ ≤ _ := by gcongr
  have e : 1 ≤ (p * H^(2*n))^2 := calc
    1 ≤ _ := prod
    _ = |x| *|y| *(H^(n-1))^2 := by rw [abs_mul]
    _ ≤ p * H^n * H * (p * H^n) * (H^(n-1))^2 := by gcongr
    _ = p^2 * H^(n+1+n+(n-1)*2) := by rw [pow_add,pow_mul,pow_add,pow_add,pow_one];ring
    _ ≤ p^2 * H^(2*n*2) := by gcongr;omega
    _ = _ := by rw [pow_mul H (2*n),mul_pow]
  change 1 ≤ p * H^(2*n)
  nlinarith [show 0 ≤ p * H^(2*n) by positivity]

open Polynomial in
lemma root_gap {M : Mat n} (c : Control M r D) (hr : 1 < r) (hh : D+1 ≤ H) :
    1 ≤ (r-1)*H^(n-1) := by
  have h1 : 1 ≤ H := by linarith [c.one]
  let f : ℤ[X] := X-1
  have e (z : ℂ) : eval z (f.map (algebraMap ℤ ℂ)) = z-1 := by simp [f]
  have ne : eval (r:ℂ) (f.map (algebraMap ℤ ℂ)) ≠ 0 := by
    rw [e];exact_mod_cast (sub_pos.mpr hr).ne'
  have l := liouville_poly M f c.root ne h1 (fun z hz => by
    rw [e]; exact (norm_sub_le _ _).trans (by rw [norm_one];linarith [c.spectrum z hz]))
  rw [e,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hr)] at l
  exact l

structure Range (n : ℕ) (r H : ℝ) : Prop where
  one : 1 ≤ H
  upper : 1 + r^2 ≤ H
  lower : 1 ≤ radius n r * H^n

theorem range_of_control {M : Mat n} (hn : 0 < n) (c : Control M r D) (hr : 1 < r) :
    Range n r (D^(5*n)) := by
  let H := D^(5*n)
  have hdn : 2*(n:ℝ) ≤ D := c.large
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : 2 ≤ D := by linarith
  have rh := c.spectrum _ c.root
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)] at rh
  have dd : D^2 + 1 ≤ H := by
    apply le_trans _ (pow_le_pow_right₀ c.one (by omega : 3 ≤ 5*n))
    nlinarith [mul_nonneg (sq_nonneg D) (show 0 ≤ D-2 by linarith)]
  have sz : ((n:ℝ)+2)*3 ≤ H := by
    have e : 8*D ≤ D^3*D := mul_le_mul_of_nonneg_right
      (by simpa only [show (2:ℝ)^3 = 8 by norm_num] using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3)) (by linarith)
    rw [←pow_succ, show 3+1=4 by rfl] at e
    exact le_trans (by linarith : ((n:ℝ)+2)*3 ≤ D^4) (pow_le_pow_right₀ c.one (by omega))
  have hh : 1 ≤ H := one_le_pow₀ c.one
  refine ⟨hh,by nlinarith,?_⟩
  have l := root_gap c hr (show D+1 ≤ H by nlinarith)
  calc
    1 ≤ (r-1)*H^(n-1) := l
    _ ≤ (r^2-1)*H^(n-1) := mul_le_mul_of_nonneg_right (by nlinarith)
      (pow_nonneg (by linarith) _)
    _ = radius n r * (((n:ℝ)+2)*3) * H^(n-1) := by unfold radius step;field_simp
    _ ≤ radius n r * H * H^(n-1) := by
      have : 0 ≤ radius n r := by unfold radius; exact div_nonneg (step_pos hr n).le (by norm_num)
      have : 0 < H := by linarith
      gcongr
    _ = _ := by rw [mul_assoc,←pow_succ',Nat.sub_add_cancel hn]
end QuiverMutation.TwoPages
