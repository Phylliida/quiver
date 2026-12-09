import QuiverMutation.Positivity.Walk

/-!
# The zero set at a critical point of the walk (`docs/formalization-survey/pos/CSDPOS.md` A4)

`z` generic on `v^⊥` over `ℤⁿ` (`GenZ z v`), `p = ω(·,v)`, `z_c = z + t p`. For `a, b` in the zero set of `z_c`:
`z(ω(b,v) a − ω(a,v) b) = 0`, so `ω(b,v) a − ω(a,v) b ∈ ℚ v` (`key_inRay`). Consequences:
* `om_ne_of_zero`: a zero-set vector `w` not parallel to `v` has `ω(w,v) ≠ 0`;
* `par_of_zero`: if moreover `a` is in the zero set and `ω(a,w) = 0`, then `a ∥ w`
  (the zero set is a rank-2 lattice on which `ω` is nondegenerate).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-- `Σ c_i z_i` for an integer vector `c`. -/
def zvalZ (z : Fin n → ℝ) (c : Fin n → ℤ) : ℝ := ∑ i, (c i : ℝ) * z i

/-- `z` vanishes on `ℤⁿ` exactly along the line of `v`. -/
def GenZ (z : Fin n → ℝ) (v : Fin n →₀ ℕ) : Prop :=
  ∀ c : Fin n → ℤ, zvalZ z c = 0 → ∃ k m : ℤ, k ≠ 0 ∧ k • c = m • toL v

lemma zvalZ_toL (z : Fin n → ℝ) (a : Fin n →₀ ℕ) : zvalZ z (toL a) = zval z a := by
  simp [zvalZ, zval, toL, nsmul_eq_mul]

lemma zvalZ_sub_smul (z : Fin n → ℝ) (x y : ℤ) (c d : Fin n → ℤ) :
    zvalZ z (x • c - y • d) = x * zvalZ z c - y * zvalZ z d := by
  simp only [zvalZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `ω(c, w)` for an integer vector `c`. -/
def omZ (B : Mat n) (c : Fin n → ℤ) (w : Fin n →₀ ℕ) : ℤ := ∑ i, ∑ j, c i * B i j * w j

lemma omZ_toL (B : Mat n) (a w : Fin n →₀ ℕ) : omZ B (toL a) w = om B a w := rfl

lemma omZ_sub_smul (B : Mat n) (x y : ℤ) (c d : Fin n → ℤ) (w : Fin n →₀ ℕ) :
    omZ B (x • c - y • d) w = x * omZ B c w - y * omZ B d w := by
  simp only [omZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma omZ_smul (B : Mat n) (m : ℤ) (c : Fin n → ℤ) (w : Fin n →₀ ℕ) : omZ B (m • c) w = m * omZ B c w := by
  simp only [omZ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {B : Mat n} (hB : IsSkew B)

/-- **Key identity**: zero-set vectors `a, b` of `z + t·ω(·,v)` satisfy `ω(b,v) a − ω(a,v) b ∈ ℚ v`. -/
lemma key_inRay {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hz : GenZ z v) {t : ℝ} {a b : Fin n →₀ ℕ}
    (ha : zval (zt z (zfun B v) t) a = 0) (hb : zval (zt z (zfun B v) t) b = 0) :
    ∃ k m : ℤ, k ≠ 0 ∧ k • (om B b v • toL a - om B a v • toL b) = m • toL v := by
  apply hz
  rw [zvalZ_sub_smul, zvalZ_toL, zvalZ_toL]
  rw [zval_zt, zval_zfun] at ha hb
  have ha' : zval z a = -(t * (om B a v : ℝ)) := by linarith
  have hb' : zval z b = -(t * (om B b v : ℝ)) := by linarith
  rw [ha', hb']; ring

include hB in
lemma om_ne_of_zero {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hgen : ∀ a ∈ Sall n, zval z a = 0 → Par v a)
    {t : ℝ} {w : Fin n →₀ ℕ} (hw0 : w ≠ 0) (hw : zval (zt z (zfun B v) t) w = 0) (hwv : ¬ Par v w) :
    om B w v ≠ 0 := by
  intro h
  apply hwv
  apply hgen w hw0
  rw [zval_zt, zval_zfun, h] at hw
  simpa using hw

include hB in
/-- **Rank two**: in the zero set, `ω(a, w) = 0` forces `a ∥ w` (when `ω(w,v) ≠ 0`). -/
lemma par_of_zero {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hz : GenZ z v) {t : ℝ} {a w : Fin n →₀ ℕ}
    (ha : zval (zt z (zfun B v) t) a = 0) (hw : zval (zt z (zfun B v) t) w = 0) (hwv : om B w v ≠ 0)
    (haw : om B a w = 0) : Par w a := by
  obtain ⟨k, m, hk, he⟩ := key_inRay hz ha hw
  have h1 := congrArg (fun c => omZ B c w) he
  simp only [omZ_smul, omZ_sub_smul, omZ_toL, haw, om_self B hB w, mul_zero, sub_zero] at h1
  have hvw : om B v w = -om B w v := om_swap B hB w v
  rw [hvw] at h1
  have hm : m = 0 := by
    have : m * om B w v = 0 := by linarith [h1]
    exact (mul_eq_zero.1 this).resolve_right hwv
  subst hm
  rw [zero_smul] at he
  have he2 : om B w v • toL a - om B a v • toL w = 0 := by
    have := (smul_eq_zero.1 he).resolve_left hk
    exact this
  intro i j
  have hi := congrFun he2 i
  have hj := congrFun he2 j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toL_apply, Pi.zero_apply] at hi hj
  have : om B w v * ((a i : ℤ) * w j) = om B w v * ((a j : ℤ) * w i) := by
    have e1 : om B w v * a i = om B a v * w i := by linarith
    have e2 : om B w v * a j = om B a v * w j := by linarith
    calc om B w v * ((a i : ℤ) * w j) = (om B w v * a i) * w j := by ring
      _ = om B a v * w i * w j := by rw [e1]
      _ = (om B w v * a j) * w i := by rw [e2]; ring
      _ = om B w v * ((a j : ℤ) * w i) := by ring
  exact mul_left_cancel₀ hwv this

end QuiverMutation.Positivity
