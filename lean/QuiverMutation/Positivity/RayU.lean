import QuiverMutation.Positivity.Push2

/-!
# Explicit ray elements

* `expS_logS`, `logS_inj`, `expS_add`: `exp`/`log` of series with constant term `1`.
* `expG_one_ray`: for `h` supported on the line of `v`, `exp{h,·}_m(1) = exp(euler_m h)`.
* `euler_liH`: `euler_m (Li_v) = ⟨m,v⟩ · log(1 + y^v)`.
* `liU hB v q = exp{q Li_v, ·}` and `logS ((liU hB v q)_m 1) = (q ⟨m,v⟩) log(1 + y^v)`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-! ### `exp` and `log` -/

lemma degGe_one_sub_of_coeff {U : PS n} (h : coeff 0 U = 1) : DegGe tdeg 1 (U - 1) :=
  degGe_one_of_coeff_zero (by rw [map_sub, h, coeff_one, if_pos rfl, sub_self])

lemma coeff_zero_of_degGe_sub {U : PS n} (h : DegGe tdeg 1 (U - 1)) : coeff 0 U = 1 := by
  have := coeff_zero_of_degGe_one h
  rw [map_sub, coeff_one, if_pos rfl, sub_eq_zero] at this
  exact this

lemma eq_one_of_logS_eq_zero {W : PS n} (hW : DegGe tdeg 1 (W - 1)) (h : logS W = 0) : W = 1 := by
  have key : ∀ m, euler m (W - 1) = 0 := fun m => by
    rw [map_sub, euler_one, sub_zero, ← euler_logS_mul hW m, h, map_zero, zero_mul]
  exact sub_eq_zero.1 (euler_injective_off_const key (coeff_zero_of_degGe_one hW))

lemma logS_inj {U V : PS n} (hU : DegGe tdeg 1 (U - 1)) (hV : DegGe tdeg 1 (V - 1)) (h : logS U = logS V) :
    U = V := by
  obtain ⟨Vu, hVu⟩ := isUnit_of_coeff_zero_one (coeff_zero_of_degGe_sub hV)
  set Q := U * ↑Vu⁻¹
  have hQV : Q * V = U := by rw [← hVu]; simp [Q, mul_assoc]
  have hcV : constantCoeff (↑Vu⁻¹ : PS n) = 1 := by
    have h1 := congrArg constantCoeff (Units.mul_inv Vu)
    rw [map_mul, map_one, hVu, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_of_degGe_sub hV,
      one_mul] at h1
    exact h1
  have hQ : DegGe tdeg 1 (Q - 1) := by
    refine degGe_one_sub_of_coeff ?_
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, hcV, mul_one, ← coeff_zero_eq_constantCoeff_apply]
    exact coeff_zero_of_degGe_sub hU
  have h0 : logS Q = 0 := by
    have := logS_mul hQ hV
    rw [hQV, h] at this
    exact (add_eq_right.1 this.symm)
  rw [← hQV, eq_one_of_logS_eq_zero hQ h0, one_mul]

lemma degGe_logS (U : PS n) : DegGe tdeg 1 (logS U) := degGe_one_of_coeff_zero (coeff_zero_logS U)

lemma degGe_expS_sub {X : PS n} (hX : DegGe tdeg 1 X) : DegGe tdeg 1 (expS X - 1) :=
  degGe_one_sub_of_coeff (coeff_zero_expS X hX)

theorem expS_logS {U : PS n} (hU : DegGe tdeg 1 (U - 1)) : expS (logS U) = U :=
  logS_inj (degGe_expS_sub (degGe_logS U)) hU (logS_expS (degGe_logS U))

theorem expS_add {X Y : PS n} (hX : DegGe tdeg 1 X) (hY : DegGe tdeg 1 Y) :
    expS X * expS Y = expS (X + Y) := by
  have hXY := hX.add hY
  have hm : DegGe tdeg 1 (expS X * expS Y - 1) := by
    refine degGe_one_sub_of_coeff ?_
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_zero_expS X hX, coeff_zero_expS Y hY, one_mul]
  refine logS_inj hm (degGe_expS_sub hXY) ?_
  rw [logS_mul (degGe_expS_sub hX) (degGe_expS_sub hY), logS_expS hX, logS_expS hY, logS_expS hXY]

/-! ### Series on a line -/

/-- `F` is supported on the line of `v` (including `0`). -/
def SuppPar (v : Fin n →₀ ℕ) (F : PS n) : Prop := ∀ a, coeff a F ≠ 0 → Par v a

lemma SuppPar.mul {v : Fin n →₀ ℕ} {F G : PS n} (hF : SuppPar v F) (hG : SuppPar v G) :
    SuppPar v (F * G) := by
  intro c hc
  rw [coeff_mul] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  rw [← hp]
  exact (hF _ (left_ne_zero_of_mul hne)).add (hG _ (right_ne_zero_of_mul hne))

lemma SuppPar.one (v : Fin n →₀ ℕ) : SuppPar v (1 : PS n) := by
  intro a ha
  rw [coeff_one] at ha
  split_ifs at ha with h
  · rw [h]; exact Par.zero v
  · exact absurd rfl ha

lemma SuppPar.pow {v : Fin n →₀ ℕ} {F : PS n} (hF : SuppPar v F) : ∀ k, SuppPar v (F ^ k)
  | 0 => by rw [pow_zero]; exact SuppPar.one v
  | k + 1 => by rw [pow_succ]; exact (SuppPar.pow hF k).mul hF

lemma SuppPar.euler {v : Fin n →₀ ℕ} {F : PS n} (hF : SuppPar v F) (m : Wt n) : SuppPar v (euler m F) :=
  fun a ha => hF a (by rw [coeff_euler] at ha; exact right_ne_zero_of_mul ha)

lemma suppPar_liH (v : Fin n →₀ ℕ) : SuppPar v (liH v) := fun a ha => by
  obtain ⟨t, -, rfl⟩ := coeff_liH_ne_zero ha
  exact par_smul v t

variable {B : Mat n}

lemma om_eq_zero_of_par (hB : IsSkew B) {v a b : Fin n →₀ ℕ} (hv : v ≠ 0) (ha : Par v a) (hb : Par v b) :
    om B a b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp [om]
  · exact om_self_par hB hb0 (par_trans hv (par_symm' hb) ha)

lemma ham_eq_mul (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) {h F : PS n} (hh : SuppPar v h)
    (hF : SuppPar v F) (m : Wt n) : ham B h m F = euler m h * F := by
  ext c
  rw [ham_apply, coeff_wbr, coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_euler]
  by_cases h1 : coeff p.1 h = 0
  · simp [h1]
  by_cases h2 : coeff p.2 F = 0
  · simp [h2]
  rw [om_eq_zero_of_par hB hv (hh _ h1) (hF _ h2)]
  simp only [pair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, zero_add]
  ring

theorem expG_one_ray (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) {h : PS n} (hh : SuppPar v h)
    (m : Wt n) : expG B h m 1 = expS (euler m h) := by
  have hk : ∀ k, (ham B h m ^ k) 1 = (euler m h) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ham_eq_mul hB hv hh ((hh.euler m).pow k), pow_succ']
  simp only [expG, opExp_apply, expS, hk]

lemma pair_nsmul (m : Wt n) (t : ℕ) (a : Fin n →₀ ℕ) : pair m (t • a) = t * pair m a := by
  simp only [pair, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

lemma ym_pow (v : Fin n →₀ ℕ) (k : ℕ) : (ym v : PS n) ^ k = ym (k • v) := by
  induction k with
  | zero => simp [ym]
  | succ k ih => rw [pow_succ, ih, ym_mul_ym, succ_nsmul]

lemma euler_liH (v : Fin n →₀ ℕ) (m : Wt n) :
    euler m (liH v) = (pair m v : ℚ) • logS (1 + ym v) := by
  classical
  ext a
  rw [coeff_euler, coeff_smul, coeff_liH, logS, coeff_dsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [add_sub_cancel_left]
  split_ifs with hat ht0 ht0
  · subst ht0; simp [liC]
  · rw [coeff_smul, ym_pow, ym, coeff_monomial, if_pos hat, hat, pair_nsmul, liC, if_neg ht0]
    have : (t : ℚ) ≠ 0 := by exact_mod_cast ht0
    push_cast
    field_simp
  · simp
  · rw [coeff_smul, ym_pow, ym, coeff_monomial, if_neg hat]
    simp

variable (hB : IsSkew B)

lemma liH_smul_coeff_zero (v : Fin n →₀ ℕ) (q : ℚ) : coeff 0 (q • liH v) = 0 := by
  rw [coeff_smul, liH_coeff_zero, mul_zero]

/-- `exp{q Li_v, ·}`. -/
noncomputable def liU (v : Fin n →₀ ℕ) (q : ℚ) : (OpFam n)ˣ :=
  expU hB AddClosed.sall (liH_smul_coeff_zero v q) (fun a ha _ => ha)

lemma liU_mem (v : Fin n →₀ ℕ) (q : ℚ) : liU hB v q ∈ G B (Sall n) AddClosed.sall := expU_mem _ _ _ _

lemma logS_liU {v : Fin n →₀ ℕ} (hv : v ≠ 0) (q : ℚ) (m : Wt n) :
    logS ((liU hB v q).val m 1) = (q * pair m v) • logS (1 + ym v) := by
  rw [liU, expU_val, expG_one_ray hB hv (fun a ha => suppPar_liH v a (by
      rw [coeff_smul] at ha; exact right_ne_zero_of_mul ha)), map_smul, euler_liH, smul_smul,
    logS_expS]
  exact (degGe_logS _).smul _

lemma liU_one {v : Fin n →₀ ℕ} (hv : v ≠ 0) (q : ℚ) (m : Wt n) :
    (liU hB v q).val m 1 = expS ((q * pair m v) • logS (1 + ym v)) := by
  rw [← logS_liU hB hv q m, expS_logS]
  rw [liU, expU_val, expG_one_ray hB hv (fun a ha => suppPar_liH v a (by
      rw [coeff_smul] at ha; exact right_ne_zero_of_mul ha))]
  exact degGe_expS_sub (degGe_one_of_coeff_zero (by
    rw [coeff_euler, coeff_smul, liH_coeff_zero, mul_zero, mul_zero]))

end QuiverMutation.Positivity
