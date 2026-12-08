import QuiverMutation.SignCoh.MIConj

/-!
# The wall element `Ψ[e_k]` explicitly (MI-LEAN.md §2)

* `ray_opExp_mul`: on series supported on the ray of `v`, `exp {f,·}` (f on the same ray) is multiplication by
  `exp(E_m f)`.
* `U_PsiK`: `Ψ[e_k]_m(1) = (1 + y_k)^{m_k}` for `m_k ≥ 0`; `PsiK_inv`: `Ψ[e_k]⁻¹ = exp {−dilogH k, ·}` and
  `U_PsiK_inv`: `Ψ[e_k]⁻¹_m(1) = (1 + y_k)^{−m_k}` for `m_k ≤ 0`; `coeff_one_add_pow`: binomial coefficients.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {B : Mat n}

/-! ### Power series facts -/

lemma expS_add {X Y : PS n} (hX : DegGe tdeg 1 X) (hY : DegGe tdeg 1 Y) :
    expS (X + Y) = expS X * expS Y := by
  have h := opExp_bilin (LinearMap.mul ℚ (PS n)) mul_degAdd (D1 := LinearMap.mul ℚ (PS n) X)
    (D2 := LinearMap.mul ℚ (PS n) Y) (D3 := LinearMap.mul ℚ (PS n) (X + Y))
    (fun e F hF => by show DegGe tdeg (e + 1) (X * F); rw [add_comm e 1]; exact hX.mul hF)
    (fun e F hF => by show DegGe tdeg (e + 1) (Y * F); rw [add_comm e 1]; exact hY.mul hF)
    (fun e F hF => by show DegGe tdeg (e + 1) ((X + Y) * F); rw [add_comm e 1]; exact (hX.add hY).mul hF)
    (fun F G => by simp only [LinearMap.mul_apply']; ring) 1 1
  have e : ∀ Z : PS n, opExp (LinearMap.mul ℚ (PS n) Z) 1 = expS Z := by
    intro Z
    rw [opExp_apply, expS]; congr 1; ext1 k
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mul_apply', pow_succ']
  have h' : opExp (LinearMap.mul ℚ (PS n) (X + Y)) (1 * 1) =
      opExp (LinearMap.mul ℚ (PS n) X) 1 * opExp (LinearMap.mul ℚ (PS n) Y) 1 := h
  rw [mul_one, e, e, e] at h'
  exact h'

lemma logS_injective {U V : PS n} (hU : DegGe tdeg 1 (U - 1)) (hV : DegGe tdeg 1 (V - 1))
    (h : logS U = logS V) : U = V := by
  have hc : ∀ {W : PS n}, DegGe tdeg 1 (W - 1) → coeff 0 W = 1 := fun {W} hW => by
    have := coeff_zero_of_degGe_one hW
    rw [map_sub, sub_eq_zero] at this; simpa using this
  have hVu := isUnit_of_coeff_zero_one (hc hV)
  obtain ⟨v, hv⟩ := hVu
  -- `W = U v⁻¹` has vanishing Euler derivatives
  set W := U * (↑v⁻¹ : PS n)
  have hvv : V * (↑v⁻¹ : PS n) = 1 := by rw [← hv]; exact v.mul_inv
  have hE : ∀ m, euler m W = 0 := by
    intro m
    have h1 := euler_logS_mul hU m
    have h2 := euler_logS_mul hV m
    rw [h] at h1
    have hinv : euler m (↑v⁻¹ : PS n) = -(euler m V) * (↑v⁻¹ : PS n) * (↑v⁻¹ : PS n) := by
      have := euler_mul m V (↑v⁻¹ : PS n)
      rw [hvv, euler_one] at this
      have e2 : V * euler m (↑v⁻¹ : PS n) = -(euler m V * ↑v⁻¹) := by
        linear_combination (-1 : PS n) * this
      calc euler m (↑v⁻¹ : PS n) = (↑v⁻¹ * V) * euler m (↑v⁻¹ : PS n) := by
              rw [← hv, v.inv_mul, one_mul]
        _ = ↑v⁻¹ * (V * euler m (↑v⁻¹ : PS n)) := by ring
        _ = _ := by rw [e2]; ring
    rw [euler_mul, hinv, ← h1, ← h2]
    have : V * (↑v⁻¹ : PS n) = 1 := hvv
    linear_combination (-(euler m (logS V) * U * ↑v⁻¹)) * this
  have hW0 : coeff 0 W = 1 := by
    have h0 : coeff 0 (↑v⁻¹ : PS n) = 1 := by
      have := congrArg (coeff 0) hvv
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, hc hV, one_mul,
        coeff_zero_eq_constantCoeff_apply, map_one] at this
      rwa [coeff_zero_eq_constantCoeff_apply]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, hc hU,
      ← coeff_zero_eq_constantCoeff_apply, h0, one_mul]
  have hW1 : W - 1 = 0 := euler_injective_off_const (fun m => by rw [map_sub, hE, euler_one, sub_zero])
    (by rw [map_sub, hW0, coeff_one, if_pos rfl, sub_self])
  have : W = 1 := sub_eq_zero.1 hW1
  calc U = W * V := by rw [show W * V = U * (↑v⁻¹ * V) by ring, ← hv, v.inv_mul, mul_one]
    _ = V := by rw [this, one_mul]

lemma expS_logS {U : PS n} (hU : DegGe tdeg 1 (U - 1)) : expS (logS U) = U := by
  have hL : DegGe tdeg 1 (logS U) := fun a ha => by
    by_contra hlt
    have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
    subst this; exact ha (coeff_zero_logS U)
  have hE : DegGe tdeg 1 (expS (logS U) - 1) := by
    intro a ha
    by_contra hlt
    have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
    subst this; apply ha; rw [map_sub, coeff_zero_expS _ hL]; simp
  exact logS_injective hE hU (logS_expS hL)

/-! ### Exponentials along a ray -/

/-- Supported on the ray of `v` (the constant term allowed). -/
def RaySupp (v : Fin n →₀ ℕ) (F : PS n) : Prop := ∀ a, coeff a F ≠ 0 → Par v a

lemma RaySupp.mul {v : Fin n →₀ ℕ} {F G : PS n} (hF : RaySupp v F) (hG : RaySupp v G) :
    RaySupp v (F * G) := fun c hc => by
  classical
  rw [coeff_mul] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  rw [← hp]; exact (hF _ (left_ne_zero_of_mul hne)).add (hG _ (right_ne_zero_of_mul hne))

lemma RaySupp.one (v : Fin n →₀ ℕ) : RaySupp v (1 : PS n) := fun a ha => by
  classical
  by_cases h : a = 0
  · subst h; exact Par.zero v
  · exfalso; apply ha; simp [coeff_one, h]

lemma RaySupp.pow {v : Fin n →₀ ℕ} {F : PS n} (hF : RaySupp v F) (k : ℕ) : RaySupp v (F ^ k) := by
  induction k with
  | zero => simpa using RaySupp.one v
  | succ k ih => rw [pow_succ]; exact ih.mul hF

lemma RaySupp.euler {v : Fin n →₀ ℕ} {F : PS n} (hF : RaySupp v F) (m : Wt n) : RaySupp v (euler m F) :=
  fun a ha => hF a (by intro h; apply ha; rw [coeff_euler, h, mul_zero])

lemma RaySupp.smul {v : Fin n →₀ ℕ} {F : PS n} (hF : RaySupp v F) (c : ℚ) : RaySupp v (c • F) :=
  fun a ha => hF a (by intro h; apply ha; simp [h])

lemma RaySupp.expS {v : Fin n →₀ ℕ} {F : PS n} (hF : RaySupp v F) : RaySupp v (expS F) := fun a ha => by
  rw [SignCoh.expS, coeff_dsum] at ha
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ((hF.pow k).smul _) a hk

variable (hB : IsSkew B)

include hB in
/-- On series supported on the ray, `exp {f,·}` is multiplication by `exp(E_m f)`. -/
theorem ray_opExp_mul {v : Fin n →₀ ℕ} (hv : v ≠ 0) {f G : PS n} (hf0 : coeff 0 f = 0) (hf : RaySupp v f)
    (hG : RaySupp v G) (m : Wt n) : expG B f m G = expS (euler m f) * G := by
  have hd := degGe_one_of_coeff_zero hf0
  have hpow : ∀ k, (ham B f m ^ k) G = (euler m f) ^ k * G := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ham_ray_mul hB hv hf (((hf.euler m).pow k).mul hG) m,
        pow_succ]; ring
  refine eq_of_eqUpTo fun N => ?_
  refine (opExp_eqUpTo (ham_isRaise B hd m) N G).trans ?_
  refine EqUpTo.trans ?_ ((expS_eqUpTo (hd.euler m) N).mul (EqUpTo.refl G)).symm
  simp only [expPart, hpow, Finset.sum_mul, smul_mul_assoc]
  exact EqUpTo.refl _

/-! ### `Ψ[e_k]` -/

/-- `log(1 + y_k)`. -/
noncomputable def Lk (k : Fin n) : PS n := logS (1 + ym (eb k))

lemma ym_pow (b : Fin n →₀ ℕ) (j : ℕ) : (ym b : PS n) ^ j = ym (j • b) := by
  induction j with
  | zero => simp [ym]
  | succ j ih => rw [pow_succ, ih, ym_mul_ym, succ_nsmul]

lemma coeff_ym (b a : Fin n →₀ ℕ) : coeff a (ym b : PS n) = if a = b then 1 else 0 := by
  classical
  simp [ym, coeff_monomial]

lemma coeff_Lk (k : Fin n) (a : Fin n →₀ ℕ) : coeff a (Lk k) =
    if a = Finsupp.single k (a k) ∧ a k ≠ 0 then (-1) ^ (a k + 1) / (a k : ℚ) else 0 := by
  classical
  have hY : ∀ j : ℕ, coeff a (if j = 0 then (0 : PS n) else
      (((-1) ^ (j + 1) / (j : ℚ) : ℚ)) • ((1 + ym (eb k)) - 1) ^ j) =
      if j ≠ 0 ∧ a = Finsupp.single k j then (-1) ^ (j + 1) / (j : ℚ) else 0 := by
    intro j
    by_cases hj : j = 0
    · simp [hj]
    · rw [if_neg hj, add_sub_cancel_left, ym_pow, coeff_smul, coeff_ym,
        show j • eb k = Finsupp.single k j by simp [eb]]
      by_cases h : a = Finsupp.single k j
      · simp [hj, h]
      · simp [hj, h]
  rw [Lk, SignCoh.logS, coeff_dsum]
  simp only [hY]
  by_cases ha : a = Finsupp.single k (a k) ∧ a k ≠ 0
  · rw [if_pos ha, Finset.sum_eq_single (a k)]
    · rw [if_pos ⟨ha.2, ha.1⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨_, h2⟩
      apply hj
      have := congrArg (· k) h2
      simp only [Finsupp.single_eq_same] at this
      exact this.symm
    · intro h; exfalso; apply h; rw [mem_range]
      have : a k ≤ tdeg a := Finsupp.le_degree k a
      omega
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply ha
    have hk : a k = j := by rw [h2]; simp
    exact ⟨by rw [hk]; exact h2, by rw [hk]; exact h1⟩

lemma euler_dilogH (k : Fin n) (m : Wt n) : euler m (dilogH k) = ((m k : ℤ) : ℚ) • Lk k := by
  classical
  ext a
  rw [coeff_euler, coeff_dilogH, coeff_smul, coeff_Lk]
  by_cases ha : a = Finsupp.single k (a k) ∧ a k ≠ 0
  · rw [if_pos ha, if_pos ha]
    have hp : pair m a = m k * a k := by
      conv_lhs => rw [ha.1]
      simp [pair, Finsupp.single_apply]
    rw [hp]
    have : ((a k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast ha.2
    push_cast
    field_simp
  · rw [if_neg ha, if_neg ha]; simp

lemma one_add_ym_sub (k : Fin n) : DegGe tdeg 1 ((1 + ym (eb k) : PS n) - 1) := by
  rw [add_sub_cancel_left]; intro a ha
  rw [coeff_ym] at ha; split_ifs at ha with h
  · subst h; simp [eb]
  · exact absurd rfl ha

lemma pow_sub_one_degGe (k : Fin n) (c : ℕ) : DegGe tdeg 1 ((1 + ym (eb k) : PS n) ^ c - 1) := by
  induction c with
  | zero => simpa using (DegGe.zero : DegGe tdeg 1 (0 : PS n))
  | succ c ih =>
    have e : (1 + ym (eb k) : PS n) ^ (c + 1) - 1 =
        ((1 + ym (eb k)) ^ c - 1) * (1 + ym (eb k)) + ((1 + ym (eb k)) - 1) := by ring
    rw [e]
    exact (show DegGe tdeg 1 (((1 + ym (eb k)) ^ c - 1) * (1 + ym (eb k)) : PS n) by
      simpa using ih.mul (DegGe.of_zero (1 + ym (eb k) : PS n))).add (one_add_ym_sub k)

lemma logS_one : logS (1 : PS n) = 0 := by
  ext c
  rw [SignCoh.logS, coeff_dsum, map_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hk
  · simp
  · rw [sub_self, zero_pow hk, smul_zero, map_zero]

lemma expS_zero : expS (0 : PS n) = 1 := by
  ext c
  rw [expS, coeff_dsum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [zero_pow hk, smul_zero, map_zero]
  · intro h; exact absurd (mem_range.2 (Nat.succ_pos _)) h

lemma expS_nsmul_Lk (k : Fin n) (c : ℕ) : expS ((c : ℚ) • Lk k) = (1 + ym (eb k) : PS n) ^ c := by
  have hl : logS ((1 + ym (eb k) : PS n) ^ c) = (c : ℚ) • Lk k := by
    induction c with
    | zero => rw [pow_zero, logS_one]; simp
    | succ c ih =>
      rw [pow_succ, logS_mul (pow_sub_one_degGe k c) (one_add_ym_sub k), ih, Lk]
      push_cast; rw [add_smul, one_smul]
  rw [← hl, expS_logS (pow_sub_one_degGe k c)]

lemma coeff_one_add_pow (k : Fin n) (c : ℕ) (e : Fin n →₀ ℕ) :
    coeff e ((1 + ym (eb k) : PS n) ^ c) = if e = Finsupp.single k (e k) then (c.choose (e k) : ℚ) else 0 := by
  classical
  have ht : ∀ t : ℕ, coeff e ((ym (eb k) : PS n) ^ t * 1 ^ (c - t) * (c.choose t : PS n)) =
      if e = Finsupp.single k t then (c.choose t : ℚ) else 0 := by
    intro t
    rw [one_pow, mul_one, ym_pow, show t • eb k = Finsupp.single k t by simp [eb],
      show ((c.choose t : ℕ) : PS n) = (c.choose t : ℚ) • (1 : PS n) by
        rw [Nat.cast_smul_eq_nsmul ℚ, nsmul_one], mul_smul_comm, mul_one,
      coeff_smul, coeff_ym]
    split_ifs <;> simp
  rw [add_comm, add_pow, map_sum, Finset.sum_congr rfl (fun t _ => ht t)]
  by_cases he : e = Finsupp.single k (e k)
  · rw [if_pos he]
    by_cases hle : e k ≤ c
    · rw [Finset.sum_eq_single (e k)]
      · rw [if_pos he]
      · intro t _ ht'; rw [if_neg]; intro h; apply ht'; rw [h]; simp
      · intro h; exact absurd (mem_range.2 (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun t ht' => ?_
      rw [if_neg]; intro h
      have := congrArg (· k) h; simp at this
      rw [mem_range] at ht'; omega
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]; intro h; apply he
    have hk : e k = t := by rw [h]; simp
    rw [hk]; exact h

include hB in
lemma PsiK_mem_ray (k : Fin n) :
    PsiK hB k ∈ G B (raySet (Sall n) (eb k)) ((AddClosed.sall (n := n)).ray (eb k)) :=
  isGElt_expG B hB ((AddClosed.sall (n := n)).ray (eb k)) (dilogH_coeff_zero k) (dilogH_supp_ray k)

lemma dilogH_raySupp (k : Fin n) : RaySupp (eb k) (dilogH k) := fun a ha => (dilogH_ray k a ha).2

include hB in
/-- `U_m` of `Ψ[e_k]`. -/
lemma U_PsiK (k : Fin n) (m : Wt n) : (PsiK hB k).val m 1 = expS (((m k : ℤ) : ℚ) • Lk k) := by
  rw [PsiK, expU_val, ray_opExp_mul hB (eb_ne_zero k) (dilogH_coeff_zero k) (dilogH_raySupp k)
    (RaySupp.one _) m, mul_one, euler_dilogH]

include hB in
lemma U_PsiK_nat (k : Fin n) (m : Wt n) {c : ℕ} (hc : m k = c) :
    (PsiK hB k).val m 1 = (1 + ym (eb k) : PS n) ^ c := by
  rw [U_PsiK, hc]; push_cast; exact expS_nsmul_Lk k c

lemma neg_dilogH_supp (k : Fin n) : SuppIn (Sall n) (-dilogH k) := fun a ha _ => ha

lemma neg_dilogH_coeff_zero (k : Fin n) : coeff 0 (-dilogH k) = 0 := by
  rw [map_neg, dilogH_coeff_zero, neg_zero]

include hB in
/-- `Ψ[e_k]⁻¹ = exp {−dilogH k, ·}`. -/
theorem PsiK_inv (k : Fin n) :
    (PsiK hB k)⁻¹ = expU hB AddClosed.sall (neg_dilogH_coeff_zero k) (neg_dilogH_supp k) := by
  apply inv_eq_of_mul_eq_one_right
  have hP := (expU_mem hB AddClosed.sall (dilogH_coeff_zero k) (dilogH_supp k))
  have hN := (expU_mem hB AddClosed.sall (neg_dilogH_coeff_zero k) (neg_dilogH_supp k))
  refine units_eq_one (S := Sall n) ((G B _ _).mul_mem hP hN) fun m => ?_
  have hr : RaySupp (eb k) (-dilogH k) := fun a ha => dilogH_raySupp k a (by simpa using ha)
  rw [units_mul_val_apply, expU_val, PsiK, expU_val,
    ray_opExp_mul hB (eb_ne_zero k) (neg_dilogH_coeff_zero k) hr (RaySupp.one _) m, mul_one,
    ray_opExp_mul hB (eb_ne_zero k) (dilogH_coeff_zero k) (dilogH_raySupp k)
      ((hr.euler m).expS) m, ← expS_add, map_neg, add_neg_cancel, expS_zero]
  · exact (degGe_one_of_coeff_zero (dilogH_coeff_zero k)).euler m
  · exact (degGe_one_of_coeff_zero (neg_dilogH_coeff_zero k)).euler m

include hB in
lemma U_PsiK_inv (k : Fin n) (m : Wt n) {c : ℕ} (hc : -m k = c) :
    ((PsiK hB k)⁻¹).val m 1 = (1 + ym (eb k) : PS n) ^ c := by
  have hr : RaySupp (eb k) (-dilogH k) := fun a ha => dilogH_raySupp k a (by simpa using ha)
  rw [PsiK_inv, expU_val, ray_opExp_mul hB (eb_ne_zero k) (neg_dilogH_coeff_zero k) hr (RaySupp.one _) m,
    mul_one, map_neg, euler_dilogH, ← neg_smul, show -(((m k : ℤ) : ℚ)) = ((c : ℕ) : ℚ) by
      rw [← Int.cast_neg, hc]; simp]
  exact expS_nsmul_Lk k c

lemma bsh_apply_k (B : Mat n) (k : Fin n) (b : Fin n →₀ ℕ) : bsh B b k = om B (eb k) b := by
  classical
  simp [bsh, om, Matrix.mulVec, dotProduct, Finsupp.single_apply]

end QuiverMutation.SignCoh
