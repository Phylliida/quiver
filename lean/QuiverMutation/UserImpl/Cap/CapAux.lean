import QuiverMutation.UserImpl.Cap.CapWalls

/-!
# Coordinates at the auxiliary parameter (CAP-LEAN-BLUEPRINT M6, CAP Step 4.3, square-root form)

* `adjR_ratio_le`: a ratio of entries of a row of `adj(ρI − M)` at an eigenvalue is at most `(n!(2Θ'+1)ⁿ)ⁿ`
  (`norm_adjVal_le` above, `adjVal_lower` below). Hence `sage_entry_le`: `|v₊ a|, |v₋' a| ≤ capXv`.
* `K_bound`: `|ℓ⁺(L e_a) ℓ⁻(L e_b)| / |ℓ⁺·y⁺| ≤ Kc n β` (`K_le` for the user's quiver, with `y = L⁻¹ y⁺`).
* `coord_aux_le` (M6): at a `δ`-good `u' ∈ (uρ⁻², u]` with chamber frame `w'` and the `gstar_sec` heights, the
  `w'`-coordinates of every `L e_a` have `ℓ¹`-norm at most `capHt n β`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### Adjugate entries -/

lemma adjVal_eq_sum_adjR (M W : Mat n) (ρ : ℝ) :
    adjVal M W (ρ : ℂ) = ((∑ i, ∑ j, (W i j : ℝ) * adjR M ρ i j : ℝ) : ℂ) := by
  rw [adjVal_ofReal]; rfl

lemma sum_abs_single (r a : Fin n) : (∑ i, ∑ j, (|(Matrix.single r a (1 : ℤ) i j : ℝ)|)) = 1 := by
  simp [Matrix.single_apply, ite_and, apply_ite (abs : ℝ → ℝ)]

lemma adjVal_single (M : Mat n) (ρ : ℝ) (r a : Fin n) :
    adjVal M (Matrix.single r a 1) (ρ : ℂ) = ((adjR M ρ r a : ℝ) : ℂ) := by
  rw [adjVal_eq_sum_adjR]; congr 1; simp [Matrix.single_apply, ite_and]

lemma adjR_abs_le (M : Mat n) {ρ Θ' : ℝ} (hρ : |ρ| ≤ Θ') (hA : ∀ i j, (|M i j| : ℝ) ≤ Θ')
    (r a : Fin n) : |adjR M ρ r a| ≤ n.factorial * (2 * Θ' + 1) ^ n := by
  have hΘ : 0 ≤ Θ' := (abs_nonneg _).trans hρ
  have h := norm_adjVal_le M (Matrix.single r a 1) (z := (ρ : ℂ)) (A := Θ') (c := 2 * Θ' + 1)
    (by linarith) hA (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  rw [adjVal_single, Complex.norm_real, Real.norm_eq_abs, sum_abs_single, one_mul] at h
  exact h

lemma adjR_abs_ge (M : Mat n) {ρ Θ' : ℝ} (hroot : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ))
    (hΛ : ∀ l : ℂ, (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ Θ') (hΘ : 0 ≤ Θ')
    (hA : ∀ i j, (|M i j| : ℝ) ≤ Θ') (r a : Fin n) (h0 : adjR M ρ r a ≠ 0) :
    1 ≤ |adjR M ρ r a| * ((n.factorial : ℝ) * (2 * Θ' + 1) ^ n) ^ (n - 1) := by
  have h := adjVal_lower M (Matrix.single r a 1) hroot
    (by rw [adjVal_single]; exact_mod_cast h0) hΛ hΘ hA
  rw [adjVal_single, Complex.norm_real, Real.norm_eq_abs, sum_abs_single, one_mul,
    show Θ' + Θ' + 1 = 2 * Θ' + 1 by ring] at h
  have h1 : (1 : ℝ) ≤ n.factorial * (2 * Θ' + 1) ^ n := by
    have h2 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h3 : (1 : ℝ) ≤ (2 * Θ' + 1) ^ n := one_le_pow₀ (by linarith)
    nlinarith
  rwa [max_eq_right h1] at h

/-- **Ratios of adjugate entries.** -/
lemma adjR_ratio_le (M : Mat n) {ρ Θ' : ℝ} (hn : 1 ≤ n)
    (hroot : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot (ρ : ℂ)) (hρ : |ρ| ≤ Θ')
    (hΛ : ∀ l : ℂ, (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ Θ')
    (hA : ∀ i j, (|M i j| : ℝ) ≤ Θ') (r a k : Fin n) (hk : adjR M ρ r k ≠ 0) :
    |adjR M ρ r a / adjR M ρ r k| ≤ ((n.factorial : ℝ) * (2 * Θ' + 1) ^ n) ^ n := by
  have hΘ : 0 ≤ Θ' := (abs_nonneg _).trans hρ
  set X := (n.factorial : ℝ) * (2 * Θ' + 1) ^ n with hXdef
  have h1 := adjR_abs_le M hρ hA r a
  have h2 := adjR_abs_ge M hroot hΛ hΘ hA r k hk
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  rw [abs_div, div_le_iff₀ (abs_pos.2 hk)]
  calc |adjR M ρ r a| ≤ X := h1
    _ ≤ X * (|adjR M ρ r k| * X ^ (n - 1)) := le_mul_of_one_le_right hX h2
    _ = X ^ n * |adjR M ρ r k| := by
        rw [show X ^ n = X * X ^ (n - 1) by rw [← pow_succ']; congr 1; omega]; ring

/-! ### Real inequalities of the normalization (CAP Step 4.3) -/

/-- The `λ₊` term: `|ℓ⁺(Le_a)|/(√u' √E) ≤ ρ s √(Xv Kc)`. -/
lemma term_plus_le {pa a p m E u u' ρ s Xv Kc : ℝ} (hp : 0 < p) (hm : 0 < m) (hE : 0 < E)
    (hu' : 0 < u') (hu : u = m / (p * s ^ 2)) (hs : 0 < s) (hρ : 0 < ρ) (hlo : u < ρ ^ 2 * u')
    (hpa : |pa| = a / p) (ha : 0 ≤ a) (hXv : a ≤ Xv) (hK : a ≤ Kc * (p * m * E)) :
    |pa| / (Real.sqrt u' * Real.sqrt E) ≤ ρ * s * Real.sqrt (Xv * Kc) := by
  have hKc : 0 ≤ Kc := by
    by_contra h; push_neg at h
    have : Kc * (p * m * E) < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hlhs : 0 ≤ |pa| / (Real.sqrt u' * Real.sqrt E) := by positivity
  rw [show ρ * s * Real.sqrt (Xv * Kc) = Real.sqrt ((ρ * s) ^ 2 * (Xv * Kc)) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [hpa, div_pow, mul_pow, Real.sq_sqrt hu'.le, Real.sq_sqrt hE.le, div_pow,
    div_div, div_le_iff₀ (by positivity)]
  -- `m < ρ² u' p s²`
  have hm' : m < ρ ^ 2 * u' * p * s ^ 2 := by
    rw [hu, div_lt_iff₀ (by positivity)] at hlo; linarith
  have h1 : a ^ 2 ≤ Xv * (Kc * (p * m * E)) := by
    rw [sq]; exact mul_le_mul hXv hK ha (ha.trans hXv)
  have h2 : Kc * (p * m * E) ≤ Kc * (p * (ρ ^ 2 * u' * p * s ^ 2) * E) := by
    apply mul_le_mul_of_nonneg_left _ hKc
    apply mul_le_mul_of_nonneg_right _ hE.le
    exact mul_le_mul_of_nonneg_left hm'.le hp.le
  have hXv0 : 0 ≤ Xv := ha.trans hXv
  calc a ^ 2 ≤ Xv * (Kc * (p * (ρ ^ 2 * u' * p * s ^ 2) * E)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hXv0)
    _ = (ρ * s) ^ 2 * (Xv * Kc) * (p ^ 2 * (u' * E)) := by ring

/-- The `λ₋` term: `√u' |ℓ⁻(Le_a)|/√E ≤ √(Xv Kc)`. -/
lemma term_minus_le {ma b p m E u u' s Xv Kc : ℝ} (hp : 0 < p) (hm : 0 < m) (hE : 0 < E)
    (hu' : 0 < u') (hu : u = m / (p * s ^ 2)) (hs : 1 ≤ s) (hhi : u' ≤ u)
    (hma : |ma| = b / m) (hb : 0 ≤ b) (hXv : b ≤ Xv) (hK : b ≤ Kc * (p * m * E)) :
    Real.sqrt u' * |ma| / Real.sqrt E ≤ Real.sqrt (Xv * Kc) := by
  have hKc : 0 ≤ Kc := by
    by_contra h; push_neg at h
    have : Kc * (p * m * E) < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  apply Real.le_sqrt_of_sq_le
  rw [hma, div_pow, mul_pow, Real.sq_sqrt hu'.le, Real.sq_sqrt hE.le, div_pow,
    div_le_iff₀ hE]
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hu'' : u' ≤ m / (p * s ^ 2) := hu ▸ hhi
  have hXv0 : 0 ≤ Xv := hb.trans hXv
  -- `u' b²/m² ≤ (m/(p s²)) b²/m² = b²/(p m s²) ≤ b Kc E/s² ≤ Xv Kc E`
  have h1 : u' * (b ^ 2 / m ^ 2) ≤ m / (p * s ^ 2) * (b ^ 2 / m ^ 2) :=
    mul_le_mul_of_nonneg_right hu'' (by positivity)
  have h2 : m / (p * s ^ 2) * (b ^ 2 / m ^ 2) = b * b / (p * m * s ^ 2) := by
    field_simp
  have h3 : b * b / (p * m * s ^ 2) ≤ Xv * (Kc * (p * m * E)) / (p * m * s ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul hXv hK hb hXv0) (by positivity)
  have h4 : Xv * (Kc * (p * m * E)) / (p * m * s ^ 2) = Xv * Kc * E / s ^ 2 := by
    field_simp
  have h5 : Xv * Kc * E / s ^ 2 ≤ Xv * Kc * E := div_le_self (by positivity) hs2
  linarith

/-- `ℓ¹`-norm of sign-coherent coordinates against heights `≥ h`. -/
lemma sum_abs_mul_le {φ : Fin n → ℝ} {h : ℝ} (hh : 0 < h) (hφ : ∀ v, h ≤ φ v) {z : Vec n}
    (hz : Nonneg z ∨ Nonpos z) : h * ∑ v, |(z v : ℝ)| ≤ |ev φ z| := by
  rw [Finset.mul_sum]
  rcases hz with hz | hz
  · have hs : ∀ v ∈ Finset.univ, h * |(z v : ℝ)| ≤ φ v * (z v : ℝ) := by
      intro v _
      have hzv : (0 : ℝ) ≤ z v := by exact_mod_cast hz v
      rw [abs_of_nonneg hzv]; exact mul_le_mul_of_nonneg_right (hφ v) hzv
    refine (Finset.sum_le_sum hs).trans (le_abs_self _)
  · have hs : ∀ v ∈ Finset.univ, h * |(z v : ℝ)| ≤ -(φ v * (z v : ℝ)) := by
      intro v _
      have hzv : (z v : ℝ) ≤ 0 := by exact_mod_cast hz v
      rw [abs_of_nonpos hzv, ← mul_neg]; exact mul_le_mul_of_nonneg_right (hφ v) (by linarith)
    refine (Finset.sum_le_sum hs).trans ?_
    rw [Finset.sum_neg_distrib]; exact neg_le_abs _

namespace CapSetup

variable {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : CapSetup B σ ψ)

/-! ### Transported eigen data -/

/-- `ℓ⁺(L e_a)`. -/
noncomputable def pA (a : Fin n) : ℝ := ellP S.sd ⬝ᵥ (toReal S.L *ᵥ Pi.single a 1)

/-- `ℓ⁻(L e_a)`. -/
noncomputable def mA (a : Fin n) : ℝ := ellM S.sd ⬝ᵥ (toReal S.L *ᵥ Pi.single a 1)

/-- `ℓ⁺(y⁺)`. -/
noncomputable def E : ℝ := ellP S.sd ⬝ᵥ S.sd.yp

lemma E_ne : S.E ≠ 0 := ellP_yp_ne_zero S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd

lemma vp_eq (a : Fin n) : S.vp a = S.κp * S.pA a := by
  have := S.hvpL (Pi.single a 1); rwa [dotProduct_single, mul_one] at this

lemma vm_eq (a : Fin n) : S.vm a = S.κm * S.mA a := by
  have := S.hvmL (Pi.single a 1); rwa [dotProduct_single, mul_one] at this

lemma vR_simple (a : Fin n) : vR (simple a : Vec n) = Pi.single a 1 := by
  ext i; simp [vR, simple, Pi.single_apply]

/-- `φ_{u'}(L e_a) = ℓ⁺(L e_a) − u' ℓ⁻(L e_a)`. -/
lemma ev_phiU_L (u' : ℝ) (a : Fin n) :
    ev (phiU S.sd u') (S.L *ᵥ simple a) = S.pA a - u' * S.mA a := by
  rw [ev_phiU, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, vR_simple, pA, mA, qF, pF,
    neg_dotProduct, neg_dotProduct]; ring

/-- `u = |κ₋|/(|κ₊| s²)`. -/
lemma u_abs : S.u = |S.κm| / (|S.κp| * sageS n ^ 2) := by
  have hs := sageS_pos n
  unfold u
  rcases lt_or_gt_of_ne S.hκp with h | h
  · have hm : 0 < S.κm := by
      by_contra hc; push_neg at hc; have := S.hκ; nlinarith
    rw [abs_of_neg h, abs_of_pos hm]; field_simp
  · have hm : S.κm < 0 := by
      by_contra hc; push_neg at hc; have := S.hκ; nlinarith
    rw [abs_of_pos h, abs_of_neg hm]

/-! ### Sage's rows (`sage_entry_le`) and `K` -/

variable {β : ℕ}

omit S in
lemma roots_le (hβ : maxAbs B ≤ β) :
    ∀ l : ℂ, ((cU B σ).charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ capTheta n β := by
  intro l hl
  have hne : (cU B σ).charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic _).map _).ne_zero
  exact cox_eigenvalue_le (relabel_le hβ) ((mem_roots hne).2 hl)

lemma capXv_eq : capXv n β = ((n.factorial : ℝ) * (2 * capTheta n β + 1) ^ n) ^ n := by
  unfold capXv capX1 capCB capTheta; ring

lemma vp_le (hβ : maxAbs B ≤ β) (a : Fin n) : |S.vp a| ≤ capXv n β := by
  rw [S.hvp_adj a, capXv_eq]
  have hρ : |S.sd.ρ| ≤ capTheta n β := by rw [abs_of_pos (by linarith [S.sd.one_lt])]; exact S.rho_le hβ
  refine adjR_ratio_le (cU B σ) S.npos S.rho_root_C hρ (roots_le hβ) (fun i j => ?_) S.r a S.k0 S.hadj0
  have h1 := cox_abs_le (relabel_le (σ := σ) hβ) i j
  have h2 : ((1 + β) ^ n : ℤ) ≤ n * (1 + β) ^ n := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast S.npos)
  unfold capTheta
  exact_mod_cast h1.trans h2

lemma vm_le (hβ : maxAbs B ≤ β) (a : Fin n) : |S.vm a| ≤ capXv n β := by
  rw [S.hvm_adj a, abs_mul, capXv_eq]
  have hε : |S.ε| = 1 := by rcases S.hε with h | h <;> simp [h]
  rw [hε, one_mul]
  have hρ : |S.sd.ρ| ≤ capTheta n β := by rw [abs_of_pos (by linarith [S.sd.one_lt])]; exact S.rho_le hβ
  have hcp : (cUi B σ).charpoly = (cU B σ).charpoly := charpoly_coxInv' (relabel σ B)
  refine adjR_ratio_le (cUi B σ) S.npos (by rw [hcp]; exact S.rho_root_C) hρ
    (fun l hl => roots_le hβ l (by rw [← hcp]; exact hl)) (fun i j => ?_) S.r' a S.k1 S.hadj1
  have := coxInv_abs_le (relabel_le (σ := σ) hβ) i j
  unfold capTheta
  exact_mod_cast this

/-- The real inverse of the frame. -/
noncomputable def Li : Matrix (Fin n) (Fin n) ℝ := (toReal S.L)⁻¹

lemma hLLi : toReal S.L * S.Li = 1 := by
  have hdetR : IsUnit (toReal S.L).det := by
    rw [show (toReal S.L).det = ((S.L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact S.hdetL.map (Int.castRingHom ℝ)
  exact mul_nonsing_inv _ hdetR

lemma hLiL : S.Li * toReal S.L = 1 := by
  have hdetR : IsUnit (toReal S.L).det := by
    rw [show (toReal S.L).det = ((S.L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact S.hdetL.map (Int.castRingHom ℝ)
  exact nonsing_inv_mul _ hdetR

lemma hyc : toReal (cU B σ) *ᵥ (S.Li *ᵥ S.sd.yp) = S.sd.ρ • (S.Li *ᵥ S.sd.yp) := by
  have hcoxR : toReal (coxeter S.B0) * toReal S.L = toReal S.L * toReal (cU B σ) := by
    rw [← toReal_mul, ← toReal_mul, S.hcox]
  have hcR : toReal (cU B σ) = S.Li * toReal (coxeter S.B0) * toReal S.L := by
    rw [Matrix.mul_assoc, hcoxR, ← Matrix.mul_assoc, S.hLiL, Matrix.one_mul]
  rw [hcR, mulVec_mulVec, Matrix.mul_assoc (S.Li * toReal (coxeter S.B0)) (toReal S.L) S.Li, S.hLLi,
    Matrix.mul_one, ← mulVec_mulVec, S.sd.yp_eig, mulVec_smul]

lemma ellM_L (b : Fin n) :
    ((S.Li *ᵥ S.sd.yp) ᵥ* toReal (companion (relabel σ B))) b = S.mA b := by
  show ((S.Li *ᵥ S.sd.yp) ᵥ* toReal (companionAt B σ)) b = S.mA b
  have hU : toReal (companionAt B σ) = (toReal S.L)ᵀ * toReal (companion S.B0) * toReal S.L := by
    rw [← S.hgram, toReal_mul, toReal_mul]; rfl
  rw [mA, dotProduct_mulVec, dotProduct_single, mul_one, hU, ← vecMul_vecMul, ← vecMul_vecMul,
    vecMul_transpose, mulVec_mulVec, S.hLLi, one_mulVec]
  rfl

/-- **The bound on `K`** (`K_le` for the user's quiver). -/
lemma K_bound (hβ : maxAbs B ≤ β) (a b : Fin n) : |S.pA a * S.mA b| / |S.E| ≤ Kc n β := by
  set y := S.Li *ᵥ S.sd.yp
  have hs1 : (toReal (cU B σ)).charpoly.rootMultiplicity S.sd.ρ = 1 := by
    rw [toReal, Matrix.charpoly_map, S.hcp]; exact S.sd.simple
  have hLy : toReal S.L *ᵥ y = S.sd.yp := by rw [mulVec_mulVec, S.hLLi, one_mulVec]
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hLy
    exact vec_ne_zero_of_pos S.npos S.sd.yp_pos hLy.symm
  have hvp0 : S.vp ≠ 0 := fun h => by have := S.hk0; rw [h] at this; simp at this
  have hvy : S.vp ⬝ᵥ y = S.κp * S.E := by rw [S.hvpL, hLy]; rfl
  have hK := K_le (B := relabel σ B) (relabel_le hβ) hs1 S.hyc hy0 S.hvT hvp0
    (by rw [hvy]; exact mul_ne_zero S.hκp S.E_ne) a b
  rw [S.ellM_L b, hvy, S.vp_eq a, mul_assoc, abs_mul, abs_mul S.κp,
    mul_div_mul_left _ _ (abs_ne_zero.2 S.hκp)] at hK
  exact hK

lemma abs_pA (a : Fin n) : |S.pA a| = |S.vp a| / |S.κp| := by
  rw [S.vp_eq, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.2 S.hκp)]

lemma abs_mA (a : Fin n) : |S.mA a| = |S.vm a| / |S.κm| := by
  rw [S.vm_eq, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.2 S.hκm)]

lemma sageS_le (hn : 2 ≤ n) : sageS n ≤ 2 ^ ((1 : ℝ) / 6) := by
  unfold sageS
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma one_le_sageS (n : ℕ) : 1 ≤ sageS n := Real.one_le_rpow (by norm_num) (by positivity)

/-- **Coordinates at the auxiliary parameter** (M6, CAP Step 4.3 in square-root form). -/
theorem coord_aux_le (hβ : maxAbs B ≤ β) {u' δ : ℝ} (hu' : 0 < u') (hlo : S.u < S.sd.ρ ^ 2 * u')
    (hhi : u' ≤ S.u) (hδ : capDelta n β ≤ δ) {w' : Mat n} (hw' : IsW (cartan S.B0) w')
    (hht : ∀ v, min δ 2 * Real.sqrt (nuLow n (capB0 n β) * |ellP S.sd ⬝ᵥ S.sd.yp|) ≤
      ev (phiU S.sd u') (w' *ᵥ simple v) / Real.sqrt u') :
    ∀ a x, S.L *ᵥ simple a = w' *ᵥ x → (∑ v, |(x v : ℝ)|) ≤ capHt n β := by
  intro a x hx
  -- sign coherence of the coordinates
  obtain ⟨N, hN, hNw, -⟩ := hw'.exists_inv (isCartanLike_cartan S.hskew0)
  have hxroot : IsRealRoot (cartan S.B0) x := by
    have : x = N *ᵥ (S.L *ᵥ simple a) := by rw [hx, mulVec_mulVec, hNw, one_mulVec]
    rw [this]; exact hN.isRealRoot (S.hL.2.1 a)
  have hsc := realRoot_nonneg_or_nonpos S.B0 S.hskew0 hxroot
  -- the heights
  set ν := nuLow n (capB0 n β) with hνdef
  have hν : 0 < ν := nuLow_pos _ _ S.npos
  set Eabs := |S.E| with hEabs
  have hE : 0 < Eabs := abs_pos.2 S.E_ne
  have hδ0 : 0 < δ := (capDelta_pos n β).trans_le hδ
  set mδ := min δ 2 with hmδdef
  have hmδ : 0 < mδ := lt_min hδ0 (by norm_num)
  set h := mδ * Real.sqrt ν * Real.sqrt Eabs * Real.sqrt u' with hhdef
  have hh : 0 < h := by
    have := Real.sqrt_pos.2 hν; have := Real.sqrt_pos.2 hE; have := Real.sqrt_pos.2 hu'
    positivity
  have hφ : ∀ v, h ≤ ev (phiU S.sd u') (w' *ᵥ simple v) := by
    intro v
    have := hht v
    rw [le_div_iff₀ (Real.sqrt_pos.2 hu'), Real.sqrt_mul hν.le] at this
    calc h = mδ * (Real.sqrt ν * Real.sqrt Eabs) * Real.sqrt u' := by ring
      _ ≤ _ := this
  have hsum := sum_abs_mul_le hh hφ hsc
  have hev : ev (fun v => ev (phiU S.sd u') (w' *ᵥ simple v)) x =
      ev (phiU S.sd u') (S.L *ᵥ simple a) := by
    rw [hx, mulVec_eq_sum_simple w' x, ev_sum_smul, ev]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hev, S.ev_phiU_L] at hsum
  have htri : |S.pA a - u' * S.mA a| ≤ |S.pA a| + u' * |S.mA a| := by
    calc |S.pA a - u' * S.mA a| ≤ |S.pA a| + |u' * S.mA a| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_of_pos hu']
  -- the normalization
  have hκp' : 0 < |S.κp| := abs_pos.2 S.hκp
  have hκm' : 0 < |S.κm| := abs_pos.2 S.hκm
  have hmk1 : |S.mA S.k1| = 1 / |S.κm| := by rw [S.abs_mA, S.hk1]
  have hpk0 : |S.pA S.k0| = 1 / |S.κp| := by rw [S.abs_pA, S.hk0, abs_one]
  have hKa : |S.vp a| ≤ Kc n β * (|S.κp| * |S.κm| * Eabs) := by
    have hK1 := S.K_bound hβ a S.k1
    rw [abs_mul, S.abs_pA, hmk1, div_le_iff₀ hE,
      show |S.vp a| / |S.κp| * (1 / |S.κm|) = |S.vp a| / (|S.κp| * |S.κm|) by field_simp,
      div_le_iff₀ (by positivity)] at hK1
    calc |S.vp a| ≤ Kc n β * Eabs * (|S.κp| * |S.κm|) := hK1
      _ = _ := by ring
  have hKb : |S.vm a| ≤ Kc n β * (|S.κp| * |S.κm| * Eabs) := by
    have hK2 := S.K_bound hβ S.k0 a
    rw [abs_mul, hpk0, S.abs_mA, div_le_iff₀ hE,
      show 1 / |S.κp| * (|S.vm a| / |S.κm|) = |S.vm a| / (|S.κp| * |S.κm|) by field_simp,
      div_le_iff₀ (by positivity)] at hK2
    calc |S.vm a| ≤ Kc n β * Eabs * (|S.κp| * |S.κm|) := hK2
      _ = _ := by ring
  have hρ0 : 0 < S.sd.ρ := by linarith [S.sd.one_lt]
  have hT1 := term_plus_le (pa := S.pA a) (a := |S.vp a|) hκp' hκm' hE hu' S.u_abs (sageS_pos n) hρ0
    hlo (S.abs_pA a) (abs_nonneg _) (S.vp_le hβ a) hKa
  have hT2 := term_minus_le (ma := S.mA a) (b := |S.vm a|) hκp' hκm' hE hu' S.u_abs (one_le_sageS n)
    hhi (S.abs_mA a) (abs_nonneg _) (S.vm_le hβ a) hKb
  set Q := Real.sqrt (capXv n β * Kc n β) with hQdef
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hρs : S.sd.ρ * sageS n ≤ 2 ^ ((1 : ℝ) / 6) * capTheta n β := by
    rw [mul_comm]
    exact mul_le_mul (sageS_le S.two_le) (S.rho_le hβ) hρ0.le (by positivity)
  have hsu : Real.sqrt u' * Real.sqrt u' = u' := Real.mul_self_sqrt hu'.le
  have hsu0 : Real.sqrt u' ≠ 0 := (Real.sqrt_pos.2 hu').ne'
  have hnum : (|S.pA a| + u' * |S.mA a|) / (Real.sqrt u' * Real.sqrt Eabs) ≤
      (2 ^ ((1 : ℝ) / 6) * capTheta n β + 1) * Q := by
    have e2 : u' * |S.mA a| / (Real.sqrt u' * Real.sqrt Eabs) =
        Real.sqrt u' * |S.mA a| / Real.sqrt Eabs := by
      calc u' * |S.mA a| / (Real.sqrt u' * Real.sqrt Eabs) =
          (Real.sqrt u' * Real.sqrt u') * |S.mA a| / (Real.sqrt u' * Real.sqrt Eabs) := by rw [hsu]
        _ = _ := by rw [mul_assoc, mul_div_mul_left _ _ hsu0]
    rw [add_div, e2]
    calc |S.pA a| / (Real.sqrt u' * Real.sqrt Eabs) + Real.sqrt u' * |S.mA a| / Real.sqrt Eabs
        ≤ S.sd.ρ * sageS n * Q + Q := add_le_add hT1 hT2
      _ ≤ 2 ^ ((1 : ℝ) / 6) * capTheta n β * Q + Q := by
          have := mul_le_mul_of_nonneg_right hρs hQ; linarith
      _ = _ := by ring
  have hS : (∑ v, |(x v : ℝ)|) ≤ (|S.pA a| + u' * |S.mA a|) / h := by
    rw [le_div_iff₀ hh]; linarith [hsum, htri]
  have hden : min (capDelta n β) 2 * Real.sqrt ν ≤ mδ * Real.sqrt ν :=
    mul_le_mul_of_nonneg_right (min_le_min hδ le_rfl) (Real.sqrt_nonneg _)
  have hden0 : 0 < min (capDelta n β) 2 * Real.sqrt ν :=
    mul_pos (lt_min (capDelta_pos n β) (by norm_num)) (Real.sqrt_pos.2 hν)
  calc (∑ v, |(x v : ℝ)|) ≤ (|S.pA a| + u' * |S.mA a|) / h := hS
    _ = ((|S.pA a| + u' * |S.mA a|) / (Real.sqrt u' * Real.sqrt Eabs)) / (mδ * Real.sqrt ν) := by
        rw [div_div]; congr 1; rw [hhdef]; ring
    _ ≤ ((2 ^ ((1 : ℝ) / 6) * capTheta n β + 1) * Q) / (min (capDelta n β) 2 * Real.sqrt ν) :=
        div_le_div₀ (mul_nonneg (by have := capTheta_nonneg n β; positivity) hQ) hnum hden0 hden
    _ = capHt n β := rfl

end CapSetup

end QuiverMutation.UserImpl
