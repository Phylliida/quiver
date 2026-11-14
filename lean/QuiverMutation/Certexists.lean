import QuiverMutation.DescentSeed
import QuiverMutation.PerronLimit

/-!
# Lemma `certexists`: certificates exist at sign-passing orders

Let `Γ` (in the order `π`) be a basis whose Euler Gram matrix `G` for `U` is upper unitriangular
with nonpositive off-diagonal entries, and whose quiver `Q_Γ` is connected and wild. In
`Γ`-coordinates `c_U` is the Coxeter matrix `Φ_Γ` of `Q_Γ`. Let `λ` be a left eigenvector of `c_U`
for `ρ` with no zero entry such that `StOk(U, g sgn λ)` holds. Then for `m` large the
`Γ`-coordinates of `c^m e_k` (up to a global sign) are nonzero, sign-coherent, with sign pattern
`g sgn λ`, so `Certify` succeeds: the hypotheses of `theoremA` hold.

The proof uses Lemma `perron`(d) for `Q_Γ`: `ρ^{-m} Φ_Γ^m x → (ℓ⁺(x)/ℓ⁺(y⁺)) y⁺`, and `y⁺ > 0`.
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ}

/-- The sign `±1` of a nonzero real number. -/
noncomputable def sgnZ (x : ℝ) : ℤ := if 0 < x then 1 else -1

lemma sign_facts {v : Vec n} {e : ℤ} (hn : 0 < n) (he : e = 1 ∨ e = -1) (h : ∀ i, 0 < e * v i) :
    v ≠ 0 ∧ (Nonneg v ∨ Nonpos v) ∧ (if Nonneg v then (1 : ℤ) else -1) = e := by
  rcases he with rfl | rfl
  · have hp : ∀ i, 0 < v i := fun i => by simpa using h i
    have hnn : Nonneg v := fun i => (hp i).le
    refine ⟨fun h0 => ?_, Or.inl hnn, by simp [hnn]⟩
    have := hp ⟨0, hn⟩; rw [h0] at this; simp at this
  · have hp : ∀ i, v i < 0 := fun i => by have := h i; linarith
    have hnp : Nonpos v := fun i => (hp i).le
    have hnn : ¬ Nonneg v := fun h' => by have := h' ⟨0, hn⟩; have := hp ⟨0, hn⟩; omega
    refine ⟨fun h0 => ?_, Or.inr hnp, by simp [hnn]⟩
    have := hp ⟨0, hn⟩; rw [h0] at this; simp at this

lemma sgnZ_pm (x : ℝ) : sgnZ x = 1 ∨ sgnZ x = -1 := by unfold sgnZ; split_ifs <;> simp

lemma sgnZ_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : sgnZ (a * b) = sgnZ a * sgnZ b := by
  unfold sgnZ
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · rw [if_pos (mul_pos_of_neg_of_neg h1 h2), if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le)]
    norm_num
  · rw [if_neg (not_lt.2 (mul_nonpos_iff.2 (Or.inr ⟨h1.le, h2.le⟩))), if_neg (not_lt.2 h1.le),
      if_pos h2]; norm_num
  · rw [if_neg (not_lt.2 (mul_nonpos_iff.2 (Or.inl ⟨h1.le, h2.le⟩))), if_pos h1,
      if_neg (not_lt.2 h2.le)]; norm_num
  · rw [if_pos (mul_pos h1 h2), if_pos h1, if_pos h2]; norm_num

lemma toReal_pow' {n : ℕ} (M : Mat n) (k : ℕ) : toReal (M ^ k) = toReal M ^ k :=
  map_pow (RingHom.mapMatrix (Int.castRingHom ℝ)) M k

/-- **Lemma `window`** (case `m → +∞`). For `m ≥ m₀` the `Γ`-coordinates of `c^m e_k` are
strictly sign-coherent, with the sign `s₀ sgn λ(e_k)`, independent of `m`. -/
theorem window_plus {B : Mat n} (σ : Equiv.Perm (Fin n)) {Γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n)) {G : Mat n}
    (hGdef : (colMat (Γ ∘ π))ᵀ * companionAt B σ * colMat (Γ ∘ π) = G)
    (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (hconnQ : IsConnected (quiverOfGram G)) (hwildQ : IsWild (quiverOfGram G))
    (sdQ : SpectralData (quiverOfGram G))
    {lam : Fin n → ℝ}
    (hlam : ∀ x, lam ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sdQ.ρ * (lam ⬝ᵥ x))
    (hnz : ∀ k, lam k ≠ 0) :
    ∃ (m0 : ℕ) (s0 : ℤ), (s0 = 1 ∨ s0 = -1) ∧ ∀ m : ℕ, m0 ≤ m → ∀ k i,
      0 < (s0 * sgnZ (lam k)) * ((colMat (Γ ∘ π))⁻¹ *ᵥ
        (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) i := by
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri (relabel σ B)
  set P := colMat (Γ ∘ π)
  have hQskew : IsSkew (quiverOfGram G) := quiverOfGram_isSkew G
  have hQup : UpperLabelled (quiverOfGram G) := quiverOfGram_upper hG2
  have hcompQ : companion (quiverOfGram G) = G := companion_quiverOfGram hG1
  -- `c_U P = P Φ_Q`
  set cU := reflProd (U + Uᵀ) simple
  have hconj : cU * P = P * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram hU hG1 hGdef
    rwa [coxeter, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    rw [← hGdef, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hU, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pin := P⁻¹
  have hPPi : P * Pin = 1 := mul_nonsing_inv P hdetP
  have hPiP : Pin * P = 1 := nonsing_inv_mul P hdetP
  have hpow : ∀ k : ℕ, Pin * cU ^ k = coxeter (quiverOfGram G) ^ k * Pin := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Pin * cU = coxeter (quiverOfGram G) * Pin := by
        calc Pin * cU = Pin * cU * (P * Pin) := by rw [hPPi, Matrix.mul_one]
          _ = Pin * (cU * P) * Pin := by simp only [Matrix.mul_assoc]
          _ = coxeter (quiverOfGram G) * Pin := by rw [hconj, ← Matrix.mul_assoc Pin P, hPiP, Matrix.one_mul]
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← pow_succ]
  -- the transported functional is `κ ℓ⁺_Q`
  have hR : ∀ (M N : Mat n) (z : Fin n → ℝ), toReal M *ᵥ (toReal N *ᵥ z) = toReal (M * N) *ᵥ z := by
    intro M N z; rw [mulVec_mulVec, toReal_mul]
  set μ : Fin n → ℝ := lam ᵥ* toReal P
  have hμ : ∀ y, μ ⬝ᵥ (toReal (coxeter (quiverOfGram G)) *ᵥ y) = sdQ.ρ * (μ ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, hR, ← hconj, ← hR, hlam]
  obtain ⟨κ, hκ⟩ := left_eig_eq_smul_ellP hQskew hQup sdQ hμ
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    have : μ = 0 := by rw [hκ, zero_smul]
    obtain ⟨k⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sdQ⟩⟩
    have h1 : lam ⬝ᵥ (toReal P *ᵥ (toReal Pin *ᵥ Pi.single k 1)) = lam k := by
      rw [hR, hPPi, toReal_one, one_mulVec]; simp [dotProduct_single]
    rw [dotProduct_mulVec, show lam ᵥ* toReal P = μ from rfl, this, zero_dotProduct] at h1
    exact hnz k h1.symm
  -- limits of the rescaled coordinates
  set x : Fin n → Fin n → ℝ := fun k => toReal Pin *ᵥ Pi.single k 1
  have hellx : ∀ k, ellP sdQ ⬝ᵥ x k = κ⁻¹ * lam k := by
    intro k
    have h1 : μ ⬝ᵥ x k = lam k := by
      simp only [μ, x]; rw [← dotProduct_mulVec, hR, hPPi, toReal_one, one_mulVec]
      simp [dotProduct_single]
    rw [hκ, smul_dotProduct, smul_eq_mul] at h1
    field_simp; linarith
  have hyy := ellP_yp_ne_zero hQskew hQup hconnQ hwildQ sdQ
  set c : Fin n → ℝ := fun k => κ⁻¹ * lam k / (ellP sdQ ⬝ᵥ sdQ.yp)
  have hc0 : ∀ k, c k ≠ 0 := fun k => div_ne_zero (mul_ne_zero (inv_ne_zero hκ0) (hnz k)) hyy
  have hlim : ∀ k, Tendsto (fun m : ℕ => (sdQ.ρ ^ m)⁻¹ • ((toReal (coxeter (quiverOfGram G))) ^ m *ᵥ x k)) atTop
      (𝓝 (c k • sdQ.yp)) := by
    intro k
    have := perron_limit_plus hQskew hQup hconnQ hwildQ sdQ (x k)
    rwa [hellx] at this
  -- eventually every coordinate has the sign of `c k`
  have hev : ∀ᶠ m : ℕ in atTop, ∀ k i,
      0 < c k * ((sdQ.ρ ^ m)⁻¹ • ((toReal (coxeter (quiverOfGram G))) ^ m *ᵥ x k)) i := by
    rw [eventually_all]; intro k; rw [eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp (hlim k)
    have hpos : 0 < c k * (c k • sdQ.yp) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := sdQ.yp_pos i; have := mul_self_pos.2 (hc0 k); nlinarith
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually
      (lt_mem_nhds hpos)
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
  -- the global sign
  set s0 : ℤ := sgnZ (κ⁻¹ / (ellP sdQ ⬝ᵥ sdQ.yp))
  have hcsign : ∀ k, sgnZ (c k) = s0 * sgnZ (lam k) := by
    intro k
    have : c k = (κ⁻¹ / (ellP sdQ ⬝ᵥ sdQ.yp)) * lam k := by simp only [c]; ring
    rw [this, sgnZ_mul (div_ne_zero (inv_ne_zero hκ0) hyy) (hnz k)]
  have hs0 : s0 = 1 ∨ s0 = -1 := by simp only [s0, sgnZ]; split_ifs <;> simp
  refine ⟨m0, s0, hs0, fun m hmm k i => ?_⟩
  have hm := hm0 m hmm
  set r0 : Fin n → Vec n := fun k => Pin *ᵥ (cU ^ m *ᵥ simple k)
  have hr0R : ∀ k, vR (r0 k) = (toReal (coxeter (quiverOfGram G))) ^ m *ᵥ x k := by
    intro k
    simp only [r0, x]
    rw [mulVec_mulVec, hpow, vR_mulVec, toReal_mul, toReal_pow', ← mulVec_mulVec]
    congr 2
    ext i; simp [vR, simple, Pi.single_apply]
  have hρm : 0 < (sdQ.ρ ^ m)⁻¹ := inv_pos.2 (pow_pos (by linarith [sdQ.one_lt]) m)
  have hcox : coxPow (companion_isUnitri (relabel σ B)) (m : ℤ) = cU ^ m := by
    rw [coxPow, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  rw [hcox, ← hcsign]
  have h1 : 0 < c k * ((sdQ.ρ ^ m)⁻¹ * (r0 k i : ℝ)) := by
    have := hm k i; rw [Pi.smul_apply, ← hr0R] at this; simpa [vR] using this
  have h2 : 0 < c k * (r0 k i : ℝ) := by
    have : c k * ((sdQ.ρ ^ m)⁻¹ * (r0 k i : ℝ)) = (sdQ.ρ ^ m)⁻¹ * (c k * r0 k i) := by ring
    rw [this] at h1; exact pos_of_mul_pos_right h1 hρm.le
  show 0 < sgnZ (c k) * r0 k i
  rcases lt_or_gt_of_ne (hc0 k) with hck | hck
  · have hs : sgnZ (c k) = -1 := by simp [sgnZ, not_lt.2 hck.le]
    rw [hs]
    have : (r0 k i : ℝ) < 0 := by nlinarith
    have : r0 k i < 0 := by exact_mod_cast this
    omega
  · have hs : sgnZ (c k) = 1 := by simp [sgnZ, hck]
    rw [hs]
    have : (0 : ℝ) < r0 k i := by nlinarith
    have : 0 < r0 k i := by exact_mod_cast this
    omega

/-- **Lemma `certexists`** (case `λ = λ₊`). -/
theorem certexists_plus {B : Mat n} (σ : Equiv.Perm (Fin n)) {Γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n)) {G : Mat n}
    (hGdef : (colMat (Γ ∘ π))ᵀ * companionAt B σ * colMat (Γ ∘ π) = G)
    (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (hconnQ : IsConnected (quiverOfGram G)) (hwildQ : IsWild (quiverOfGram G))
    (sdQ : SpectralData (quiverOfGram G))
    {lam : Fin n → ℝ}
    (hlam : ∀ x, lam ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sdQ.ρ * (lam ⬝ᵥ x))
    (hnz : ∀ k, lam k ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B σ) (fun k => g * sgnZ (lam k))) :
    ∃ (m : ℤ) (g' : ℤ) (r : Fin n → Vec n), (g' = 1 ∨ g' = -1) ∧
      (∀ k, colMat (Γ ∘ π) *ᵥ r k =
        g' • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) ∧
      (∀ k, r k ≠ 0) ∧ (∀ k, Nonneg (r k) ∨ Nonpos (r k)) ∧
      StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1) := by
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri (relabel σ B)
  set P := colMat (Γ ∘ π)
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    rw [← hGdef, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hU, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  obtain ⟨m0, s0, hs0, hwin⟩ := window_plus σ π hGdef hG1 hG2 hconnQ hwildQ sdQ hlam hnz
  have hn : 0 < n := pos_of_spectralData sdQ
  set r0 : Fin n → Vec n := fun k => P⁻¹ *ᵥ (coxPow hU (m0 : ℤ) *ᵥ simple k)
  have hss : s0 * s0 = 1 := by rcases hs0 with h | h <;> simp [h]
  have hfin : ∀ k i, 0 < (g * sgnZ (lam k)) * (((g * s0) • r0 k) i) := by
    intro k i
    have h1 := hwin m0 le_rfl k i
    have : ((g * sgnZ (lam k)) * ((g * s0) • r0 k) i : ℤ) =
        (g * g) * (s0 * sgnZ (lam k)) * r0 k i := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
    rw [this, hgg, one_mul]
    exact h1
  have hepm : ∀ k, g * sgnZ (lam k) = 1 ∨ g * sgnZ (lam k) = -1 := by
    intro k; rcases hg with rfl | rfl <;> rcases sgnZ_pm (lam k) with h | h <;> simp [h]
  refine ⟨m0, g * s0, fun k => (g * s0) • r0 k, ?_, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · rcases hg with rfl | rfl <;> rcases hs0 with h | h <;> simp [h]
  · rw [mulVec_smul]
    congr 1
    simp only [r0]
    rw [mulVec_mulVec, hPPi, one_mulVec]
    rfl
  · exact (sign_facts hn (hepm k) (hfin k)).1
  · exact (sign_facts hn (hepm k) (hfin k)).2.1
  · have : (fun k => if Nonneg ((g * s0) • r0 k) then (1 : ℤ) else -1) =
        fun k => g * sgnZ (lam k) := funext fun k => (sign_facts hn (hepm k) (hfin k)).2.2
    rw [this]; exact hst

/-- **Lemma `window`** (case `m → -∞`). For `m ≥ m₀` the `Γ`-coordinates of `c^{-m} e_k` are
strictly sign-coherent, with the sign `s₀ sgn λ(e_k)`, independent of `m`. -/
theorem window_minus {B : Mat n} (σ : Equiv.Perm (Fin n)) {Γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n)) {G : Mat n}
    (hGdef : (colMat (Γ ∘ π))ᵀ * companionAt B σ * colMat (Γ ∘ π) = G)
    (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (hconnQ : IsConnected (quiverOfGram G)) (hwildQ : IsWild (quiverOfGram G))
    (sdQ : SpectralData (quiverOfGram G))
    {lam : Fin n → ℝ}
    (hlam : ∀ x, lam ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sdQ.ρ⁻¹ * (lam ⬝ᵥ x))
    (hnz : ∀ k, lam k ≠ 0) :
    ∃ (m0 : ℕ) (s0 : ℤ), (s0 = 1 ∨ s0 = -1) ∧ ∀ m : ℕ, m0 ≤ m → ∀ k i,
      0 < (s0 * sgnZ (lam k)) * ((colMat (Γ ∘ π))⁻¹ *ᵥ
        (coxPow (companion_isUnitri (relabel σ B)) (-(m : ℤ)) *ᵥ simple k)) i := by
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri (relabel σ B)
  set P := colMat (Γ ∘ π)
  have hQskew : IsSkew (quiverOfGram G) := quiverOfGram_isSkew G
  have hQup : UpperLabelled (quiverOfGram G) := quiverOfGram_upper hG2
  have hcompQ : companion (quiverOfGram G) = G := companion_quiverOfGram hG1
  -- `c_U P = P Φ_Q`
  set cU := reflProd (U + Uᵀ) simple
  have hconj : cU * P = P * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram hU hG1 hGdef
    rwa [coxeter, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    rw [← hGdef, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hU, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pin := P⁻¹
  have hPPi : P * Pin = 1 := mul_nonsing_inv P hdetP
  have hPiP : Pin * P = 1 := nonsing_inv_mul P hdetP
  set cUi := coxInv (U + Uᵀ)
  set ΨQ := coxPow (companion_isUnitri (quiverOfGram G)) (-1)
  have hcUcUi : cU * cUi = 1 := reflProd_mul_coxInv (isCartanLike_symm_of_unitri hU)
  have hcUicU : cUi * cU = 1 := coxInv_mul_reflProd (isCartanLike_symm_of_unitri hU)
  have hΦΨ : coxeter (quiverOfGram G) * ΨQ = 1 := by
    rw [← coxPow_one_eq hQskew hQup]; exact (coxPow_inv _ 1).2
  have hconj' : cUi * P = P * ΨQ := by
    calc cUi * P = cUi * P * (coxeter (quiverOfGram G) * ΨQ) := by rw [hΦΨ, Matrix.mul_one]
      _ = cUi * (P * coxeter (quiverOfGram G)) * ΨQ := by simp only [Matrix.mul_assoc]
      _ = P * ΨQ := by rw [← hconj, ← Matrix.mul_assoc cUi cU P, hcUicU, Matrix.one_mul]
  have hpow : ∀ k : ℕ, Pin * cUi ^ k = ΨQ ^ k * Pin := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Pin * cUi = ΨQ * Pin := by
        calc Pin * cUi = Pin * cUi * (P * Pin) := by rw [hPPi, Matrix.mul_one]
          _ = Pin * (cUi * P) * Pin := by simp only [Matrix.mul_assoc]
          _ = ΨQ * Pin := by rw [hconj', ← Matrix.mul_assoc Pin P, hPiP, Matrix.one_mul]
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← pow_succ]
  -- the transported functional is `κ ℓ⁺_Q`
  have hR : ∀ (M N : Mat n) (z : Fin n → ℝ), toReal M *ᵥ (toReal N *ᵥ z) = toReal (M * N) *ᵥ z := by
    intro M N z; rw [mulVec_mulVec, toReal_mul]
  set μ : Fin n → ℝ := lam ᵥ* toReal P
  have hμ : ∀ y, μ ⬝ᵥ (toReal (coxeter (quiverOfGram G)) *ᵥ y) = sdQ.ρ⁻¹ * (μ ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, hR, ← hconj, ← hR, hlam]
  obtain ⟨κ, hκ⟩ := left_eig_eq_smul_ellM hQskew hQup sdQ hμ
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    have : μ = 0 := by rw [hκ, zero_smul]
    obtain ⟨k⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sdQ⟩⟩
    have h1 : lam ⬝ᵥ (toReal P *ᵥ (toReal Pin *ᵥ Pi.single k 1)) = lam k := by
      rw [hR, hPPi, toReal_one, one_mulVec]; simp [dotProduct_single]
    rw [dotProduct_mulVec, show lam ᵥ* toReal P = μ from rfl, this, zero_dotProduct] at h1
    exact hnz k h1.symm
  -- limits of the rescaled coordinates
  set x : Fin n → Fin n → ℝ := fun k => toReal Pin *ᵥ Pi.single k 1
  have hellx : ∀ k, ellM sdQ ⬝ᵥ x k = κ⁻¹ * lam k := by
    intro k
    have h1 : μ ⬝ᵥ x k = lam k := by
      simp only [μ, x]; rw [← dotProduct_mulVec, hR, hPPi, toReal_one, one_mulVec]
      simp [dotProduct_single]
    rw [hκ, smul_dotProduct, smul_eq_mul] at h1
    field_simp; linarith
  have hyy := ellM_ym_ne_zero hQskew hQup hconnQ hwildQ sdQ
  set c : Fin n → ℝ := fun k => κ⁻¹ * lam k / (ellM sdQ ⬝ᵥ sdQ.ym)
  have hc0 : ∀ k, c k ≠ 0 := fun k => div_ne_zero (mul_ne_zero (inv_ne_zero hκ0) (hnz k)) hyy
  have hlim : ∀ k, Tendsto (fun m : ℕ => (sdQ.ρ ^ m)⁻¹ • ((coxInvR (quiverOfGram G)) ^ m *ᵥ x k)) atTop
      (𝓝 (c k • sdQ.ym)) := by
    intro k
    have := perron_limit_minus hQskew hQup hconnQ hwildQ sdQ (x k)
    rwa [hellx] at this
  -- eventually every coordinate has the sign of `c k`
  have hev : ∀ᶠ m : ℕ in atTop, ∀ k i,
      0 < c k * ((sdQ.ρ ^ m)⁻¹ • ((coxInvR (quiverOfGram G)) ^ m *ᵥ x k)) i := by
    rw [eventually_all]; intro k; rw [eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp (hlim k)
    have hpos : 0 < c k * (c k • sdQ.ym) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := sdQ.ym_pos i; have := mul_self_pos.2 (hc0 k); nlinarith
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually
      (lt_mem_nhds hpos)
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 hev
  -- the global sign
  set s0 : ℤ := sgnZ (κ⁻¹ / (ellM sdQ ⬝ᵥ sdQ.ym))
  have hcsign : ∀ k, sgnZ (c k) = s0 * sgnZ (lam k) := by
    intro k
    have : c k = (κ⁻¹ / (ellM sdQ ⬝ᵥ sdQ.ym)) * lam k := by simp only [c]; ring
    rw [this, sgnZ_mul (div_ne_zero (inv_ne_zero hκ0) hyy) (hnz k)]
  have hs0 : s0 = 1 ∨ s0 = -1 := by simp only [s0, sgnZ]; split_ifs <;> simp
  refine ⟨m0, s0, hs0, fun m hmm k i => ?_⟩
  have hm := hm0 m hmm
  set r0 : Fin n → Vec n := fun k => Pin *ᵥ (cUi ^ m *ᵥ simple k)
  have hr0R : ∀ k, vR (r0 k) = (coxInvR (quiverOfGram G)) ^ m *ᵥ x k := by
    intro k
    simp only [r0, x]
    rw [mulVec_mulVec, hpow, vR_mulVec, toReal_mul, toReal_pow', ← mulVec_mulVec]
    rw [show toReal ΨQ = coxInvR (quiverOfGram G) from rfl]
    congr 2
    ext i; simp [vR, simple, Pi.single_apply]
  have hρm : 0 < (sdQ.ρ ^ m)⁻¹ := inv_pos.2 (pow_pos (by linarith [sdQ.one_lt]) m)
  have hcox : coxPow (companion_isUnitri (relabel σ B)) (-(m : ℤ)) = cUi ^ m := by
    rw [coxPow, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl
  rw [hcox, ← hcsign]
  have h1 : 0 < c k * ((sdQ.ρ ^ m)⁻¹ * (r0 k i : ℝ)) := by
    have := hm k i; rw [Pi.smul_apply, ← hr0R] at this; simpa [vR] using this
  have h2 : 0 < c k * (r0 k i : ℝ) := by
    have : c k * ((sdQ.ρ ^ m)⁻¹ * (r0 k i : ℝ)) = (sdQ.ρ ^ m)⁻¹ * (c k * r0 k i) := by ring
    rw [this] at h1; exact pos_of_mul_pos_right h1 hρm.le
  show 0 < sgnZ (c k) * r0 k i
  rcases lt_or_gt_of_ne (hc0 k) with hck | hck
  · have hs : sgnZ (c k) = -1 := by simp [sgnZ, not_lt.2 hck.le]
    rw [hs]
    have : (r0 k i : ℝ) < 0 := by nlinarith
    have : r0 k i < 0 := by exact_mod_cast this
    omega
  · have hs : sgnZ (c k) = 1 := by simp [sgnZ, hck]
    rw [hs]
    have : (0 : ℝ) < r0 k i := by nlinarith
    have : 0 < r0 k i := by exact_mod_cast this
    omega

/-- **Lemma `certexists`** (case `λ = λ₋`, with `m → -∞`). -/
theorem certexists_minus {B : Mat n} (σ : Equiv.Perm (Fin n)) {Γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n)) {G : Mat n}
    (hGdef : (colMat (Γ ∘ π))ᵀ * companionAt B σ * colMat (Γ ∘ π) = G)
    (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (hconnQ : IsConnected (quiverOfGram G)) (hwildQ : IsWild (quiverOfGram G))
    (sdQ : SpectralData (quiverOfGram G))
    {lam : Fin n → ℝ}
    (hlam : ∀ x, lam ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sdQ.ρ⁻¹ * (lam ⬝ᵥ x))
    (hnz : ∀ k, lam k ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B σ) (fun k => g * sgnZ (lam k))) :
    ∃ (m : ℤ) (g' : ℤ) (r : Fin n → Vec n), (g' = 1 ∨ g' = -1) ∧
      (∀ k, colMat (Γ ∘ π) *ᵥ r k =
        g' • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) ∧
      (∀ k, r k ≠ 0) ∧ (∀ k, Nonneg (r k) ∨ Nonpos (r k)) ∧
      StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1) := by
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri (relabel σ B)
  set P := colMat (Γ ∘ π)
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    rw [← hGdef, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hU, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  obtain ⟨m0, s0, hs0, hwin⟩ := window_minus σ π hGdef hG1 hG2 hconnQ hwildQ sdQ hlam hnz
  have hn : 0 < n := pos_of_spectralData sdQ
  set r0 : Fin n → Vec n := fun k => P⁻¹ *ᵥ (coxPow hU (-(m0 : ℤ)) *ᵥ simple k)
  have hfin : ∀ k i, 0 < (g * sgnZ (lam k)) * (((g * s0) • r0 k) i) := by
    intro k i
    have h1 := hwin m0 le_rfl k i
    have : ((g * sgnZ (lam k)) * ((g * s0) • r0 k) i : ℤ) =
        (g * g) * (s0 * sgnZ (lam k)) * r0 k i := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
    rw [this, hgg, one_mul]
    exact h1
  have hepm : ∀ k, g * sgnZ (lam k) = 1 ∨ g * sgnZ (lam k) = -1 := by
    intro k; rcases hg with rfl | rfl <;> rcases sgnZ_pm (lam k) with h | h <;> simp [h]
  refine ⟨-(m0 : ℤ), g * s0, fun k => (g * s0) • r0 k, ?_, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · rcases hg with rfl | rfl <;> rcases hs0 with h | h <;> simp [h]
  · rw [mulVec_smul]
    congr 1
    simp only [r0]
    rw [mulVec_mulVec, hPPi, one_mulVec]
    rfl
  · exact (sign_facts hn (hepm k) (hfin k)).1
  · exact (sign_facts hn (hepm k) (hfin k)).2.1
  · have : (fun k => if Nonneg ((g * s0) • r0 k) then (1 : ℤ) else -1) =
        fun k => g * sgnZ (lam k) := funext fun k => (sign_facts hn (hepm k) (hfin k)).2.2
    rw [this]; exact hst

end QuiverMutation
