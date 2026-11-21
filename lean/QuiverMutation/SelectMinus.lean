import QuiverMutation.SelectExists
import QuiverMutation.SignStable
import QuiverMutation.AxisFactsProof
import QuiverMutation.PerronCT

/-!
# Theorem `select`, the `λ₋` side (writeup `sec:select`)

The `λ₋` test uses `λ₋ = κ ℓ⁻ ∘ L`, a left eigenvector of `c_U` for `ρ⁻¹`. Everything mirrors the
`λ₊` side with `Φ` replaced by `Φ⁻¹` and `p` by `q = -ℓ⁻`:

* passing implies one-signed (`select_pass_minus_cls`): the frame is translated by a deep power
  `Φ^{-m}` (Perron limit, backward), so that the dual basis is `g'Φ^m` of the `d`-vectors of a seed;
  these are a transjective class `[τ^a P_i]` with `a ≥ 0` or have `q < 0` (`qF_dvec_neg_or`,
  replacing Lemma D and `PerronCT.perron_regular_ct`), the first case is excluded by depth
  (`exists_tclass_depth`), and `z_a = κ ρ⁻¹ q(d_a)`;
* some order passes (`select_exists_minus_cls`): the seed order of a `q`-sign-stable seed
  (`signstable_of_tauShift`, re-rooting by source rounds, Lemma `tau-shift`);
* the Perron vectors for `ρ⁻¹` form a line (`perron_line_minus`): `(U + ρ⁻¹Uᵀ) z = 0` says
  `c_U z = ρ z`;
* uniqueness (`select_unique_minus_cls`) and the Perron rule (`perronNO_minus_cls`).

No derived or cluster category is used (axiom-removal milestone M-A6); the versions with a derived
model `D` and a cluster model `C` keep their statements and call the class-level ones.
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ}

/-- The translated frame `±Φ^k L e_a` of transport data `L`, for any `k ∈ ℤ`. -/
theorem frame_zpow {B0 U L : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hU : IsUnitri U)
    (hgramL : Lᵀ * companion B0 * L = U) (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a))
    (k : ℤ) {g : ℤ} (hg : g = 1 ∨ g = -1) :
    (∀ a, IsRealRoot (cartan B0) (g • (coxPow (companion_isUnitri B0) k *ᵥ (L *ᵥ simple a)))) ∧
    (∀ a b, bil (cartan B0) (g • (coxPow (companion_isUnitri B0) k *ᵥ (L *ᵥ simple a)))
      (g • (coxPow (companion_isUnitri B0) k *ᵥ (L *ᵥ simple b))) = U a b + U b a) ∧
    reflProd (cartan B0) (fun a => g • (coxPow (companion_isUnitri B0) k *ᵥ (L *ᵥ simple a))) =
      coxeter B0 := by
  have hS := isCartanLike_cartan hskew
  have hW : IsW (cartan B0) (coxPow (companion_isUnitri B0) k) := by
    have := isW_coxPow (companion_isUnitri B0) k
    rwa [← cartan_eq_companion_add hskew hup] at this
  have hiso : Lᵀ * cartan B0 * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgramL]
    congr 1; rw [← hgramL]; simp [transpose_mul, Matrix.mul_assoc]
  refine ⟨fun a => smul_pm_isRealRoot hS hg (hW.isRealRoot (hroots a)), fun a b => ?_, ?_⟩
  · have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
    rw [bil_smul_smul, hgg, one_mul, hW.bil_mulVec hS, bil_mulVec_mulVec, hiso]
    simp [bil, simple, mulVec, dotProduct, Pi.single_apply, add_apply, transpose_apply]
  · rw [reflProd_smul_pm _ _ hg]
    -- `Φ L = L c_U`
    have hcoxL : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
      have := coxeter_conj_of_gram (companion_isUnitri B0) hU hgramL
      show reflProd (cartan B0) simple * _ = _
      rwa [cartan_eq_companion_add hskew hup]
    have hdetL := det_isUnit_of_gram (companion_isUnitri B0) hU hgramL
    have hΨΨi : coxPow (companion_isUnitri B0) k * coxPow (companion_isUnitri B0) (-k) = 1 := by
      rw [coxPow_mul_coxPow, add_neg_cancel]; simp [coxPow]
    have hc : coxeter B0 * coxPow (companion_isUnitri B0) k =
        coxPow (companion_isUnitri B0) k * coxeter B0 := by
      rw [← coxPow_one_eq hskew hup, coxPow_mul_coxPow, coxPow_mul_coxPow, add_comm]
    set P := coxPow (companion_isUnitri B0) k * L with hPdef
    set Pinv := L⁻¹ * coxPow (companion_isUnitri B0) (-k)
    have hPP : P * Pinv = 1 := by
      simp only [P, Pinv, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc L, mul_nonsing_inv L hdetL, Matrix.one_mul, hΨΨi]
    have hMiso : (coxPow (companion_isUnitri B0) k)ᵀ * cartan B0 *
        coxPow (companion_isUnitri B0) k = cartan B0 := by
      ext i j
      have := hW.bil_mulVec hS (simple i) (simple j)
      rw [bil_mulVec_mulVec] at this
      simpa [bil, simple, mulVec, dotProduct, Pi.single_apply] using this
    have hPiso : Pᵀ * cartan B0 * P = U + Uᵀ := by
      simp only [P, transpose_mul]
      calc Lᵀ * (coxPow (companion_isUnitri B0) k)ᵀ * cartan B0 *
            (coxPow (companion_isUnitri B0) k * L)
          = Lᵀ * ((coxPow (companion_isUnitri B0) k)ᵀ * cartan B0 *
              coxPow (companion_isUnitri B0) k) * L := by
            simp only [Matrix.mul_assoc]
        _ = U + Uᵀ := by rw [hMiso, hiso]
    have hcol : (fun a => coxPow (companion_isUnitri B0) k *ᵥ (L *ᵥ simple a)) =
        fun a => P *ᵥ simple a := by
      funext a; simp only [P, mulVec_mulVec]
    rw [hcol, reflProd_gram hPiso hPP]
    -- `P c_U = Φ P`
    have hPc : P * reflProd (U + Uᵀ) simple = coxeter B0 * P := by
      rw [hPdef, Matrix.mul_assoc, ← hcoxL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]
    rw [hPc, Matrix.mul_assoc, hPP, Matrix.mul_one]

/-- **The Perron vectors for `ρ⁻¹` at an order form a line.** If the order `o` has a transport from
`B⁰`, `(U + ρ⁻¹ Uᵀ) z = 0` says `c_U z = ρ z`, `c_U` is conjugate to `Φ` by `L`, and `ρ` is a simple
root of the Coxeter polynomial. -/
theorem perron_line_minus {B0 B' : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) {o : Equiv.Perm (Fin n)} {L : Mat n}
    (hL : IsTransport B0 (companionAt B' o) L) {y y' : Fin n → ℝ}
    (hy : IsPerronVec B' o sd.ρ⁻¹ y) (hy' : IsPerronVec B' o sd.ρ⁻¹ y') (hy'0 : y' ≠ 0) :
    ∃ c : ℝ, y = c • y' := by
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  set c := reflProd (U + Uᵀ) simple
  -- `ρ` is a simple root of the characteristic polynomial of `c_U`
  have hcox : coxeter B0 * L = L * c := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hU hL.1
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have hsimple : (toReal c).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [show toReal c = c.map (Int.castRingHom ℝ) from rfl, charpoly_map,
      ← charpoly_eq_of_conj (det_isUnit_of_gram (companion_isUnitri _) hU hL.1) hcox]
    exact sd.simple
  have hUc : toReal U * toReal c = -(toReal U)ᵀ := by
    rw [← toReal_mul, mul_reflProd_simple hU, toReal_neg, toReal_transpose]
  -- `U` is invertible
  have hdet : IsUnit (toReal U).det := by
    rw [show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm,
      det_eq_one_of_unitri hU]; simp
  have hinj : ∀ v w : Fin n → ℝ, toReal U *ᵥ v = toReal U *ᵥ w → v = w := by
    intro v w h
    have := congrArg (fun x => (toReal U)⁻¹ *ᵥ x) h
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] using this
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  -- `(U + ρ⁻¹ Uᵀ) z = 0` gives `c_U z = ρ z`
  have heig : ∀ w : Fin n → ℝ, IsPerronVec B' o sd.ρ⁻¹ w →
      toReal c *ᵥ (fun a => w (o a)) = sd.ρ • (fun a => w (o a)) := by
    intro w hw
    apply hinj
    have h := perronVec_pos hw
    rw [add_mulVec, smul_mulVec, add_eq_zero_iff_eq_neg] at h
    rw [mulVec_mulVec, hUc, neg_mulVec, mulVec_smul, h, smul_neg, smul_smul,
      mul_inv_cancel₀ hρ0, one_smul]
  have hne : (fun a => y' (o a)) ≠ 0 := by
    intro h0; apply hy'0; funext x; simpa using congrFun h0 (o.symm x)
  obtain ⟨t, ht⟩ := eq_smul_of_eigvec hsimple (heig y' hy') hne (heig y hy)
  refine ⟨t, ?_⟩
  funext x
  simpa using congrFun ht (o.symm x)

section Cls

variable {B0 : Mat n}

/-- For large `k`, `Φ^{-k} w` has the sign of `q(w)` (Perron limit, backward). -/
lemma eventual_sign_minus_cls (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) (w : Fin n → Vec n)
    (hqne : ∀ a, ev (qF sd) (w a) ≠ 0) : ∃ K : ℕ, ∀ k, K ≤ k → ∀ a,
      (Nonneg (coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) ↔ 0 < ev (qF sd) (w a)) := by
  have hym := ellM_ym_eq hskew hup sd
  have hyp := ellP_yp_pos_comb hskew hup hconn hwild sd
  have hymneg : ellM sd ⬝ᵥ sd.ym < 0 := by rw [hym]; nlinarith [sd.one_lt]
  set dd : Fin n → ℝ := fun a => ellM sd ⬝ᵥ vR (w a) / ellM sd ⬝ᵥ sd.ym
  have hd : ∀ a, dd a = ev (qF sd) (w a) / (-(ellM sd ⬝ᵥ sd.ym)) := by
    intro a
    simp only [dd, ev_eq_dotProduct, qF, neg_dotProduct]
    rw [div_neg, neg_div, neg_neg]
  have hdpos : ∀ a, 0 < dd a * ev (qF sd) (w a) := by
    intro a; rw [hd]
    have := mul_self_pos.2 (hqne a)
    rw [div_mul_eq_mul_div]
    exact div_pos (by nlinarith) (by linarith)
  have hev : ∀ᶠ k : ℕ in atTop, ∀ a i,
      0 < ev (qF sd) (w a) * ((sd.ρ ^ k)⁻¹ • ((coxInvR B0) ^ k *ᵥ vR (w a))) i := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro i
    have hti := ((continuous_apply i).tendsto _).comp
      (perron_limit_minus hskew hup hconn hwild sd (vR (w a)))
    have hpos : 0 < ev (qF sd) (w a) * (dd a • sd.ym) i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := sd.ym_pos i
      have := hdpos a
      nlinarith
    exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually
      (lt_mem_nhds hpos)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨K, fun k hk a => ?_⟩
  have hR : vR (coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) =
      (coxInvR B0) ^ k *ᵥ vR (w a) := by
    rw [vR_mulVec]
    congr 1
    rw [coxInvR, ← DerivedModel.toReal_pow]
    congr 1
    simp only [coxPow]
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_one, ← inv_pow, Units.val_pow_eq_pow_val]
  have hρk : 0 < (sd.ρ ^ k)⁻¹ := inv_pos.2 (pow_pos (by linarith [sd.one_lt]) k)
  have hcoord : ∀ i, 0 < ev (qF sd) (w a) *
      ((coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) i : ℝ) := by
    intro i
    have h1 := hK k hk a i
    rw [← hR] at h1
    simp only [Pi.smul_apply, smul_eq_mul, vR] at h1
    have : ev (qF sd) (w a) * ((sd.ρ ^ k)⁻¹ *
        ((coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) i : ℝ)) =
        (sd.ρ ^ k)⁻¹ * (ev (qF sd) (w a) *
          ((coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) i : ℝ)) := by ring
    rw [this] at h1
    exact pos_of_mul_pos_right h1 hρk.le
  constructor
  · intro hnn
    by_contra hle; push Not at hle
    have := hcoord i0
    have h0 : (0 : ℝ) ≤ ((coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) i0 : ℝ) := by
      exact_mod_cast hnn i0
    rcases eq_or_lt_of_le hle with h | h
    · exact hqne a h
    · nlinarith
  · intro hpos i
    have := hcoord i
    have : (0 : ℝ) < ((coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) i : ℝ) :=
      pos_of_mul_pos_right this hpos.le
    exact_mod_cast this.le

/-- **Theorem `select`**, `λ₋` side, passing implies one-signed (class level; no derived or
cluster category). If the class of `o` passes the `λ₋` test with sign `g` (`λ₋ = κ ℓ⁻ ∘ L` has no
zero entry and `StOk(U, g·sgn λ₋)`), then its Perron vector `z` (`χ_U(z, -) = λ₋`) satisfies
`g z_a > 0` for all `a`. For a deep `m`, the frame `g'Φ^{-m} L e_a` is the family of `c`-vectors of
a seed `ks` (`seed_of_frame`), so the dual basis `d` of the frame is `g'Φ^m` of the `d`-vectors of
`ks`. These are `[τ^a P_i]` with `a ≥ 0` or have `q < 0` (`qF_dvec_neg_or`, which replaces Lemma D
and `PerronCT.perron_regular_ct`), and the first case is excluded by depth
(`exists_tclass_depth`). Then `z_a = κ ρ⁻¹ q(d_a)`. Theorem M is not used. -/
theorem select_pass_minus_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (hF : AxisFacts sd)
    (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lm : Fin n → ℝ}
    (hlm : ∀ v : Fin n → ℝ, lm ⬝ᵥ v = κ * (ellM sd ⬝ᵥ (toReal L *ᵥ v)))
    (hne : ∀ a, lm a ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B' o) (fun a => g * (if 0 < lm a then 1 else -1)))
    {z : Fin n → ℝ} (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lm ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a := by
  have hT : TclassSep B0 := tclassSep hskew hup hconn hwild
  obtain ⟨hgramL, hrootsL, -⟩ := hL
  set U := companionAt B' o with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  set U0 := companion B0 with hU0def
  set w : Fin n → Vec n := fun a => L *ᵥ simple a with hw
  have hdetL := det_isUnit_of_gram (companion_isUnitri B0) hU hgramL
  -- (1) `λ₋(e_a) = -κ q(w_a)`
  have hlmw : ∀ a, lm a = -κ * ev (qF sd) (w a) := by
    intro a
    have h := hlm (Pi.single a 1)
    have e1 : lm ⬝ᵥ Pi.single a 1 = lm a := by simp
    have e2 : (Pi.single a (1 : ℝ) : Fin n → ℝ) = vR (simple a) := by
      ext i; simp [vR, simple, Pi.single_apply]
    rw [e1, e2, toReal_mulVec, ← ev_eq_dotProduct] at h
    rw [h]; simp only [qF, ev_neg_fun]; ring
  have hqne : ∀ a, ev (qF sd) (w a) ≠ 0 := fun a h => hne a (by rw [hlmw, h, mul_zero])
  -- (2) the dual basis of the frame
  set Dm : Mat n := ((U0 * L)ᵀ)⁻¹
  set d : Fin n → Vec n := fun a => Dm *ᵥ simple a with hd
  have hdetX : IsUnit (U0 * L).det := by
    rw [det_mul, det_eq_one_of_unitri (companion_isUnitri B0), one_mul]; exact hdetL
  have hentry : ∀ (P Q R : Mat n) (a b : Fin n),
      bil Q (P *ᵥ simple a) (R *ᵥ simple b) = (Pᵀ * Q * R) a b := by
    intro P Q R a b
    simp only [bil, simple, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hDU : Dmᵀ * U0 * L = 1 := by
    simp only [Dm, transpose_nonsing_inv, transpose_transpose]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdetX]
  have hdual : ∀ a b, bil U0 (d a) (w b) = if a = b then 1 else 0 := by
    intro a b; rw [hentry, hDU, one_apply]
  have hduniq : ∀ x y : Vec n, (∀ b, bil U0 x (w b) = bil U0 y (w b)) → x = y := by
    intro x y h
    have hX : (U0 * L)ᵀ *ᵥ x = (U0 * L)ᵀ *ᵥ y := by
      ext b
      have h1 := h b
      have e : ∀ v : Vec n, bil U0 v (w b) = ((U0 * L)ᵀ *ᵥ v) b := by
        intro v
        simp only [bil, w, mulVec_mulVec]
        simp only [mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, e] at h1; exact h1
    have hT : IsUnit ((U0 * L)ᵀ).det := by rw [det_transpose]; exact hdetX
    have := congrArg (fun v => ((U0 * L)ᵀ)⁻¹ *ᵥ v) hX
    simp only at this
    rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hT, one_mulVec, one_mulVec] at this
  -- (3) a deep power of `Φ⁻¹`
  obtain ⟨m, hmsign, hmdepth⟩ : ∃ m : ℕ,
      (∀ a, (Nonneg (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) ↔
        0 < ev (qF sd) (w a))) ∧
      ∀ a (y : ℤ × Fin n), (m : ℤ) ≤ y.1 → d a ≠ tclass B0 y.1 y.2 ∧ d a ≠ -tclass B0 y.1 y.2 := by
    -- signs, from the Perron limit (backward)
    obtain ⟨K, hK⟩ := eventual_sign_minus_cls hskew hup hconn hwild sd i0 w hqne
    -- depth, from the injectivity of `tclass` (`TclassSep`)
    obtain ⟨M, hM⟩ := exists_tclass_depth hskew hup hT d
    refine ⟨max K M, hK _ (le_max_left _ _), fun a y hy => hM a y (Or.inr ?_)⟩
    have : M ≤ max K M := le_max_right _ _
    omega
  -- (4) the frame `g' Φ^{-m} w` is the family of `c`-vectors of a seed
  set sκ : ℤ := if 0 < κ then 1 else -1 with hsκ
  set g' : ℤ := -(g * sκ) with hg'def
  have hg' : g' = 1 ∨ g' = -1 := by
    rcases hg with rfl | rfl <;> by_cases h : 0 < κ <;> simp [hg'def, hsκ, h]
  obtain ⟨hVroots, hVgram, hVcox⟩ := frame_zpow hskew hup hU hgramL hrootsL (-(m : ℤ)) hg'
  set V : Fin n → Vec n :=
    fun a => g' • (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ (L *ᵥ simple a)) with hV
  have hVsign : ∀ a, (if Nonneg (V a) then (1 : ℤ) else -1) =
      g * (if 0 < lm a then 1 else -1) := by
    intro a
    have hroot : IsRealRoot (cartan B0) (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) := by
      have hW := isW_coxPow (companion_isUnitri B0) (-(m : ℤ))
      rw [← cartan_eq_companion_add hskew hup] at hW
      exact hW.isRealRoot (hrootsL a)
    have hnz := realRoot_ne_zero hskew hroot
    have hsc := realRoot_nonneg_or_nonpos B0 hskew hroot
    have hnotboth : ¬ (Nonneg (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) ∧
        Nonpos (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a)) :=
      fun ⟨h1, h2⟩ => hnz (funext fun i => le_antisymm (h2 i) (h1 i))
    have hVa : V a = g' • (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) := rfl
    have hnegNN : ∀ x : Vec n, Nonneg (-x) ↔ Nonpos x := fun x =>
      ⟨fun h i => by have := h i; simp at this; linarith,
       fun h i => by have := h i; simp; linarith⟩
    rw [hlmw a]
    rcases lt_or_gt_of_ne (hqne a) with hl | hl
    · have hN : ¬ Nonneg (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) :=
        fun h => absurd ((hmsign a).1 h) (not_lt.2 hl.le)
      have hP : Nonpos (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) := hsc.resolve_left hN
      rcases lt_or_gt_of_ne hκ with hk | hk
      · have hg'e : g' = g := by simp [hg'def, hsκ, not_lt_of_gt hk]
        have : ¬ 0 < -κ * ev (qF sd) (w a) :=
          not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) hl.le)
        rw [if_neg this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [one_smul]; rw [if_neg hN]; norm_num
        · simp only [neg_smul, one_smul]; rw [if_pos ((hnegNN _).2 hP)]; norm_num
      · have hg'e : g' = -g := by simp [hg'def, hsκ, hk]
        have : 0 < -κ * ev (qF sd) (w a) := mul_pos_of_neg_of_neg (by linarith) hl
        rw [if_pos this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [neg_smul, one_smul]; rw [if_pos ((hnegNN _).2 hP)]; norm_num
        · simp only [neg_neg, one_smul]; rw [if_neg hN]; norm_num
    · have hNN : Nonneg (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) := (hmsign a).2 hl
      have hNP : ¬ Nonpos (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ w a) :=
        fun h => hnotboth ⟨hNN, h⟩
      rcases lt_or_gt_of_ne hκ with hk | hk
      · have hg'e : g' = g := by simp [hg'def, hsκ, not_lt_of_gt hk]
        have : 0 < -κ * ev (qF sd) (w a) := mul_pos (by linarith) hl
        rw [if_pos this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [one_smul]; rw [if_pos hNN]; norm_num
        · simp only [neg_smul, one_smul]; rw [if_neg (fun h => hNP ((hnegNN _).1 h))]; norm_num
      · have hg'e : g' = -g := by simp [hg'def, hsκ, hk]
        have : ¬ 0 < -κ * ev (qF sd) (w a) :=
          not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
        rw [if_neg this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [neg_smul, one_smul]; rw [if_neg (fun h => hNP ((hnegNN _).1 h))]; norm_num
        · simp only [neg_neg, one_smul]; rw [if_pos hNN]; norm_num
  have hstV : StOk U (fun a => if Nonneg (V a) then 1 else -1) := by
    intro a b hab; dsimp only; rw [hVsign a, hVsign b]; exact hst a b hab
  obtain ⟨ks, ℓ, hℓ⟩ := seed_of_frame hskew hup hU V hVroots hVgram hVcox hstV
  -- (5) the dual basis of the frame, from the dual basis of the seed
  have hpres : ∀ x y : Vec n, bil U0 (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ x)
      (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ y) = bil U0 x y := by
    intro x y
    rw [bil_mulVec_mulVec, coxPow_preserves]
  have hΨ : coxPow (companion_isUnitri B0) (-(m : ℤ)) * coxPow (companion_isUnitri B0) (m : ℤ) =
      1 := by
    rw [coxPow_mul_coxPow, neg_add_cancel]; simp [coxPow]
  have hgg : g' * g' = 1 := by rcases hg' with h | h <;> rw [h] <;> norm_num
  have hdseed : ∀ a, d a = g' • (coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ks (ℓ a)) := by
    intro a
    apply hduniq
    intro b
    have h1 : bil U0 (g' • (coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ks (ℓ a))) (w b) =
        bil U0 (dvec B0 ks (ℓ a)) (V b) := by
      rw [bil_zsmul_left, ← hpres, mulVec_mulVec, hΨ, one_mulVec]
      show _ = bil U0 (dvec B0 ks (ℓ a))
        (g' • (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ (L *ᵥ simple b)))
      rw [bil_zsmul_right]
    have h2 : bil U0 (dvec B0 ks (ℓ a)) ((seedOf B0 ks).cvec (ℓ b)) = if a = b then 1 else 0 := by
      have hspec := congrFun (congrFun (dualBasis_spec hskew hup ks) (ℓ a)) (ℓ b)
      have e : bil U0 (dvec B0 ks (ℓ a)) ((seedOf B0 ks).cvec (ℓ b)) =
          ((dualBasis B0 ks)ᵀ * U0 * (seedOf B0 ks).C) (ℓ a) (ℓ b) := by
        rw [show dvec B0 ks (ℓ a) = dualBasis B0 ks *ᵥ simple (ℓ a) from
            col_eq_mulVec_simple _ _,
          show (seedOf B0 ks).cvec (ℓ b) = (seedOf B0 ks).C *ᵥ simple (ℓ b) from
            col_eq_mulVec_simple _ _, hentry]
      rw [e, hspec, one_apply]; simp [ℓ.injective.eq_iff]
    rw [hdual, h1, ← hℓ b, h2]
  -- (6) signs of `q` on `d`-vectors and depth: `g' q(d_a) < 0`
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have hgR : (g' : ℝ) * g' = 1 := by exact_mod_cast hgg
  have hqd : ∀ a, (g' : ℝ) * ev (qF sd) (d a) < 0 := by
    intro a
    have e1 : (g' : ℝ) * ev (qF sd) (d a) =
        ev (qF sd) (coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ks (ℓ a)) := by
      rw [hdseed a, ev_zsmul, ← mul_assoc, hgR, one_mul]
    rw [e1, ev_qF_coxPow hskew hup]
    have hρm : 0 < sd.ρ ^ (-(m : ℤ)) := zpow_pos hρ0 _
    have hneg : ev (qF sd) (dvec B0 ks (ℓ a)) < 0 := by
      rcases qF_dvec_neg_or hF hskew hup (qF_tclass_pos hskew hup sd) ks (ℓ a) with
        ⟨b, i, hb, hdb⟩ | h
      · -- `d_{ℓ a}` a preinjective class or `[P_i]`: excluded by depth
        exfalso
        have hda : d a = g' • tclass B0 ((m : ℤ) + b) i := by
          rw [hdseed a, hdb, coxPow_mulVec_tclass']
        obtain ⟨h1, h2⟩ := hmdepth a ((m : ℤ) + b, i) (by simp only; omega)
        rcases hg' with h | h <;> rw [h] at hda <;> simp only [one_smul, neg_smul] at hda
        · exact h1 hda
        · exact h2 hda
      · exact h
    exact mul_neg_of_pos_of_neg hρm hneg
  -- (7) the Perron vector: `z_a = κ ρ⁻¹ q(d_a)`
  have hzd : ∀ a, z a = κ * sd.ρ⁻¹ * ev (qF sd) (d a) := by
    have hdetLR : IsUnit (toReal L).det := by
      rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
      exact (Int.isUnit_iff.1 hdetL).elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
    have hUL : toReal U = (toReal L)ᵀ * toReal U0 * toReal L := by
      rw [← hgramL, toReal_mul, toReal_mul, toReal_transpose]
    have hzL : ∀ y : Fin n → ℝ, chiR U0 (toReal L *ᵥ z) y = κ * (ellM sd ⬝ᵥ y) := by
      intro y
      obtain ⟨v, rfl⟩ : ∃ v, toReal L *ᵥ v = y :=
        ⟨(toReal L)⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ hdetLR, one_mulVec]⟩
      rw [← hlm, ← hz]
      simp only [chiR]
      rw [hUL, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
    intro a
    have hza : z a = chiR U0 (vR (d a)) (toReal L *ᵥ z) := by
      have h1 : z a = (toReal (Dmᵀ * U0 * L) *ᵥ z) a := by
        rw [hDU]; simp [toReal]
      rw [h1, toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [chiR, d, ← toReal_mulVec]
      generalize toReal U0 *ᵥ (toReal L *ᵥ z) = u
      simp only [mulVec, dotProduct, transpose_apply, vR, simple, Pi.single_apply, Int.cast_ite,
        Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [hza, chiR_mulVec_coxeter hskew hup, hzL, ellM_coxeter hskew hup, ← ev_eq_dotProduct]
    simp only [qF, ev_neg_fun]; ring
  intro a
  have h6 := hqd a
  rw [hzd a]
  have hρi : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
  rcases lt_or_gt_of_ne hκ with hk | hk
  · have : (g' : ℝ) = g := by simp [hg'def, hsκ, not_lt_of_gt hk]
    rw [this] at h6
    nlinarith [mul_pos (neg_pos.2 hk) hρi]
  · have : (g' : ℝ) = -g := by simp [hg'def, hsκ, hk]
    rw [this] at h6
    nlinarith [mul_pos hk hρi]

/-- **Theorem `select`**, `λ₋` side, existence: if `B'` is in the mutation class of a connected
wild acyclic `B⁰`, some order of `Λ(B')` passes the `λ₋` test, with `λ₋ = q ∘ L = -ℓ⁻ ∘ L` for
transport data `L`: the seed order of a `q`-sign-stable seed (`signstable_of_tauShift`). Class
level: no derived or cluster category. -/
theorem select_exists_minus_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {B' : Mat n}
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧ IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) := by
  obtain ⟨ks', π', hB', hsgn⟩ :=
    signstable_of_tauShift hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) ks
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hskew hup ks'
  have htB : (seedOf B0 ks').B = relabel (π'.trans π) B' := by
    rw [hB', seedOf_B, hks, relabel_relabel]
  have hU : companionAt (seedOf B0 ks').B σ0 = companionAt B' (σ0.trans (π'.trans π)) := by
    rw [htB]; simp only [companionAt, relabel_relabel]
  have hΛ : InLambda B' (σ0.trans (π'.trans π)) := by
    have h := thmP hskew hup ks' hgram0
    rw [htB] at h
    exact h.of_relabel
  set L := colMat fun a => (seedOf B0 ks').cvec (σ0 a)
  have hLe : ∀ a, L *ᵥ simple a = (seedOf B0 ks').cvec (σ0 a) := fun a => colMat_mulVec_simple _ a
  refine ⟨σ0.trans (π'.trans π), L, hΛ, ⟨?_, fun a => ?_, fun k => ?_⟩, fun a => ?_, ?_⟩
  · ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  · rw [hLe]; exact hroot0 a
  · obtain ⟨l, hl⟩ := hgen0 k
    rw [hl]
    have : (fun a => L *ᵥ simple a) = fun a => (seedOf B0 ks').cvec (σ0 a) := funext hLe
    rw [this]; exact isWgen_of_list l
  · rw [hLe]; exact (pq_ne_zero hskew hup hconn hwild sd (hroot0 a)).2
  · rw [← hU]
    intro a b hab
    have := hst0 a b hab
    simp only [hLe, ← hsgn (σ0 a), ← hsgn (σ0 b)]
    exact this

end Cls

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

include D in
lemma sh_tobj_mod_pos {x : ℤ × Fin n} (hx : D.IsMod (D.sh (D.tobj x))) : 0 < x.1 := by
  by_contra h; push Not at h
  have h2 : D.IsMod (D.tobj x) := D.T_mod x.1 x.2 h
  have := D.mod_unique (D.tobj x) (D.sh (D.tobj x)) 1 0 h2 hx (by simp [tobj])
  omega

-- `D` is not used; the statement is kept for its users.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
include D in
/-- For large `k`, `Φ^{-k} w` has the sign of `q(w)` (`eventual_sign_minus_cls`). -/
lemma eventual_sign_minus (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) (w : Fin n → Vec n)
    (hqne : ∀ a, ev (qF sd) (w a) ≠ 0) : ∃ K : ℕ, ∀ k, K ≤ k → ∀ a,
      (Nonneg (coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ w a) ↔ 0 < ev (qF sd) (w a)) :=
  eventual_sign_minus_cls hskew hup hconn hwild sd i0 w hqne

-- `D` and `C` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
include D in
/-- **Theorem `select`**, `λ₋` side, passing implies one-signed, with a cluster category `C` for `D`
(not used any more: the proof is `select_pass_minus_cls`). -/
theorem select_pass_minus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lm : Fin n → ℝ}
    (hlm : ∀ v : Fin n → ℝ, lm ⬝ᵥ v = κ * (ellM sd ⬝ᵥ (toReal L *ᵥ v)))
    (hne : ∀ a, lm a ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B' o) (fun a => g * (if 0 < lm a then 1 else -1)))
    {z : Fin n → ℝ} (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lm ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a :=
  select_pass_minus_cls hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) i0 hL hκ hlm
    hne hg hst hz

end DerivedModel

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

-- `C` and `i0` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**, `λ₋` side, existence, with a cluster model (not used any more:
`select_exists_minus_cls`). -/
theorem select_exists_minus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧ IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) :=
  select_exists_minus_cls hskew hup hconn hwild sd hks

end DerivedModel

/-- **Theorem `select`**(a), `λ₋` side, uniqueness (class level; no derived or cluster category):
two orders with the same winding numbers that both pass the `λ₋` test induce the same orientation.
The Perron vectors for `ρ⁻¹` at an order form a line (`perron_line_minus`), and they are one-signed
by `select_pass_minus_cls`. -/
theorem select_unique_minus_cls {m : ℕ} {B0 B' : Mat (m + 1)} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (hF : AxisFacts sd) (i0 : Fin (m + 1)) (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lm1 lm2 z1 z2 : Fin (m + 1) → ℝ}
    (hlm1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ v = κ1 * (ellM sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlm2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ v = κ2 * (ellM sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm2 ⬝ᵥ v))
    (hne1 : ∀ a, lm1 a ≠ 0) (hne2 : ∀ a, lm2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1)
    (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lm1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lm2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lm1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lm2 ⬝ᵥ v) :
    SameOr B' o1 o2 := by
  have p1 := select_pass_minus_cls hskew hup hconn hwild sd hF i0 hL1 hκ1 hlm1 hne1 hg1 hst1 hz1
  have p2 := select_pass_minus_cls hskew hup hconn hwild sd hF i0 hL2 hκ2 hlm2 hne2 hg2 hst2 hz2
  have hP1 := (isPerronVec_of_chi heig1 hz1).smul (g1 : ℝ)
  have hP2 := (isPerronVec_of_chi heig2 hz2).smul (g2 : ℝ)
  have hgg2 : (g2 : ℝ) * g2 = 1 := by rcases hg2 with h | h <;> rw [h] <;> norm_num
  refine perron_unique (z' := (g2 : ℝ) • fun x => z2 (o2.symm x)) hB' hw
    (inv_pos.2 (by linarith [sd.one_lt])) hP1 (fun x => by simpa using p1 (o1.symm x))
    (fun y hy => ?_) (fun x => by simpa using p2 (o2.symm x))
  have hz2ne : (fun x => z2 (o2.symm x)) ≠ 0 := fun h => by
    have h0 : z2 (o2.symm 0) = 0 := by simpa using congrFun h 0
    have := p2 (o2.symm 0); rw [h0, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨c, hc⟩ := perron_line_minus hskew hup sd hL2 hy (isPerronVec_of_chi heig2 hz2) hz2ne
  refine ⟨c * g2, ?_⟩
  rw [hc]; funext x; simp only [Pi.smul_apply, smul_eq_mul]
  rw [show c * (g2 : ℝ) * ((g2 : ℝ) * z2 (o2.symm x)) = c * ((g2 : ℝ) * g2) * z2 (o2.symm x) by
    ring, hgg2, mul_one]

-- `D` and `C` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**(a), `λ₋` side, uniqueness, with a cluster category `C` for `D` (not used
any more: the proof is `select_unique_minus_cls`). -/
theorem select_unique_minus {m : ℕ} {B0 B' : Mat (m + 1)} (D : DerivedModel B0)
    (C : D.ClusterModel) (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (i0 : Fin (m + 1)) (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lm1 lm2 z1 z2 : Fin (m + 1) → ℝ}
    (hlm1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ v = κ1 * (ellM sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlm2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ v = κ2 * (ellM sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm2 ⬝ᵥ v))
    (hne1 : ∀ a, lm1 a ≠ 0) (hne2 : ∀ a, lm2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1)
    (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lm1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lm2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lm1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lm2 ⬝ᵥ v) :
    SameOr B' o1 o2 :=
  select_unique_minus_cls hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) i0 hB' hw
    hL1 hL2 hκ1 hκ2 hlm1 hlm2 heig1 heig2 hne1 hne2 hg1 hg2 hst1 hst2 hz1 hz2

/-- **Corollary `perronNO`**, `λ₋` side. Let `B'` be in the mutation class of a connected wild
acyclic `B⁰`, `o₀ ∈ Λ(B')`, and `z₀ ≠ 0` a Perron vector of `o₀` for `ρ⁻¹`. Then `z₀` has no zero
entry, and some order `o ∈ Λ(B')` passes the `λ₋` test and is obtained from `o₀` by the Perron
rule for `z₀`. Theorem M is not used, and neither is a derived or cluster category (class level). -/
theorem perronNO_minus_cls {m : ℕ} {B0 B' : Mat (m + 1)}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (i0 : Fin (m + 1)) (hB' : IsSkew B') {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0) {z0 : Fin (m + 1) → ℝ}
    (hz0 : IsPerronVec B' o0 sd.ρ⁻¹ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransport B0 (companionAt B' o) L ∧ (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) := by
  obtain ⟨o, L, hΛ, hL, hne, hst⟩ := select_exists_minus_cls hskew hup hconn hwild sd hks
  have hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w →
      wind B' o0 w = wind B' o w := fun ℓ w hw => by rw [ho0 ℓ w hw, hΛ ℓ w hw]
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  -- `λ₋ = q ∘ L` and its Perron vector
  set lm : Fin (m + 1) → ℝ := (toReal L)ᵀ *ᵥ qF sd
  have hlm : ∀ v : Fin (m + 1) → ℝ, lm ⬝ᵥ v = -1 * (ellM sd ⬝ᵥ (toReal L *ᵥ v)) := by
    intro v
    have : lm ⬝ᵥ v = qF sd ⬝ᵥ (toReal L *ᵥ v) := by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [this]; simp only [qF, neg_dotProduct]; ring
  have hlma : ∀ a, lm a = ev (qF sd) (L *ᵥ simple a) := by
    intro a
    have := hlm (Pi.single a 1)
    rw [show lm ⬝ᵥ Pi.single a 1 = lm a by simp,
      show (Pi.single a (1 : ℝ) : Fin (m + 1) → ℝ) = vR (simple a) by
        ext i; simp [vR, simple, Pi.single_apply], toReal_mulVec, ← ev_eq_dotProduct] at this
    rw [this]; simp only [qF, ev_neg_fun]; ring
  have hdetU : IsUnit ((toReal U)ᵀ).det := by
    rw [det_transpose, show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm,
      det_eq_one_of_unitri hU]; simp
  set z : Fin (m + 1) → ℝ := ((toReal U)ᵀ)⁻¹ *ᵥ lm
  have hz : ∀ v : Fin (m + 1) → ℝ, chiR U z v = lm ⬝ᵥ v := by
    intro v
    simp only [chiR, z]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hdetU, one_mulVec]
  have hpass := select_pass_minus_cls hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd)
    i0 hL (κ := -1) (by norm_num) hlm
    (fun a => by rw [hlma]; exact hne a) (Or.inl rfl)
    (by intro a b hab; simp only [one_mul, hlma]; exact hst a b hab) hz
  -- the eigen-equation of `λ₋`
  have hcoxL : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hU hL.1
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have heig : ∀ v : Fin (m + 1) → ℝ, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ v) =
      sd.ρ⁻¹ * (lm ⬝ᵥ v) := by
    intro v
    rw [hlm, hlm, mulVec_mulVec, ← toReal_mul, ← hcoxL, toReal_mul, ← mulVec_mulVec,
      ellM_coxeter hskew hup]
    ring
  set zv : Fin (m + 1) → ℝ := fun x => z (o.symm x)
  have hzv : IsPerronVec B' o sd.ρ⁻¹ zv := isPerronVec_of_chi heig hz
  have hzvpos : ∀ x, 0 < zv x := fun x => by simpa using hpass (o.symm x)
  have hzvne : zv ≠ 0 := fun h => by have := hzvpos i0; rw [h] at this; simp at this
  have hline' : ∀ y, IsPerronVec B' o sd.ρ⁻¹ y → ∃ c : ℝ, y = c • zv := fun y hy =>
    perron_line_minus hskew hup sd hL hy hzv hzvne
  have hρ : 0 < sd.ρ⁻¹ := inv_pos.2 (by linarith [sd.one_lt])
  -- no zero entry
  have hnz : ∀ x, z0 x ≠ 0 := by
    intro x hx
    obtain ⟨g, hg⟩ := exists_nat_potential hB' hw
    obtain ⟨c, hc⟩ := hline' _ (perronVec_of_pot hB' sd.ρ⁻¹ _ o0 o g rfl hg z0 hz0)
    have hcx := congrFun hc x
    simp only [hx, mul_zero, Pi.smul_apply, smul_eq_mul] at hcx
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 hcx.symm with h | h
      · exact h
      · exact absurd h (hzvpos x).ne'
    apply hz0ne
    funext y
    have hcy := congrFun hc y
    simp only [hc0, zero_smul, Pi.zero_apply] at hcy
    rcases mul_eq_zero.1 hcy with h | h
    · exact absurd h (pow_ne_zero _ (by linarith))
    · exact h
  refine ⟨hnz, o, L, hΛ, hL, hne, hst, fun v w hvw => ?_⟩
  exact perron_rule hB' hw hρ hz0 hnz hline' hzvpos hvw

-- `D` and `C` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Corollary `perronNO`**, `λ₋` side, with a cluster model (not used any more:
`perronNO_minus_cls`). -/
theorem perronNO_minus {m : ℕ} {B0 B' : Mat (m + 1)} (D : DerivedModel B0) (C : D.ClusterModel)
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (i0 : Fin (m + 1)) (hB' : IsSkew B') {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0) {z0 : Fin (m + 1) → ℝ}
    (hz0 : IsPerronVec B' o0 sd.ρ⁻¹ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransport B0 (companionAt B' o) L ∧ (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) :=
  perronNO_minus_cls hskew hup hconn hwild sd i0 hB' hks ho0 hz0 hz0ne

-- `i0` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**, `λ₋` side, existence, unconditionally (class level; no derived or cluster
category, standard axioms only). -/
theorem select_exists_minus' {n : ℕ} {B0 B' : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧ IsTransport B0 (companionAt B' o) L ∧
      (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) := by
  exact select_exists_minus_cls hskew hup hconn hwild sd hks

/-- **Corollary `perronNO`**, `λ₋` side, unconditionally (class level; standard axioms only). -/
theorem perronNO_minus' {m : ℕ} {B0 B' : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0)
    {z0 : Fin (m + 1) → ℝ} (hz0 : IsPerronVec B' o0 sd.ρ⁻¹ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransport B0 (companionAt B' o) L ∧ (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' o) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) := by
  exact perronNO_minus_cls hskew hup hconn hwild sd i0 hB' hks ho0 hz0 hz0ne

end QuiverMutation
