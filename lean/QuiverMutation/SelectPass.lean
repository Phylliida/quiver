import QuiverMutation.ClusterIndex
import QuiverMutation.PerronCT
import QuiverMutation.AnyClass
import QuiverMutation.PerronFlip
import QuiverMutation.Comb.PerronSign

/-!
# Theorem `select`: a passing class has a one-signed Perron vector (writeup `sec:select`)

* **Lemma `seedframe`** (⇐, `seed_of_frame`): real roots `v_a` with Gram matrix `U + Uᵀ` for a
  unipotent companion `U`, whose reflections multiply to `Φ` and whose sign pattern satisfies
  `StOk(U, ·)`, are the `c`-vectors of a seed (Speyer–Thomas).
* `frame_pow`: for transport data `L`, the vectors `±Φ^m L e_a` have these properties except the
  sign condition.
* **Theorem `select`**, passing implies one-signed (`select_pass_cls`) and uniqueness
  (`select_unique_cls`), at the level of classes: the signs of `p` on `d`-vectors come from the
  trichotomy (`Comb/PerronSign.lean`), not from Lemma D and a cluster category (axiom-removal
  milestone M-A5). The versions `DerivedModel.select_pass`, `select_unique` with a cluster model
  keep their statements and call these.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- **Lemma `seedframe`** (⇐). -/
theorem seed_of_frame {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {U : Mat n}
    (hU : IsUnitri U) (v : Fin n → Vec n) (hroots : ∀ a, IsRealRoot (cartan B0) (v a))
    (hgram : ∀ a b, bil (cartan B0) (v a) (v b) = U a b + U b a)
    (hcox : reflProd (cartan B0) v = coxeter B0)
    (hst : StOk U (fun a => if Nonneg (v a) then 1 else -1)) :
    ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a := by
  have hS := isCartanLike_cartan hskew
  have hnn_np : ∀ a, Nonpos (v a) → Nonneg (v a) → False := fun a h1 h2 =>
    realRoot_ne_zero hskew (hroots a) (funext fun i => le_antisymm (h1 i) (h2 i))
  have hobt : ∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0 := by
    intro a b hab hss
    have hε : (if Nonneg (v a) then (1 : ℤ) else -1) = (if Nonneg (v b) then 1 else -1) := by
      rcases hss with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have ha : ¬ Nonneg (v a) := fun h => hnn_np a h1 h
        have hb : ¬ Nonneg (v b) := fun h => hnn_np b h2 h
        simp [ha, hb]
    rw [hgram]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [hU.lower b a h]; have := (hst a b h).1 hε; linarith
    · rw [hU.lower a b h]; have := (hst b a h).1 hε.symm; linarith
  obtain ⟨τ, hτpos, hτprod⟩ := exists_perm_filter_first (fun k => Nonneg (v k))
  have hcomm : ∀ a b, a < b → ¬ Nonneg (v a) → Nonneg (v b) →
      Commute (reflMat (cartan B0) (v a)) (reflMat (cartan B0) (v b)) := by
    intro a b hab ha hb
    have hU0 : U a b = 0 := (hst a b hab).2 (by simp [ha]) (by simp [hb])
    have horth : bil (cartan B0) (v a) (v b) = 0 := by rw [hgram, hU0, hU.lower b a hab]; simp
    have horth' : bil (cartan B0) (v b) (v a) = 0 := by rw [bil_comm hS, horth]
    rw [Commute, SemiconjBy, ext_iff_mulVec]; intro x
    simp only [← mulVec_mulVec, reflMat_mulVec, bil_sub_smul_right, horth, horth']
    ext i; simp; ring
  refine (speyerThomas B0 hskew hup v).2 ⟨hroots, hobt, τ, fun a b hab ⟨hna, hpb⟩ =>
    hnn_np (τ a) hna (hτpos a b hab hpb), ?_⟩
  change ((List.finRange n).map ((fun k => reflMat (cartan B0) (v k)) ∘ τ)).prod = _
  rw [hτprod _ hcomm]; exact hcox

lemma isW_coxeter_pow (B0 : Mat n) (m : ℕ) : IsW (cartan B0) (coxeter B0 ^ m) := by
  induction m with
  | zero => exact .one
  | succ m ih => rw [pow_succ]; exact ih.comp (isW_reflProd _)

lemma reflProd_smul_pm (S : Mat n) (v : Fin n → Vec n) {g : ℤ} (hg : g = 1 ∨ g = -1) :
    reflProd S (fun a => g • v a) = reflProd S v := by
  unfold reflProd
  congr 1; apply List.map_congr_left; intro a _
  dsimp only
  rcases hg with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul, reflMat_neg]

lemma bil_smul_smul (S : Mat n) (g : ℤ) (x y : Vec n) :
    bil S (g • x) (g • y) = g * g * bil S x y := by
  simp only [bil, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

/-- The translated frame `±Φ^m L e_a` of transport data `L`. -/
theorem frame_pow {B0 U L : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hU : IsUnitri U)
    (hgramL : Lᵀ * companion B0 * L = U) (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a))
    (m : ℕ) {g : ℤ} (hg : g = 1 ∨ g = -1) :
    (∀ a, IsRealRoot (cartan B0) (g • (coxeter B0 ^ m *ᵥ (L *ᵥ simple a)))) ∧
    (∀ a b, bil (cartan B0) (g • (coxeter B0 ^ m *ᵥ (L *ᵥ simple a)))
      (g • (coxeter B0 ^ m *ᵥ (L *ᵥ simple b))) = U a b + U b a) ∧
    reflProd (cartan B0) (fun a => g • (coxeter B0 ^ m *ᵥ (L *ᵥ simple a))) = coxeter B0 := by
  have hS := isCartanLike_cartan hskew
  have hW := isW_coxeter_pow B0 m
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
    obtain ⟨N, hN, hNw, hwN⟩ := (isW_reflProd (cartan B0)).exists_inv hS
    have hc : Commute (coxeter B0) N := by
      unfold Commute SemiconjBy
      rw [show coxeter B0 = reflProd (cartan B0) simple from rfl, hwN, hNw]
    have hpow : coxeter B0 ^ m * N ^ m = 1 := by
      rw [← hc.mul_pow, show coxeter B0 * N = 1 from hwN, one_pow]
    set P := coxeter B0 ^ m * L
    set Pinv := L⁻¹ * N ^ m
    have hPP : P * Pinv = 1 := by
      simp only [P, Pinv, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc L, mul_nonsing_inv L hdetL, Matrix.one_mul, hpow]
    have hMiso : (coxeter B0 ^ m)ᵀ * cartan B0 * coxeter B0 ^ m = cartan B0 := by
      ext i j
      have := hW.bil_mulVec hS (simple i) (simple j)
      rw [bil_mulVec_mulVec] at this
      simpa [bil, simple, mulVec, dotProduct, Pi.single_apply] using this
    have hPiso : Pᵀ * cartan B0 * P = U + Uᵀ := by
      simp only [P, transpose_mul]
      calc Lᵀ * (coxeter B0 ^ m)ᵀ * cartan B0 * (coxeter B0 ^ m * L)
          = Lᵀ * ((coxeter B0 ^ m)ᵀ * cartan B0 * coxeter B0 ^ m) * L := by
            simp only [Matrix.mul_assoc]
        _ = U + Uᵀ := by rw [hMiso, hiso]
    have hcol : (fun a => coxeter B0 ^ m *ᵥ (L *ᵥ simple a)) = fun a => P *ᵥ simple a := by
      funext a; simp only [P, mulVec_mulVec]
    rw [hcol, reflProd_gram hPiso hPP]
    -- `P c_U = Φ P`
    have hPc : P * reflProd (U + Uᵀ) simple = coxeter B0 * P := by
      simp only [P, Matrix.mul_assoc]; rw [← hcoxL, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← pow_succ, ← pow_succ']
    rw [hPc, Matrix.mul_assoc, hPP, Matrix.mul_one]

lemma ev_ellP_coxeter {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) (v : Vec n) :
    ev (ellP sd) (coxeter B0 *ᵥ v) = sd.ρ * ev (ellP sd) v := by
  rw [ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, ellP_coxeter hskew hup]

lemma ev_ellP_coxeter_pow {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) (m : ℕ) (v : Vec n) :
    ev (ellP sd) (coxeter B0 ^ m *ᵥ v) = sd.ρ ^ m * ev (ellP sd) v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ev_ellP_coxeter hskew hup, ih, pow_succ]; ring

/-- `ℓ⁺(x) = ρ^m ℓ⁺(Φ^{-m} x)`. -/
lemma ellP_coxPow_neg {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) (m : ℕ) (x : Vec n) :
    ev (ellP sd) x = sd.ρ ^ m * ev (ellP sd) (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ x) := by
  have hx : x = coxeter B0 ^ m *ᵥ (coxPow (companion_isUnitri B0) (-(m : ℤ)) *ᵥ x) := by
    rw [mulVec_mulVec, ← coxPow_natCast_eq hskew hup, coxPow_mul_coxPow, add_neg_cancel]
    simp [coxPow]
  conv_lhs => rw [hx]
  rw [ev_ellP_coxeter_pow hskew hup]

lemma ev_zsmul (φ : Fin n → ℝ) (g : ℤ) (v : Vec n) : ev φ (g • v) = g * ev φ v := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bil_zsmul_left (S : Mat n) (g : ℤ) (x y : Vec n) : bil S (g • x) y = g * bil S x y := by
  simp only [bil, smul_dotProduct, smul_eq_mul]

lemma bil_zsmul_right (S : Mat n) (g : ℤ) (x y : Vec n) : bil S x (g • y) = g * bil S x y := by
  simp only [bil, mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma col_eq_mulVec_simple (M : Mat n) (k : Fin n) : (fun i => M i k) = M *ᵥ simple k := by
  ext i; simp [mulVec, dotProduct, simple, Pi.single_apply]

/-- **Theorem `select`**, passing implies one-signed (class level; no derived or cluster
category). If the class of `o` passes the `λ₊` test with sign `g` (`λ₊` has no zero entry and
`StOk(U, g·sgn λ₊)`), then its Perron vector `z` (`χ_U(z, -) = λ₊`) satisfies `g z_a > 0` for all
`a`. For a deep `m`, the frame `g'Φ^m L e_a` is the family of `c`-vectors of a seed `ks`
(`seed_of_frame`), so the dual basis `d` of the frame is `g'Φ^{-m}` of the `d`-vectors of `ks`.
These have `p > 0` or are minus a preprojective class (`pF_dvec_pos_or`, which replaces Lemma D and
`PerronCT.pF_cls_neg_ct`), and the second case is excluded by depth (`exists_tclass_depth`). Then
`z_a = κ ρ p(d_a)`. Theorem M is not used. -/
theorem select_pass_cls {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (hF : AxisFacts sd)
    (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lp : Fin n → ℝ}
    (hlp : ∀ v : Fin n → ℝ, lp ⬝ᵥ v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v)))
    (hne : ∀ a, lp a ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B' o) (fun a => g * (if 0 < lp a then 1 else -1)))
    {z : Fin n → ℝ} (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lp ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a := by
  have hT : TclassSep B0 := tclassSep hskew hup hconn hwild
  obtain ⟨hgramL, hrootsL, -⟩ := hL
  set U := companionAt B' o with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  set U0 := companion B0 with hU0def
  set w : Fin n → Vec n := fun a => L *ᵥ simple a with hw
  have hdetL := det_isUnit_of_gram (companion_isUnitri B0) hU hgramL
  -- (1) `λ₊(e_a) = κ ℓ⁺(w_a)`
  have hlpw : ∀ a, lp a = κ * ev (ellP sd) (w a) := by
    intro a
    have h := hlp (Pi.single a 1)
    have e1 : lp ⬝ᵥ Pi.single a 1 = lp a := by simp
    have e2 : (Pi.single a (1 : ℝ) : Fin n → ℝ) = vR (simple a) := by
      ext i; simp [vR, simple, Pi.single_apply]
    rw [e1, e2, toReal_mulVec, ← ev_eq_dotProduct] at h
    exact h
  have hℓne : ∀ a, ev (ellP sd) (w a) ≠ 0 := fun a h => hne a (by rw [hlpw, h, mul_zero])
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
  -- (3) a deep power of `Φ`
  obtain ⟨m, hmsign, hmdepth⟩ : ∃ m : ℕ,
      (∀ a, (Nonneg (coxeter B0 ^ m *ᵥ w a) ↔ 0 < ev (ellP sd) (w a))) ∧
      ∀ a (y : ℤ × Fin n), y.1 ≤ -(m : ℤ) → d a ≠ tclass B0 y.1 y.2 ∧ d a ≠ -tclass B0 y.1 y.2 := by
    -- signs, from the Perron limit
    have hyp := hF.ellP_yp
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ∀ a i, 0 < ev (ellP sd) (w a) *
        ((sd.ρ ^ k)⁻¹ • ((toReal (coxeter B0)) ^ k *ᵥ vR (w a))) i := by
      rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro i
      have hti := ((continuous_apply i).tendsto _).comp
        (perron_limit_plus hskew hup hconn hwild sd (vR (w a)))
      have hpos : 0 < ev (ellP sd) (w a) *
          ((ellP sd ⬝ᵥ vR (w a) / ellP sd ⬝ᵥ sd.yp) • sd.yp) i := by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← ev_eq_dotProduct]
        have := sd.yp_pos i
        have h2 : 0 < ev (ellP sd) (w a) * ev (ellP sd) (w a) := mul_self_pos.2 (hℓne a)
        have : ev (ellP sd) (w a) * (ev (ellP sd) (w a) / ellP sd ⬝ᵥ sd.yp * sd.yp i) =
            (ev (ellP sd) (w a) * ev (ellP sd) (w a)) / ellP sd ⬝ᵥ sd.yp * sd.yp i := by ring
        rw [this]; positivity
      exact ((continuous_const.mul continuous_id).tendsto _ |>.comp hti).eventually
        (lt_mem_nhds hpos)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
    have hsign : ∀ k, K ≤ k → ∀ a, (Nonneg (coxeter B0 ^ k *ᵥ w a) ↔ 0 < ev (ellP sd) (w a)) := by
      intro k hk a
      have hcoord : ∀ i, 0 < ev (ellP sd) (w a) * ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := by
        intro i
        have h := hK k hk a i
        have e : ((sd.ρ ^ k)⁻¹ • ((toReal (coxeter B0)) ^ k *ᵥ vR (w a))) i =
            (sd.ρ ^ k)⁻¹ * ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := by
          rw [← DerivedModel.toReal_pow, toReal_mulVec]; simp [vR]
        rw [e] at h
        have hρk : 0 < (sd.ρ ^ k)⁻¹ := by have := sd.one_lt; positivity
        nlinarith
      constructor
      · intro hnn
        by_contra hle; push Not at hle
        have := hcoord i0
        have h0 : (0 : ℝ) ≤ ((coxeter B0 ^ k *ᵥ w a) i0 : ℝ) := by exact_mod_cast hnn i0
        rcases eq_or_lt_of_le hle with h | h
        · exact hℓne a h
        · nlinarith
      · intro hpos i
        have := hcoord i
        have : (0 : ℝ) < ((coxeter B0 ^ k *ᵥ w a) i : ℝ) := pos_of_mul_pos_right this hpos.le
        exact_mod_cast this.le
    -- depth, from the injectivity of `tclass` (`TclassSep`)
    obtain ⟨M, hM⟩ := exists_tclass_depth hskew hup hT d
    refine ⟨max K M, hsign _ (le_max_left _ _), fun a y hy => hM a y (Or.inl ?_)⟩
    have : M ≤ max K M := le_max_right _ _
    omega
  -- (4) the frame `g'Φ^m w` is the family of `c`-vectors of a seed
  set sκ : ℤ := if 0 < κ then 1 else -1 with hsκ
  set g' : ℤ := g * sκ with hg'def
  have hg' : g' = 1 ∨ g' = -1 := by
    rcases hg with rfl | rfl <;> by_cases h : 0 < κ <;> simp [hg'def, hsκ, h]
  obtain ⟨hVroots, hVgram, hVcox⟩ := frame_pow hskew hup hU hgramL hrootsL m hg'
  set V : Fin n → Vec n := fun a => g' • (coxeter B0 ^ m *ᵥ (L *ᵥ simple a)) with hV
  have hVsign : ∀ a, (if Nonneg (V a) then (1 : ℤ) else -1) =
      g * (if 0 < lp a then 1 else -1) := by
    intro a
    have hroot : IsRealRoot (cartan B0) (coxeter B0 ^ m *ᵥ w a) :=
      (isW_coxeter_pow B0 m).isRealRoot (hrootsL a)
    have hnz := realRoot_ne_zero hskew hroot
    have hsc := realRoot_nonneg_or_nonpos B0 hskew hroot
    have hnotboth : ¬ (Nonneg (coxeter B0 ^ m *ᵥ w a) ∧ Nonpos (coxeter B0 ^ m *ᵥ w a)) :=
      fun ⟨h1, h2⟩ => hnz (funext fun i => le_antisymm (h2 i) (h1 i))
    have hVa : V a = g' • (coxeter B0 ^ m *ᵥ w a) := rfl
    have hnegNN : ∀ x : Vec n, Nonneg (-x) ↔ Nonpos x := fun x =>
      ⟨fun h i => by have := h i; simp at this; linarith,
       fun h i => by have := h i; simp; linarith⟩
    rw [hlpw a]
    rcases lt_or_gt_of_ne (hℓne a) with hl | hl
    · have hN : ¬ Nonneg (coxeter B0 ^ m *ᵥ w a) := fun h => absurd ((hmsign a).1 h) (not_lt.2 hl.le)
      have hP : Nonpos (coxeter B0 ^ m *ᵥ w a) := hsc.resolve_left hN
      rcases lt_or_gt_of_ne hκ with hk | hk
      · have hg'e : g' = -g := by simp [hg'def, hsκ, not_lt_of_gt hk]
        have : 0 < κ * ev (ellP sd) (w a) := mul_pos_of_neg_of_neg hk hl
        rw [if_pos this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [neg_smul, one_smul]; rw [if_pos ((hnegNN _).2 hP)]; norm_num
        · simp only [neg_neg, one_smul]; rw [if_neg hN]; norm_num
      · have hg'e : g' = g := by simp [hg'def, hsκ, hk]
        have : ¬ 0 < κ * ev (ellP sd) (w a) := not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hk.le hl.le)
        rw [if_neg this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [one_smul]; rw [if_neg hN]; norm_num
        · simp only [neg_smul, one_smul]; rw [if_pos ((hnegNN _).2 hP)]; norm_num
    · have hNN : Nonneg (coxeter B0 ^ m *ᵥ w a) := (hmsign a).2 hl
      have hNP : ¬ Nonpos (coxeter B0 ^ m *ᵥ w a) := fun h => hnotboth ⟨hNN, h⟩
      rcases lt_or_gt_of_ne hκ with hk | hk
      · have hg'e : g' = -g := by simp [hg'def, hsκ, not_lt_of_gt hk]
        have : ¬ 0 < κ * ev (ellP sd) (w a) := not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hk.le hl.le)
        rw [if_neg this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [neg_smul, one_smul]; rw [if_neg (fun h => hNP ((hnegNN _).1 h))]; norm_num
        · simp only [neg_neg, one_smul]; rw [if_pos hNN]; norm_num
      · have hg'e : g' = g := by simp [hg'def, hsκ, hk]
        have : 0 < κ * ev (ellP sd) (w a) := mul_pos hk hl
        rw [if_pos this, hVa, hg'e]
        rcases hg with rfl | rfl
        · simp only [one_smul]; rw [if_pos hNN]; norm_num
        · simp only [neg_smul, one_smul]; rw [if_neg (fun h => hNP ((hnegNN _).1 h))]; norm_num
  have hstV : StOk U (fun a => if Nonneg (V a) then 1 else -1) := by
    intro a b hab; dsimp only; rw [hVsign a, hVsign b]; exact hst a b hab
  obtain ⟨ks, ℓ, hℓ⟩ := seed_of_frame hskew hup hU V hVroots hVgram hVcox hstV
  -- (5) the dual basis of the frame, from the dual basis of the seed
  set Ψ := coxPow (companion_isUnitri B0) (-(m : ℤ)) with hΨdef
  have hpres : ∀ x y : Vec n, bil U0 (coxeter B0 ^ m *ᵥ x) (coxeter B0 ^ m *ᵥ y) = bil U0 x y := by
    intro x y
    rw [bil_mulVec_mulVec, ← coxPow_natCast_eq hskew hup, coxPow_preserves]
  have hΨ : coxeter B0 ^ m * Ψ = 1 := by
    rw [← coxPow_natCast_eq hskew hup, coxPow_mul_coxPow, add_neg_cancel]; simp [coxPow]
  have hgg : g' * g' = 1 := by rcases hg' with h | h <;> rw [h] <;> norm_num
  have hdseed : ∀ a, d a = g' • (Ψ *ᵥ dvec B0 ks (ℓ a)) := by
    intro a
    apply hduniq
    intro b
    have h1 : bil U0 (g' • (Ψ *ᵥ dvec B0 ks (ℓ a))) (w b) = bil U0 (dvec B0 ks (ℓ a)) (V b) := by
      rw [bil_zsmul_left, ← hpres, mulVec_mulVec, hΨ, one_mulVec]
      show _ = bil U0 (dvec B0 ks (ℓ a)) (g' • (coxeter B0 ^ m *ᵥ (L *ᵥ simple b)))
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
  -- (6) Lemma D and depth: `g' p(d_a) > 0`
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have hpd : ∀ a, 0 < (g' : ℝ) * ev (pF sd) (d a) := by
    intro a
    have hρm : 0 < sd.ρ ^ m := pow_pos hρ0 m
    have hgR : (g' : ℝ) * g' = 1 := by exact_mod_cast hgg
    have e1 : (g' : ℝ) * ev (pF sd) (d a) = ev (pF sd) (Ψ *ᵥ dvec B0 ks (ℓ a)) := by
      rw [hdseed a, ev_zsmul, ← mul_assoc, hgR, one_mul]
    have e2 : ∀ (k : ℕ) (y : Vec n), ev (pF sd) y =
        sd.ρ ^ k * ev (pF sd) (coxPow (companion_isUnitri B0) (-(k : ℤ)) *ᵥ y) := by
      intro k y; simp only [pF, ev_neg_fun]; rw [ellP_coxPow_neg hskew hup sd k y]; ring
    have hpos : 0 < ev (pF sd) (dvec B0 ks (ℓ a)) := by
      rcases pF_dvec_pos_or hF hskew hup (pF_tclass_pos hskew hup sd) ks (ℓ a) with
        ⟨b, i, hb, hdb⟩ | h
      · -- `d_{ℓ a}` minus a preprojective class: excluded by depth
        exfalso
        have hda : d a = -(g' • tclass B0 (-(m : ℤ) + b) i) := by
          rw [hdseed a, hdb, mulVec_neg, coxPow_mulVec_tclass', smul_neg]
        obtain ⟨h1, h2⟩ := hmdepth a (-(m : ℤ) + b, i) (by simp only; omega)
        rcases hg' with h | h <;> rw [h] at hda <;> simp only [one_smul, neg_smul, neg_neg] at hda
        · exact h2 hda
        · exact h1 hda
      · exact h
    rw [e1]
    have := e2 m (dvec B0 ks (ℓ a))
    nlinarith
  -- (7) the Perron vector: `z_a = κ ρ p(d_a)`
  have hzd : ∀ a, z a = κ * sd.ρ * ev (pF sd) (d a) := by
    have hdetLR : IsUnit (toReal L).det := by
      rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
      exact (Int.isUnit_iff.1 hdetL).elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
    have hUL : toReal U = (toReal L)ᵀ * toReal U0 * toReal L := by
      rw [← hgramL, toReal_mul, toReal_mul, toReal_transpose]
    have hzL : ∀ y : Fin n → ℝ, chiR U0 (toReal L *ᵥ z) y = κ * (ellP sd ⬝ᵥ y) := by
      intro y
      obtain ⟨v, rfl⟩ : ∃ v, toReal L *ᵥ v = y :=
        ⟨(toReal L)⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ hdetLR, one_mulVec]⟩
      rw [← hlp, ← hz]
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
    rw [hza, chiR_mulVec_coxeter hskew hup, hzL, ellP_coxeter hskew hup, ← ev_eq_dotProduct]
    simp only [pF, ev_neg_fun]; ring
  intro a
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  have h6 := hpd a
  rw [hzd a]
  rcases lt_or_gt_of_ne hκ with hk | hk
  · have : (g' : ℝ) = -g := by simp [hg'def, hsκ, not_lt_of_gt hk]
    rw [this] at h6
    nlinarith [mul_pos (neg_pos.2 hk) hρ]
  · have : (g' : ℝ) = g := by simp [hg'def, hsκ, hk]
    rw [this] at h6
    nlinarith [mul_pos hk hρ]

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

include D in
lemma tobj_mod_le {x : ℤ × Fin n} (hx : D.IsMod (D.tobj x)) : x.1 ≤ 0 := by
  by_contra h; push Not at h
  have h2 := D.T_shmod x.1 x.2 h
  have := D.mod_unique (D.tobj x) (D.sh (D.tobj x)) 1 0 hx h2 (by simp [tobj])
  omega

include D in
/-- `p < 0` on modules outside the preprojective component. -/
lemma pF_cls_neg [D.Extra] (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {N : D.Obj} (hN : D.IsMod N)
    (hnt : ∀ x, N ≠ D.tobj x) : ev (pF sd) (D.cls N) < 0 := by
  by_cases hsh : ∃ x, N = D.sh (D.tobj x)
  · obtain ⟨x, rfl⟩ := hsh
    rw [D.cls_sh, ev_neg]
    have := D.pv_tobj_pos sd hskew hup x
    simp only [pv] at this; linarith
  · push Not at hsh
    exact (D.perron_regular hskew hup hconn hwild sd i0 ⟨hN, hnt, hsh⟩).1

include D in
lemma cls_tau_symm (hskew : IsSkew B0) (hup : UpperLabelled B0) (X : D.Obj) :
    D.cls (D.tau.symm X) = coxPow (companion_isUnitri B0) (-1) *ᵥ D.cls X := by
  have h := D.cls_tau (D.tau.symm X)
  rw [Equiv.apply_symm_apply] at h
  conv_rhs => rw [h, mulVec_mulVec, ← coxPow_one_eq hskew hup, coxPow_mul_coxPow]
  simp [coxPow]

-- `D` and `C` are no longer used; the statement is kept for its users.
set_option linter.unusedVariables false in
include D in
/-- **Theorem `select`**, passing implies one-signed, with a cluster category `C` for `D` (not
used any more: the proof is `select_pass_cls`). -/
theorem select_pass (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (hF : AxisFacts sd)
    (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lp : Fin n → ℝ} (hlp : ∀ v : Fin n → ℝ, lp ⬝ᵥ v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v)))
    (hne : ∀ a, lp a ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk (companionAt B' o) (fun a => g * (if 0 < lp a then 1 else -1)))
    {z : Fin n → ℝ} (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lp ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a :=
  select_pass_cls hskew hup hconn hwild sd hF i0 hL hκ hlp hne hg hst hz

end DerivedModel

lemma compV_eq_companionAt (B : Mat n) (o : Equiv.Perm (Fin n)) (x y : Fin n) :
    compV B o x y = companionAt B o (o.symm x) (o.symm y) := by
  simp only [compV, companionAt, companion, relabel_apply, Equiv.apply_symm_apply, opos]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy, if_neg (fun h => hxy (o.symm.injective h))]
    by_cases hlt : (o.symm x : ℕ) < o.symm y
    · rw [if_pos hlt, if_pos (Fin.lt_def.2 hlt)]
    · rw [if_neg hlt, if_neg (fun h => hlt (Fin.lt_def.1 h))]

/-- The Perron vector of the algorithm (`χ_U(z, -) = λ₊`, positions) is a Perron vector of the
class for `μ = ρ` in the sense of `PerronFlip.lean` (vertices). -/
theorem isPerronVec_of_chi {B' : Mat n} {o : Equiv.Perm (Fin n)} {μ : ℝ} {lp z : Fin n → ℝ}
    (heig : ∀ v : Fin n → ℝ, lp ⬝ᵥ (toReal (reflProd (companionAt B' o + (companionAt B' o)ᵀ)
      simple) *ᵥ v) = μ * (lp ⬝ᵥ v))
    (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lp ⬝ᵥ v) :
    IsPerronVec B' o μ (fun x => z (o.symm x)) := by
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  set c := reflProd (U + Uᵀ) simple
  have hUc : toReal U * toReal c = -(toReal U)ᵀ := by
    rw [← toReal_mul, mul_reflProd_simple hU, toReal_neg, toReal_transpose]
  -- `(U + μ Uᵀ) z = 0`
  have hker : ∀ a, ∑ b, ((U a b : ℝ) + μ * U b a) * z b = 0 := by
    intro a
    have h1 := heig (Pi.single a 1)
    rw [← hz, ← hz] at h1
    simp only [chiR] at h1
    rw [mulVec_mulVec, hUc] at h1
    simp only [mulVec, dotProduct, neg_apply, transpose_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    have h2 : ∑ b, ((U a b : ℝ) + μ * U b a) * z b =
        ∑ b, z b * (U a b : ℝ) + μ * ∑ b, z b * (U b a : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h2]
    simp only [toReal, map_apply, Int.coe_castRingHom] at h1
    have h3 : ∑ x, z x * -((U a x : ℤ) : ℝ) = -∑ x, z x * ((U a x : ℤ) : ℝ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [h3] at h1
    linarith
  intro x
  rw [show (∑ y, ((compV B' o x y : ℝ) + μ * compV B' o y x) * z (o.symm y)) =
      ∑ b, ((U (o.symm x) b : ℝ) + μ * U b (o.symm x)) * z b from by
    rw [← Equiv.sum_comp o]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [compV_eq_companionAt, Equiv.symm_apply_apply, U]]
  exact hker _

/-- A Perron vector in positions: `(U + μ Uᵀ) z = 0` for `U = U(B', o)` and `z = y ∘ o`. -/
lemma perronVec_pos {B' : Mat n} {o : Equiv.Perm (Fin n)} {μ : ℝ} {y : Fin n → ℝ}
    (hy : IsPerronVec B' o μ y) :
    (toReal (companionAt B' o) + μ • (toReal (companionAt B' o))ᵀ) *ᵥ (fun a => y (o a)) = 0 := by
  funext a
  have h := hy (o a)
  rw [← Equiv.sum_comp o] at h
  simp only [compV_eq_companionAt, Equiv.symm_apply_apply] at h
  refine Eq.trans ?_ h
  simp only [mulVec, dotProduct, add_apply, smul_apply, transpose_apply, toReal, map_apply,
    Int.coe_castRingHom, smul_eq_mul]

/-- **The Perron vectors at an order form a line.** If the order `o` has a transport from `B⁰`
(e.g. any `o ∈ Λ(B')`, by `isTransport_of_inLambda`), the kernel of `X_O + ρ X_Oᵀ` is at most a
line: `(U + ρ Uᵀ) z = 0` makes `Uᵀ z` an eigenvector of `c_Uᵀ` for `ρ`, `c_U` is conjugate to `Φ`
by `L`, and `ρ` is a simple root of the Coxeter polynomial. -/
theorem perron_line {B0 B' : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) {o : Equiv.Perm (Fin n)} {L : Mat n}
    (hL : IsTransport B0 (companionAt B' o) L) {y y' : Fin n → ℝ}
    (hy : IsPerronVec B' o sd.ρ y) (hy' : IsPerronVec B' o sd.ρ y') (hy'0 : y' ≠ 0) :
    ∃ c : ℝ, y = c • y' := by
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  set c := reflProd (U + Uᵀ) simple
  -- `ρ` is a simple root of the characteristic polynomial of `c_Uᵀ`
  have hcox : coxeter B0 * L = L * c := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hU hL.1
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have hsimple : ((toReal c)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, show toReal c = c.map (Int.castRingHom ℝ) from rfl, charpoly_map,
      ← charpoly_eq_of_conj (det_isUnit_of_gram (companion_isUnitri _) hU hL.1) hcox]
    exact sd.simple
  -- `(U + ρ Uᵀ) z = 0` gives `c_Uᵀ (Uᵀ z) = ρ Uᵀ z`
  have hUc : (toReal c)ᵀ * (toReal U)ᵀ = -toReal U := by
    rw [← transpose_mul, ← toReal_mul, mul_reflProd_simple hU, toReal_neg, toReal_transpose,
      transpose_neg, transpose_transpose]
  have heig : ∀ w : Fin n → ℝ, IsPerronVec B' o sd.ρ w →
      (toReal c)ᵀ *ᵥ ((toReal U)ᵀ *ᵥ fun a => w (o a)) =
        sd.ρ • ((toReal U)ᵀ *ᵥ fun a => w (o a)) := by
    intro w hw
    have h := perronVec_pos hw
    rw [add_mulVec, smul_mulVec, add_eq_zero_iff_eq_neg] at h
    rw [mulVec_mulVec, hUc, neg_mulVec, h, neg_neg]
  -- `Uᵀ` is invertible
  have hdet : IsUnit ((toReal U)ᵀ).det := by
    rw [det_transpose, show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm,
      det_eq_one_of_unitri hU]; simp
  have hinj : ∀ v w : Fin n → ℝ, (toReal U)ᵀ *ᵥ v = (toReal U)ᵀ *ᵥ w → v = w := by
    intro v w h
    have := congrArg (fun x => ((toReal U)ᵀ)⁻¹ *ᵥ x) h
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] using this
  have hne : (toReal U)ᵀ *ᵥ (fun a => y' (o a)) ≠ 0 := by
    intro h0
    apply hy'0
    have h1 := hinj _ 0 (by rw [h0, mulVec_zero])
    funext x
    simpa using congrFun h1 (o.symm x)
  obtain ⟨t, ht⟩ := eq_smul_of_eigvec hsimple (heig y' hy') hne (heig y hy)
  refine ⟨t, ?_⟩
  have h1 := hinj _ (t • fun a => y' (o a)) (by rw [ht, mulVec_smul])
  funext x
  simpa using congrFun h1 (o.symm x)

/-- **Theorem `select`**(a), uniqueness (class level; no derived or cluster category): two orders
with the same winding numbers (e.g. two orders of `Λ(B')`) that both pass the `λ₊` test induce the
same orientation (are in the same class). The Perron vectors at an order form a line by
`perron_line`, and they are one-signed by `select_pass_cls`. -/
theorem select_unique_cls {m : ℕ} {B0 B' : Mat (m + 1)} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (hF : AxisFacts sd) (i0 : Fin (m + 1)) (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lp1 lp2 z1 z2 : Fin (m + 1) → ℝ}
    (hlp1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ v = κ1 * (ellP sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlp2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ v = κ2 * (ellP sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ * (lp1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ * (lp2 ⬝ᵥ v))
    (hne1 : ∀ a, lp1 a ≠ 0) (hne2 : ∀ a, lp2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1)
    (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lp1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lp2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lp1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lp2 ⬝ᵥ v) :
    SameOr B' o1 o2 := by
  have p1 := select_pass_cls hskew hup hconn hwild sd hF i0 hL1 hκ1 hlp1 hne1 hg1 hst1 hz1
  have p2 := select_pass_cls hskew hup hconn hwild sd hF i0 hL2 hκ2 hlp2 hne2 hg2 hst2 hz2
  have hP1 := (isPerronVec_of_chi heig1 hz1).smul (g1 : ℝ)
  have hP2 := (isPerronVec_of_chi heig2 hz2).smul (g2 : ℝ)
  have hgg2 : (g2 : ℝ) * g2 = 1 := by rcases hg2 with h | h <;> rw [h] <;> norm_num
  refine perron_unique (z' := (g2 : ℝ) • fun x => z2 (o2.symm x)) hB' hw
    (by linarith [sd.one_lt]) hP1 (fun x => by simpa using p1 (o1.symm x))
    (fun y hy => ?_) (fun x => by simpa using p2 (o2.symm x))
  have hz2ne : (fun x => z2 (o2.symm x)) ≠ 0 := fun h => by
    have h0 : z2 (o2.symm 0) = 0 := by simpa using congrFun h 0
    have := p2 (o2.symm 0); rw [h0, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨c, hc⟩ := perron_line hskew hup sd hL2 hy (isPerronVec_of_chi heig2 hz2) hz2ne
  refine ⟨c * g2, ?_⟩
  rw [hc]; funext x; simp only [Pi.smul_apply, smul_eq_mul]
  rw [show c * (g2 : ℝ) * ((g2 : ℝ) * z2 (o2.symm x)) = c * ((g2 : ℝ) * g2) * z2 (o2.symm x) by
    ring, hgg2, mul_one]

-- `D` and `C` are no longer used; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `select`**(a), uniqueness, with a cluster category `C` for `D` (not used any more:
the proof is `select_unique_cls`). -/
theorem select_unique {m : ℕ} {B0 B' : Mat (m + 1)} (D : DerivedModel B0) (C : D.ClusterModel)
    (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (hF : AxisFacts sd) (i0 : Fin (m + 1)) (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lp1 lp2 z1 z2 : Fin (m + 1) → ℝ}
    (hlp1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ v = κ1 * (ellP sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlp2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ v = κ2 * (ellP sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ * (lp1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ * (lp2 ⬝ᵥ v))
    (hne1 : ∀ a, lp1 a ≠ 0) (hne2 : ∀ a, lp2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1)
    (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lp1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lp2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lp1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lp2 ⬝ᵥ v) :
    SameOr B' o1 o2 :=
  select_unique_cls hskew hup hconn hwild sd hF i0 hB' hw hL1 hL2 hκ1 hκ2 hlp1 hlp2 heig1 heig2
    hne1 hne2 hg1 hg2 hst1 hst2 hz1 hz2

end QuiverMutation
