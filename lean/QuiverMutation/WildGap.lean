import QuiverMutation.WildPSD
import QuiverMutation.SpectralExists
import QuiverMutation.UGPattern

/-!
# A quantitative spectral gap for wild quivers

If the Cartan form of an upper labelled quiver `Q` is not positive semidefinite, the Coxeter polynomial has a
real root `r ≥ 1 + 1/231` (`coxRoot_ge_of_not_psd`). This is the sweep of `WildPSD.isWild_of_bil_neg` with an
explicit non-positive point: the pattern lemma (`UGPattern.pattern_lemma`, on the generalized Cartan matrix
`C = cartan Q`) gives a set `K` and integers `1 ≤ v_i ≤ 231` on `K` with `Σ_{i ∈ K} v_i C_ij ≤ -1` for `j ∈ K`.
Extending `v` by `0` off `K`, `y = v` satisfies, for `A(t) = tU + Uᵀ` (`U` the companion, `U + Uᵀ = C`),
`(A(t)ᵀ y)_j = (C y)_j + (t - 1)(Uᵀ y)_j ≤ (C y)_j + (t - 1) y_j ≤ 0` at `t = 1 + 1/231`
(on `K`: `≤ -1 + v_j/231`; off `K`: `y_j = 0` and `(C y)_j ≤ 0`), so `A(1 + 1/231)` is not positive
(`WildPSD.not_pos_of_cert`) and the sweep (`WildPSD.exists_singular`) finds `det A(r) = 0` with `r ≥ 1 + 1/231`.

Consequences for the dominant root:
* `not_psd_of_spectralData`: spectral data force an indefinite Cartan form (the positive eigenvector `y⁺` would be
  isotropic, hence in the radical, hence `0`), via `psdR_of_psd` (integer to real semidefiniteness);
* `SpectralData.rho_ge_gap`: `1 + 1/231 ≤ ρ` for every `SpectralData`;
* `spectral_exists_gap`: the `r` of `spectral_exists` satisfies `1 + 1/231 ≤ r`;
* `isWild_gap_of_not_psd`, `wild_gap`: a root of modulus `≥ 1 + 1/231` (the quantitative form of `IsWild`).
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ}

namespace WildGap

/-- The companion has nonpositive off-diagonal entries. -/
lemma isZ_companion {Q : Mat n} (hup : UpperLabelled Q) : WildPSD.IsZ (toReal (companion Q)) := by
  intro i j hij
  simp only [toReal, map_apply, companion, if_neg hij, Int.coe_castRingHom]
  split_ifs with h
  · have : (0 : ℝ) ≤ Q i j := by exact_mod_cast hup i j h
    push_cast; linarith
  · simp

/-- `U u > 0` for `u = U⁻¹ 𝟙 > 0`. -/
lemma exists_pos_companion {Q : Mat n} (hup : UpperLabelled Q) :
    ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (toReal (companion Q) *ᵥ u) i := by
  refine ⟨toReal (companionInv Q) *ᵥ fun _ => 1, fun i => ?_, fun i => ?_⟩
  · have : (1 : ℝ) ≤ (toReal (companionInv Q) *ᵥ fun _ => (1 : ℝ)) i := by
      simp only [mulVec, dotProduct, mul_one, toReal, map_apply, Int.coe_castRingHom]
      calc (1 : ℝ) = ((companionInv Q i i : ℤ) : ℝ) := by rw [companionInv_diag]; simp
        _ ≤ ∑ j, ((companionInv Q i j : ℤ) : ℝ) :=
          Finset.single_le_sum (f := fun j => ((companionInv Q i j : ℤ) : ℝ))
            (fun j _ => show (0 : ℝ) ≤ ((companionInv Q i j : ℤ) : ℝ) by
              exact_mod_cast companionInv_nonneg hup i j) (Finset.mem_univ i)
    linarith
  · have hUI : companion Q * companionInv Q = 1 := mul_eq_one_comm.1 (companionInv_mul Q)
    simp only [mulVec_mulVec, ← toReal_mul, hUI, toReal_one, one_mulVec]; norm_num

lemma cartan_symm' {Q : Mat n} (hskew : IsSkew Q) (i j : Fin n) : cartan Q i j = cartan Q j i := by
  unfold cartan
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), hskew i j, abs_neg]

lemma bil_eq_sum' (S : Mat n) (x y : Vec n) : bil S x y = ∑ i, ∑ j, x i * S i j * y j := by
  simp only [bil, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma companion_add_transpose {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) :
    toReal (companion Q) + (toReal (companion Q))ᵀ = toReal (cartan Q) := by
  rw [cartan_eq_companion_add hskew hup]; ext i j; simp [toReal]

end WildGap

open WildGap

/-- **The quantitative gap**: an indefinite Cartan form gives a real root `r ≥ 1 + 1/231` of the Coxeter
polynomial. -/
theorem coxRoot_ge_of_not_psd {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hnot : ∃ v : Vec n, bil (cartan Q) v v < 0) :
    ∃ r : ℝ, 1 + 1 / 231 ≤ r ∧ (coxPoly ℝ Q).IsRoot r := by
  classical
  set U := toReal (companion Q) with hUdef
  have hZ := isZ_companion hup
  obtain ⟨u, hu, hUu⟩ := exists_pos_companion hup
  -- the pattern witness
  have hGCM : UGFinite.GCM (cartan Q) :=
    ⟨fun i => by simp [cartan], fun i j hij => by simp only [cartan, if_neg hij]; exact neg_nonpos.2 (abs_nonneg _),
      fun i j => cartan_symm' hskew i j⟩
  have hnpsd : ¬ UGStrategy.PSDon (cartan Q) Finset.univ := by
    intro h
    obtain ⟨v, hv⟩ := hnot
    have h1 := h v (fun i hi => absurd (Finset.mem_univ i) hi)
    rw [bil_eq_sum'] at hv
    unfold UGFinite.Q at h1
    linarith
  obtain ⟨K, -, ⟨k, hk⟩, -, w, hw⟩ := UGPattern.pattern_lemma hGCM Finset.univ hnpsd
  set y : Fin n → ℝ := fun i => if i ∈ K then (w i : ℝ) else 0 with hydef
  have hy0 : ∀ i, 0 ≤ y i := fun i => by
    simp only [hydef]; split_ifs with h
    · have := hw.pos i h; exact_mod_cast (by omega : (0 : ℤ) ≤ w i)
    · exact le_rfl
  have hyk : 0 < y k := by
    simp only [hydef, if_pos hk]; have := hw.pos k hk; exact_mod_cast (by omega : (0 : ℤ) < w k)
  -- `(C y)_j` is the column sum of the witness
  have hCy : ∀ j, (toReal (cartan Q) *ᵥ y) j = ((∑ i ∈ K, w i * cartan Q i j : ℤ) : ℝ) := fun j => by
    simp only [mulVec, dotProduct, hydef, mul_ite, mul_zero, toReal, map_apply, Int.coe_castRingHom]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [cartan_symm' hskew j i]; ring
  -- `(Uᵀ y)_j ≤ y_j`
  have hUty : ∀ j, (Uᵀ *ᵥ y) j ≤ y j := fun j => by
    simp only [mulVec, dotProduct, transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hjj : U j j = 1 := by simp [hUdef, toReal, companion]
    rw [hjj, one_mul]
    have : ∑ i ∈ Finset.univ.erase j, U i j * y i ≤ 0 :=
      Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg (hZ i j (Finset.ne_of_mem_erase hi)) (hy0 i)
    linarith
  -- the certificate at `t₀ = 1 + 1/231`
  have hcert : ∀ j, ((WildPSD.Amat U (1 + 1 / 231))ᵀ *ᵥ y) j ≤ 0 := fun j => by
    have e : ((WildPSD.Amat U (1 + 1 / 231))ᵀ *ᵥ y) j = (toReal (cartan Q) *ᵥ y) j + 1 / 231 * (Uᵀ *ᵥ y) j := by
      rw [← companion_add_transpose hskew hup]
      simp only [WildPSD.Amat, transpose_add, transpose_smul, transpose_transpose, add_mulVec, smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hUdef]
      ring
    rw [e, hCy]
    have h1 := hUty j
    by_cases hj : j ∈ K
    · have hcol := hw.col j hj
      have hle : y j ≤ 231 := by
        simp only [hydef, if_pos hj]; exact_mod_cast hw.le j hj
      have : ((∑ i ∈ K, w i * cartan Q i j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hcol
      linarith
    · have hyj : y j = 0 := by simp only [hydef, if_neg hj]
      have hcol : ∑ i ∈ K, w i * cartan Q i j ≤ 0 := Finset.sum_nonpos fun i hi => by
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        exact mul_nonpos_of_nonneg_of_nonpos (by have := hw.pos i hi; omega) (hGCM.off i j hij)
      have : ((∑ i ∈ K, w i * cartan Q i j : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hcol
      rw [hyj] at h1
      linarith
  have hn0 : ¬ WildPSD.Pos (WildPSD.Amat U (1 + 1 / 231)) := WildPSD.not_pos_of_cert hy0 hyk hcert
  obtain ⟨T, hT, hTt⟩ := ((WildPSD.pos_large U hu hUu).and (eventually_gt_atTop (1 + 1 / 231 : ℝ))).exists
  obtain ⟨t, ht, hdet⟩ := WildPSD.exists_singular hZ (by norm_num) hTt hn0 hT
  exact ⟨t, ht, by rw [Polynomial.IsRoot, eval_coxPoly_eq_det hskew hup, hdet]⟩

/-- **Quantitative wildness**: a root of modulus at least `1 + 1/231`. -/
theorem isWild_gap_of_not_psd {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hnot : ∃ v : Vec n, bil (cartan Q) v v < 0) :
    ∃ μ : ℂ, (coxPoly ℂ Q).IsRoot μ ∧ 1 + 1 / 231 ≤ ‖μ‖ := by
  obtain ⟨r, hr, hroot⟩ := coxRoot_ge_of_not_psd hskew hup hnot
  refine ⟨r, isRoot_complex_of_real hroot, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hr

/-! ### Spectral data force an indefinite Cartan form -/

namespace WildGap

lemma dot_mulVec_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * A i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Integer to real semidefiniteness**: rounding `M x` for a large `M`. -/
lemma psdR_of_psd {C : Mat n} (h : ∀ v : Vec n, 0 ≤ bil C v v) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (toReal C *ᵥ x) := by
  by_contra hneg
  push Not at hneg
  set a := -(x ⬝ᵥ (toReal C *ᵥ x)) with ha
  have ha0 : 0 < a := by linarith
  set c : Fin n → Fin n → ℝ := fun i j => ((C i j : ℤ) : ℝ) with hc
  set S1 := ∑ i, ∑ j, |c i j| * (|x i| + |x j|)
  set S2 := ∑ i, ∑ j, |c i j|
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_ge ((S1 + S2 + 1) / a + 1)
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 ≤ (S1 + S2 + 1) / a := by
      apply div_nonneg _ ha0.le
      have : 0 ≤ S1 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (by positivity)
      linarith
    linarith
  have hMa : S1 + S2 + 1 ≤ M * a := by
    have := (div_le_iff₀ ha0).1 (show (S1 + S2 + 1) / a ≤ M by linarith)
    linarith
  set z : Vec n := fun i => ⌊(M : ℝ) * x i⌋
  set e : Fin n → ℝ := fun i => (z i : ℝ) - M * x i
  have he : ∀ i, |e i| ≤ 1 := fun i => by
    have h1 := Int.floor_le ((M : ℝ) * x i)
    have h2 := Int.lt_floor_add_one ((M : ℝ) * x i)
    rw [abs_le]; constructor <;> simp only [e, z] <;> linarith
  have hz : ∀ i, (z i : ℝ) = M * x i + e i := fun i => by simp only [e]; ring
  -- the form at `z`
  have hbil : ((bil C z z : ℤ) : ℝ) = ∑ i, ∑ j, ((M : ℝ) * x i + e i) * c i j * ((M : ℝ) * x j + e j) := by
    rw [bil_eq_sum']; push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hz i, hz j]
  have hterm : ∀ i j, ((M : ℝ) * x i + e i) * c i j * ((M : ℝ) * x j + e j) ≤
      (M : ℝ) ^ 2 * (x i * c i j * x j) + M * (|c i j| * (|x i| + |x j|)) + |c i j| := fun i j => by
    have e1 : |x i * c i j * e j| ≤ |x i| * |c i j| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (he j)
    have e2 : |e i * c i j * x j| ≤ |c i j| * |x j| := by
      rw [abs_mul, abs_mul]
      calc |e i| * |c i j| * |x j| ≤ 1 * |c i j| * |x j| := by gcongr; exact he i
        _ = |c i j| * |x j| := by ring
    have e3 : |e i * c i j * e j| ≤ |c i j| := by
      rw [abs_mul, abs_mul]
      calc |e i| * |c i j| * |e j| ≤ 1 * |c i j| * 1 := by gcongr <;> simp [he]
        _ = |c i j| := by ring
    have hM0 : (0 : ℝ) ≤ M := by linarith
    have := le_abs_self (x i * c i j * e j)
    have := le_abs_self (e i * c i j * x j)
    have := le_abs_self (e i * c i j * e j)
    nlinarith [mul_le_mul_of_nonneg_left e1 hM0, mul_le_mul_of_nonneg_left e2 hM0]
  have hsum : ((bil C z z : ℤ) : ℝ) ≤ (M : ℝ) ^ 2 * (-a) + M * S1 + S2 := by
    rw [hbil, ha, neg_neg, dot_mulVec_eq_sum]
    calc ∑ i, ∑ j, ((M : ℝ) * x i + e i) * c i j * ((M : ℝ) * x j + e j)
        ≤ ∑ i, ∑ j, ((M : ℝ) ^ 2 * (x i * c i j * x j) + M * (|c i j| * (|x i| + |x j|)) + |c i j|) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (M : ℝ) ^ 2 * ∑ i, ∑ j, x i * toReal C i j * x j + M * S1 + S2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, S1, S2, c, toReal, map_apply,
            Int.coe_castRingHom]
  have hneg' : (M : ℝ) ^ 2 * (-a) + M * S1 + S2 < 0 := by
    have h1 : (M : ℝ) * (S1 + S2 + 1) ≤ M * (M * a) := mul_le_mul_of_nonneg_left hMa (by linarith)
    have h2 : S2 ≤ M * S2 := le_mul_of_one_le_left hS2 hM1
    nlinarith
  have := h z
  have : (0 : ℝ) ≤ ((bil C z z : ℤ) : ℝ) := by exact_mod_cast this
  linarith

end WildGap

/-- **Spectral data force an indefinite Cartan form.** If the Cartan form were semidefinite, the positive
eigenvector `y⁺` of `Φ` (eigenvalue `ρ > 1`) would be isotropic (`ρ s = -s` for `s = y⁺ᵀ U y⁺`), hence in the
radical, so `U y⁺ = -Uᵀ y⁺ = ρ U y⁺` and `y⁺ = 0`. -/
theorem not_psd_of_spectralData {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) :
    ∃ v : Vec n, bil (cartan B) v v < 0 := by
  by_contra hno
  push Not at hno
  set U := toReal (companion B) with hUdef
  set C := toReal (cartan B) with hCdef
  set y := sd.yp
  have hpsd : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (C *ᵥ x) := WildGap.psdR_of_psd hno
  have hCU : C = U + Uᵀ := (companion_add_transpose hskew hup).symm
  have hCs : Cᵀ = C := by rw [hCU, transpose_add, transpose_transpose, add_comm]
  have hUΦ : U * toReal (coxeter B) = -Uᵀ := by
    rw [hUdef, ← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose]
  have hρ1 := sd.one_lt
  -- `ρ U y = -Uᵀ y`
  have hE : sd.ρ • (U *ᵥ y) = -(Uᵀ *ᵥ y) := by
    have := congrArg (U *ᵥ ·) sd.yp_eig
    simp only [mulVec_mulVec, hUΦ, neg_mulVec, mulVec_smul] at this
    exact this.symm
  have hsym : ∀ x w : Fin n → ℝ, x ⬝ᵥ (C *ᵥ w) = w ⬝ᵥ (C *ᵥ x) := fun x w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hCs, dotProduct_comm]
  have hUt : y ⬝ᵥ (Uᵀ *ᵥ y) = y ⬝ᵥ (U *ᵥ y) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  -- `y` is isotropic
  have hs : y ⬝ᵥ (U *ᵥ y) = 0 := by
    have := congrArg (y ⬝ᵥ ·) hE
    simp only [dotProduct_smul, dotProduct_neg, hUt, smul_eq_mul] at this
    nlinarith
  have hq : y ⬝ᵥ (C *ᵥ y) = 0 := by
    rw [hCU, add_mulVec, dotProduct_add, hUt, hs, add_zero]
  -- isotropic vectors of a semidefinite form are in the radical
  set g := (C *ᵥ y) ⬝ᵥ (C *ᵥ y) with hg
  set κ := (C *ᵥ y) ⬝ᵥ (C *ᵥ (C *ᵥ y)) with hκ
  have hκ0 : 0 ≤ κ := hpsd _
  have hexp : ∀ t : ℝ, (y + t • (C *ᵥ y)) ⬝ᵥ (C *ᵥ (y + t • (C *ᵥ y))) = 2 * t * g + t ^ 2 * κ := fun t => by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hq, hsym y (C *ᵥ y)]
    rw [dotProduct_comm (C *ᵥ y) (C *ᵥ y)]
    simp only [hg, hκ]
    ring_nf
  have hg0 : g = 0 := by
    have hg' : 0 ≤ g := by
      simp only [hg, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h := hpsd (y + (-g / (κ + 1)) • (C *ᵥ y))
    rw [hexp] at h
    have hk1 : 0 < κ + 1 := by linarith
    have : 2 * (-g / (κ + 1)) * g + (-g / (κ + 1)) ^ 2 * κ = -g ^ 2 * (κ + 2) / (κ + 1) ^ 2 := by
      field_simp; ring
    rw [this] at h
    have h2 : 0 ≤ -g ^ 2 * (κ + 2) := by
      have := mul_nonneg h (sq_nonneg (κ + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith [sq_nonneg g]
  have hCy : C *ᵥ y = 0 := by
    funext i
    have h0 : ∑ j, (C *ᵥ y) j * (C *ᵥ y) j = 0 := hg0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((C *ᵥ y) j))).1 h0 i
      (Finset.mem_univ i)
    simpa using this
  -- so `U y = 0`, so `y = 0`
  have hUy : U *ᵥ y = 0 := by
    have h1 : U *ᵥ y + Uᵀ *ᵥ y = 0 := by rw [← add_mulVec, ← hCU, hCy]
    have h2 : (sd.ρ - 1) • (U *ᵥ y) = 0 := by
      rw [sub_smul, hE, one_smul]
      rw [eq_neg_of_add_eq_zero_right h1]; simp
    exact (smul_eq_zero.1 h2).resolve_left (by linarith)
  have hy0 : y = 0 := by
    have : toReal (companionInv B) *ᵥ (U *ᵥ y) = y := by
      rw [mulVec_mulVec, hUdef, ← toReal_mul, companionInv_mul, toReal_one, one_mulVec]
    rw [← this, hUy, mulVec_zero]
  have := sd.yp_pos ⟨0, by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd sd.isRoot (by simp [coxPoly, Matrix.charpoly_isEmpty])
    · exact h⟩
  rw [show sd.yp = y from rfl, hy0] at this
  simp at this

/-- **The gap for the dominant root**: `1 + 1/231 ≤ ρ` for all spectral data. -/
theorem SpectralData.rho_ge_gap {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) :
    1 + 1 / 231 ≤ sd.ρ := by
  obtain ⟨μ, hμ, hle⟩ := isWild_gap_of_not_psd hskew hup (not_psd_of_spectralData hskew hup sd)
  exact hle.trans (sd.maximal μ hμ)

/-- **The gap for `spectral_exists`**: the spectral radius of a connected wild quiver is at least `1 + 1/231`. -/
theorem spectral_exists_gap {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) : ∃ r : ℝ, 1 + 1 / 231 ≤ r ∧ SpecOut B r ∧ PosEig B r := by
  obtain ⟨r, -, hr, hP⟩ := spectral_exists hskew hup hconn hwild
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  obtain ⟨μ, hμ, hle⟩ := isWild_gap_of_not_psd hskew hup (not_psd_of_spectralData hskew hup sd)
  exact ⟨r, hle.trans (specOut_le hr μ hμ), hr, hP⟩

/-- **Quantitative wildness**: a connected wild quiver has a root of modulus at least `1 + 1/231`. -/
theorem wild_gap {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) : ∃ μ : ℂ, (coxPoly ℂ B).IsRoot μ ∧ 1 + 1 / 231 ≤ ‖μ‖ := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  exact isWild_gap_of_not_psd hskew hup (not_psd_of_spectralData hskew hup sd)

end QuiverMutation
