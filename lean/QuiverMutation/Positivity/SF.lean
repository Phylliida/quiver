import QuiverMutation.Positivity.Psi2

/-!
# Rank 2 with single-factor data (`SF`)

Data `(m_i/t_i)·Li_{t_i e_i}` on the two axes, form `β = B 0 1 ≠ 0`. Change of lattice `ι : f_i ↦ t_i e_i`
(`pullB B ι = λ·B₁`, `λ = t₀t₁|β|`, `B₁ = ±[[0,1],[-1,0]]`), scaling `σ` to `K = gcsd(B₁, P·Li, Q·Li)`
(`k_walls`), push forward, and integrality (`zeroPart_int`, `posMod_of_int`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

/-- Single-factor data with multiplicities. -/
def sfData (t m : Fin 2 → ℕ) : Fin 2 → ℕ → ℕ := fun i s => if s = t i then m i else 0

lemma posRay_sf {n : ℕ} (v : Fin n →₀ ℕ) {t : ℕ} (m N : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) :
    posRay v (fun s => if s = t then m else 0) N = ((m : ℚ) / t) • liH (t • v) := by
  rw [posRay, Finset.sum_eq_single t]
  · rw [if_pos rfl]
  · intro s _ hs; rw [if_neg hs]; simp
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨ht, htN⟩) h

lemma posRay_sfData {n : ℕ} (v : Fin n →₀ ℕ) (t m : Fin 2 → ℕ) (i : Fin 2) (N : ℕ) (ht : 1 ≤ t i)
    (htN : t i ≤ N) : posRay v (sfData t m i) N = ((m i : ℚ) / t i) • liH (t i • v) :=
  posRay_sf v (m i) N ht htN

/-- The unimodular sign matrix. -/
def sgnB (σ : ℤ) : Mat 2 := fun i j => if i = 0 ∧ j = 1 then σ else if i = 1 ∧ j = 0 then -σ else 0

lemma isSkew_sgnB (σ : ℤ) : IsSkew (sgnB σ) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [sgnB]

/-- `ι : f_i ↦ t_i e_i`. -/
noncomputable def iotaT (t : Fin 2 → ℕ) : Fin 2 → (Fin 2 →₀ ℕ) := fun i => t i • eb i

lemma iotaT_ne {t : Fin 2 → ℕ} (ht : ∀ i, 1 ≤ t i) : ∀ i, iotaT t i ≠ 0 := by
  intro i h
  have := congrArg (fun x => x i) h
  simp [iotaT, eb] at this
  have := ht i; omega

lemma pullB_iota {B : Mat 2} (hB : IsSkew B) (t : Fin 2 → ℕ) :
    pullB B (iotaT t) = ((t 0 * t 1 * (B 0 1).natAbs : ℕ) : ℤ) • sgnB (B 0 1).sign := by
  have b00 : B 0 0 = 0 := by have := hB 0 0; linarith
  have b11 : B 1 1 = 0 := by have := hB 1 1; linarith
  have b10 : B 1 0 = -B 0 1 := hB 0 1
  have hs : |B 0 1| * (B 0 1).sign = B 0 1 := by
    rw [mul_comm]; exact Int.sign_mul_abs (B 0 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pullB, iotaT, sgnB, om, Fin.sum_univ_two, eb, b00, b11, b10, Int.natCast_natAbs] <;>
    first
    | linear_combination (↑(t 0) * ↑(t 1) : ℤ) * hs
    | linear_combination (-(↑(t 0) * ↑(t 1)) : ℤ) * hs

variable {B : Mat 2} (hB : IsSkew B)

lemma eqUpTo_pushPS {j k : ℕ} {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) {F F' : PS j} {d : ℕ}
    (h : EqUpTo d F F') : EqUpTo d (pushPS hv F) (pushPS hv F') := by
  intro b hb
  rw [coeff_pushPS, coeff_pushPS]
  refine Finset.sum_congr rfl fun x hx => h x ?_
  rw [← (mem_fib hv).1 hx] at hb
  exact (tdeg_le_pushE hv x).trans hb

include hB in
/-- Integrality of `gcsd` with single-factor data. -/
lemma intG_gcsd_sf {t m : Fin 2 → ℕ} (ht : ∀ i, 1 ≤ t i) {N : ℕ} (htN : ∀ i, t i ≤ N)
    (hβ : B 0 1 ≠ 0) (D : ℕ) : IntG D (gcsd hB (sfData t m) N).val := by
  have hti : ∀ i, (t i • eb i : Fin 2 →₀ ℕ) ≠ 0 := iotaT_ne ht
  have hX : ∀ i, IntG D (liU hB (t i • eb i) ((m i : ℚ) / t i)).val := fun i =>
    intG_liU hB (hti i) _ (fun mm => by
      rw [pair_nsmul, pair_eb]
      have : (t i : ℚ) ≠ 0 := by exact_mod_cast (show t i ≠ 0 by have := ht i; omega)
      rw [show (m i : ℚ) / t i * ((t i * mm i : ℤ) : ℚ) = ((m i * mm i : ℤ) : ℚ) by
        push_cast; field_simp]
      exact int_mem_ZZ _) D
  have hθ : ThetaD B (Sall 2) AddClosed.sall (gcsd hB (sfData t m) N) =
      ((m 0 : ℚ) / t 0) • liH (t 0 • eb 0) + ((m 1 : ℚ) / t 1) • liH (t 1 • eb 1) := by
    rw [gcsd_thetaD, posTheta, Fin.sum_univ_two, posRay_sfData _ t m 0 N (ht 0) (htN 0),
      posRay_sfData _ t m 1 N (ht 1) (htN 1)]
  rcases lt_or_gt_of_ne hβ with h | h
  · have hb : 0 < B 1 0 := by rw [hB 0 1]; linarith
    have e := thetaD_injective AddClosed.sall zero_not_mem_sall hB (gcsd_mem hB _ N)
      ((G B _ _).mul_mem (liU_mem hB (t 1 • eb 1) ((m 1 : ℚ) / t 1)) (liU_mem hB (t 0 • eb 0) _))
      (by rw [hθ, thetaD_prod2 hB (i := 1) (j := 0) (by decide) hb (ht 1) (ht 0), add_comm])
    rw [e]
    exact intG_units_mul (liU_mem hB _ _) (hX 1) (hX 0)
  · have e := thetaD_injective AddClosed.sall zero_not_mem_sall hB (gcsd_mem hB _ N)
      ((G B _ _).mul_mem (liU_mem hB (t 0 • eb 0) ((m 0 : ℚ) / t 0)) (liU_mem hB (t 1 • eb 1) _))
      (by rw [hθ, thetaD_prod2 hB (i := 0) (j := 1) (by decide) h (ht 0) (ht 1)])
    rw [e]
    exact intG_units_mul (liU_mem hB _ _) (hX 0) (hX 1)

lemma sgnB_01 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : sgnB σ 0 1 = 1 ∨ sgnB σ 0 1 = -1 := by
  simpa [sgnB] using hσ

/-- **SF**: walls of rank-2 generalized CSDs with single-factor data are positive mod `d`. -/
theorem sf_walls {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) (hβ : B 0 1 ≠ 0) {t m : Fin 2 → ℕ}
    (ht : ∀ i, 1 ≤ t i) {N : ℕ} (htN : ∀ i, t i ≤ N) : Rank2Walls d B hB (sfData t m) N := by
  classical
  intro w hw y hy hyw
  by_cases hw0 : w = eb 0
  · subst hw0; exact posMod_basis hB _ _ d 0 hy hyw
  by_cases hw1 : w = eb 1
  · subst hw1; exact posMod_basis hB _ _ d 1 hy hyw
  have hι := iotaT_ne ht
  set ι := iotaT t
  set lam := t 0 * t 1 * (B 0 1).natAbs with hlamdef
  have hlam : 1 ≤ lam := by
    have h0 := ht 0; have h1 := ht 1
    have h2 : 0 < (B 0 1).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hβ)
    show 0 < lam
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h2
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (show lam ≠ 0 by omega)
  set B₁ := sgnB (B 0 1).sign
  have hB₁ : IsSkew B₁ := isSkew_sgnB _
  have h01 : B₁ 0 1 = 1 ∨ B₁ 0 1 = -1 := sgnB_01 (by
    rcases lt_or_gt_of_ne hβ with h | h
    · right; exact Int.sign_eq_neg_one_of_neg h
    · left; exact Int.sign_eq_one_of_pos h)
  have hBeq : pullB B ι = (lam : ℤ) • B₁ := pullB_iota hB t
  have hB'' := isSkew_pullB (v := ι) hB
  -- the element `E'`
  set Θ' : PS 2 := ((m 0 : ℚ) / t 0) • liH (eb 0) + ((m 1 : ℚ) / t 1) • liH (eb 1)
  have hΘs : SuppIn (Sall 2) Θ' := fun a ha _ => ha
  have hΘ0 : coeff 0 Θ' = 0 := by
    simp only [Θ']; rw [map_add, coeff_smul, coeff_smul, liH_coeff_zero, liH_coeff_zero]; ring
  obtain ⟨E', hE', hθE'⟩ := thetaD_surjective AddClosed.sall zero_not_mem_sall hB'' hΘs hΘ0
  have him0 := zero_not_mem_image hι (zero_not_mem_sall (n := 2))
  have himS : pushE ι '' Sall 2 ⊆ Sall 2 := by
    rintro _ ⟨x, hx, rfl⟩; exact fun h => hx ((pushE_eq_zero_iff hι x).1 h)
  have hpm := pushU_mem hι hB AddClosed.sall ⟨E', hE'⟩
  have hpush : gcsd hB (sfData t m) N = pushU hι hB AddClosed.sall ⟨E', hE'⟩ := by
    refine thetaD_injective AddClosed.sall zero_not_mem_sall hB (gcsd_mem hB _ N) (G_mono _ _ himS hpm) ?_
    rw [← ThetaD_mono AddClosed.sall zero_not_mem_sall hB (addClosed_image AddClosed.sall) him0 himS hpm,
      ThetaD_pushU hι hB AddClosed.sall zero_not_mem_sall, gcsd_thetaD, posTheta, Fin.sum_univ_two]
    rw [show ((⟨E', hE'⟩ : G (pullB B ι) (Sall 2) AddClosed.sall) : (OpFam 2)ˣ) = E' from rfl, hθE']
    rw [posRay_sfData _ t m 0 N (ht 0) (htN 0), posRay_sfData _ t m 1 N (ht 1) (htN 1), map_add,
      map_smul, map_smul, pushPS_liH hι (eb_ne_zero 0), pushPS_liH hι (eb_ne_zero 1), pushE_eb, pushE_eb]
    rfl
  -- the wall of `E` is the pushed wall of `E'`
  set H := zeroPart (pullB B ι) (Sall 2) AddClosed.sall (pullZ ι y) E'
  have hH : H ∈ G (pullB B ι) (Sall 2) AddClosed.sall :=
    G_mono _ _ (fun _ h => h.1) (zeroPart_mem AddClosed.sall zero_not_mem_sall hB'' _ hE')
  have hWE : zeroPart B (Sall 2) AddClosed.sall y (gcsd hB (sfData t m) N) =
      pushU hι hB AddClosed.sall ⟨H, hH⟩ := by
    rw [hpush, ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB (addClosed_image AddClosed.sall) him0
      himS y hpm, zeroPart_pushU hι hB AddClosed.sall zero_not_mem_sall y ⟨E', hE'⟩]
  have hlogWE : logG B (pushU hι hB AddClosed.sall ⟨H, hH⟩).val = pushPS hι (logG (pullB B ι) H.val) := by
    rw [pushU_val]
    exact logG_expG hB (addClosed_image AddClosed.sall) (pushLog_coeff_zero hι hB _ hH)
      (pushLog_supp hι hB _ hH)
  -- scaling
  have hE'1 : E' ∈ G ((lam : ℤ) • B₁) (Sall 2) AddClosed.sall := by rw [← hBeq]; exact hE'
  have hθE'1 : ThetaD ((lam : ℤ) • B₁) (Sall 2) AddClosed.sall E' = Θ' := by rw [← hBeq]; exact hθE'
  set P := m 0 * t 1 * (B 0 1).natAbs
  set Q := m 1 * t 0 * (B 0 1).natAbs
  have hK : scaleU lam E' = gcsd hB₁ (kData P Q) 1 := by
    refine thetaD_injective AddClosed.sall zero_not_mem_sall hB₁ (scaleU_mem hlam hE'1)
      (gcsd_mem hB₁ _ 1) ?_
    rw [thetaD_scaleU hB₁ hlam AddClosed.sall zero_not_mem_sall hE'1, hθE'1, gcsd_thetaD, posTheta,
      Fin.sum_univ_two]
    have e0 : kData P Q 0 = fun s => if s = 1 then P else 0 := by funext s; simp [kData]
    have e1 : kData P Q 1 = fun s => if s = 1 then Q else 0 := by funext s; simp [kData]
    rw [e0, e1, posRay_mult, posRay_mult, smul_add, smul_smul, smul_smul]
    have h0 : (t 0 : ℚ) ≠ 0 := by exact_mod_cast (show t 0 ≠ 0 by have := ht 0; omega)
    have h1 : (t 1 : ℚ) ≠ 0 := by exact_mod_cast (show t 1 ≠ 0 by have := ht 1; omega)
    congr 2
    · simp only [P, hlamdef]; push_cast; field_simp
    · simp only [Q, hlamdef]; push_cast; field_simp
  have hHB : zeroPart (pullB B ι) (Sall 2) AddClosed.sall (pullZ ι y) E' =
      zeroPart ((lam : ℤ) • B₁) (Sall 2) AddClosed.sall (pullZ ι y) E' := by rw [hBeq]
  have hH1 : H ∈ G ((lam : ℤ) • B₁) (Sall 2) AddClosed.sall := by rw [← hBeq]; exact hH
  have hsH : scaleU lam H = zeroPart B₁ (Sall 2) AddClosed.sall (pullZ ι y) (gcsd hB₁ (kData P Q) 1) := by
    rw [← hK]
    show scaleU lam (zeroPart (pullB B ι) (Sall 2) AddClosed.sall (pullZ ι y) E') = _
    rw [hHB, zeroPart_scaleU hB₁ hlam AddClosed.sall zero_not_mem_sall _ hE'1]
  have hlogH : logG (pullB B ι) H.val = (1 / (lam : ℚ)) • logG B₁ (scaleU lam H).val := by
    rw [logG_scaleU hB₁ hlam hH1, smul_smul, one_div, inv_mul_cancel₀ hlamQ, one_smul, hBeq]
  -- the direction `w''`
  have hw0' := (interior_of_prim hw hw0 hw1).1
  have hw1' := (interior_of_prim hw hw0 hw1).2
  set x'' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t 1 * w 0, t 0 * w 1]
  have hx''0 : x'' ≠ 0 := by
    intro h; have := congrArg (fun x => x 0) h
    simp [x''] at this
    rcases this with h' | h'
    · have := ht 1; omega
    · exact hw0' h'
  have hpz : ∀ k, pullZ ι y k = t k * y k := fun k => by
    simp only [pullZ, ι, iotaT, zval_nsmul, zval_eb', nsmul_eq_mul]
  have hzx : zval (pullZ ι y) x'' = 0 := by
    rw [zval2, hpz, hpz]
    simp only [x'', Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zval2] at hyw
    push_cast
    linear_combination (↑(t 0) * ↑(t 1) : ℝ) * hyw
  obtain ⟨w'', hw'', M'', hM''⟩ := exists_prim hx''0
  have hM0 : M'' ≠ 0 := by rintro rfl; simp at hM''; exact hx''0 hM''
  have hzw'' : zval (pullZ ι y) w'' = 0 := by
    rw [hM'', zval_nsmul] at hzx
    exact (smul_eq_zero.1 hzx).resolve_left hM0
  have hgen'' : GenZ (pullZ ι y) w'' := by
    intro c hc
    set c' : Fin 2 → ℤ := fun k => c k * t k
    have hc' : zvalZ y c' = 0 := by
      rw [← hc]; simp only [zvalZ, Fin.sum_univ_two, c', hpz]; push_cast; ring
    obtain ⟨k, mm, hk, he⟩ := hy c' hc'
    refine ⟨k * t 0 * t 1, mm * M'', ?_, funext fun i => ?_⟩
    · have := ht 0; have := ht 1; positivity
    · have e0 := congrFun he 0
      have e1 := congrFun he 1
      have x0 := congrArg (fun x => x 0) hM''
      have x1 := congrArg (fun x => x 1) hM''
      simp only [x'', Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finsupp.smul_apply, smul_eq_mul] at x0 x1
      simp only [Pi.smul_apply, smul_eq_mul, c', toL] at e0 e1 ⊢
      fin_cases i
      · simp only [Fin.zero_eta]
        have : ((t 1 * w 0 : ℕ) : ℤ) = M'' * w'' 0 := by exact_mod_cast x0
        push_cast at this
        linear_combination (↑(t 1) : ℤ) * e0 + mm * this
      · simp only [Fin.mk_one]
        have : ((t 0 * w 1 : ℕ) : ℤ) = M'' * w'' 1 := by exact_mod_cast x1
        push_cast at this
        linear_combination (↑(t 0) : ℤ) * e1 + mm * this
  -- positivity of the `K`-wall
  have hKw := k_walls hd hQ hB₁ h01 P Q w'' hw'' (pullZ ι y) hgen'' hzw''
  obtain ⟨cK, NK, hcK⟩ := eqUpTo_of_posMod hB₁ (G_mono _ _ (fun _ h => h.1)
    (zeroPart_mem AddClosed.sall zero_not_mem_sall hB₁ _ (gcsd_mem hB₁ _ 1))) hKw
  have hlogH' : EqUpTo d (logG (pullB B ι) H.val) ((1 / (lam : ℚ)) • posRay w'' cK NK) := by
    rw [hlogH, hsH]; exact hcK.smul _
  -- push forward
  have hpw : Par w (pushE ι w'') := hy.par (by rw [← zval_pullZ]; exact hzw'')
  have hpw0 : pushE ι w'' ≠ 0 := fun h => hw''.1 ((pushE_eq_zero_iff hι w'').1 h)
  obtain ⟨M, hM⟩ := hw.2 _ hpw0 hpw
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hM; exact absurd hM hpw0
    · exact h
  have hlogW : EqUpTo d (logG B (zeroPart B (Sall 2) AddClosed.sall y (gcsd hB (sfData t m) N)).val)
      ((1 / (lam : ℚ)) • posRay w (fun u => if M ∣ u then M * cK (u / M) else 0) (NK * M)) := by
    rw [hWE, hlogWE, ← posRay_dir_smul _ _ _ hM1, ← hM, ← pushPS_posRay hι hw''.1, ← map_smul]
    exact eqUpTo_pushPS hι hlogH'
  -- integrality and conclusion
  have hWray : zeroPart B (Sall 2) AddClosed.sall y (gcsd hB (sfData t m) N) ∈
      G B (raySet (Sall 2) w) (AddClosed.sall.ray w) :=
    G_mono _ _ (fun a (ha : a ∈ Szero y (Sall 2)) => (⟨ha.1, ha.1, hy.par ha.2⟩ : a ∈ raySet (Sall 2) w))
      (zeroPart_mem AddClosed.sall zero_not_mem_sall hB y (gcsd_mem hB _ N))
  have hI := zeroPart_int hB AddClosed.sall zero_not_mem_sall y (gcsd_mem hB (sfData t m) N)
    (intG_gcsd_sf hB (m := m) ht htN hβ d)
  obtain ⟨mw, hmw⟩ := exists_pair_one_two hw
  exact posMod_of_int hB hw hmw hWray hI hlam hlogW

end QuiverMutation.Positivity
