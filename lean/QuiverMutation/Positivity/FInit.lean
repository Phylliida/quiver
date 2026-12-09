import QuiverMutation.Positivity.ValAt

/-!
# Initial-seed mutation of `F`-polynomials (cluster side) and the identification `thetaF = F`

* `cluster_identity`: for `F0 = F_{l;k::q}^{B0}`, `F1 = F_{l;q}^{μ_k B0}`, `μ = g_{l;k::q}`, `c = [μ_k]₊`:
  `relC_c(F1) · y^{q'} = Ψ_μ(F0) · y^{p}` for some `p, q'` with disjoint supports (from the separation formula
  for both patterns and `FK.transp_clusOf` for `[k]`, specialised at `x_k = 1 + y_k`, `x_i = 1`).
* `thetaF_gvec`: **`thetaF B0 (g_{l;ks}) = F_{l;ks}`** (as power series).
-/

namespace QuiverMutation.Positivity

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries

variable {n : ℕ}

/-! ### Integer polynomials as power series -/

/-- `ℤ[y] → ℚ[[y]]`. -/
noncomputable def fpsHom : MvPolynomial (Fin n) ℤ →+* PS n :=
  (MvPolynomial.coeToMvPowerSeries.ringHom).comp (MvPolynomial.map (Int.castRingHom ℚ))

lemma coeff_fpsHom (P : MvPolynomial (Fin n) ℤ) (a : Fin n →₀ ℕ) :
    coeff a (fpsHom P) = ((MvPolynomial.coeff a P : ℤ) : ℚ) := by
  simp [fpsHom, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_map]

lemma fpsHom_X (j : Fin n) : fpsHom (MvPolynomial.X j) = (X j : PS n) := by
  simp [fpsHom, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-! ### The operators `Ψ_m` on power series -/

section PsiOps

variable {B : Mat n} (hB : IsSkew B) (k : Fin n)

lemma ym_eb (k : Fin n) : ym (eb k) = (X k : PS n) := rfl

lemma U_mul (m m' : Wt n) :
    (PsiK hB k).val (m + m') 1 = (PsiK hB k).val m 1 * (PsiK hB k).val m' 1 := by
  have := (show IsGElt _ _ _ from PsiK_mem hB k).mult m m' 1 1
  rwa [one_mul] at this

lemma U_zero : (PsiK hB k).val 0 1 = 1 := by
  rw [U_PsiK_nat hB k 0 (c := 0) (by simp)]; simp

lemma iK_U (m : Wt n) : iK ((PsiK hB k).val m 1) = ((uK k ^ m k : (KF n)ˣ) : KF n) := by
  rcases Int.eq_nat_or_neg (m k) with ⟨c, hc | hc⟩
  · rw [U_PsiK_nat hB k m hc, hc, map_pow, ym_eb]; simp [uK]
  · have h1 := U_mul hB k m (-m)
    rw [add_neg_cancel, U_zero, U_PsiK_nat hB k (-m) (c := c) (by simp [hc])] at h1
    have h2 := congrArg iK h1
    rw [map_one, map_mul, map_pow, ym_eb] at h2
    rw [hc, zpow_neg, Units.val_inv_eq_inv_val, zpow_natCast, Units.val_pow_eq_pow_val]
    simp only [uK, Units.val_mk0]
    exact eq_inv_of_mul_eq_one_left h2.symm

/-- `Ψ_0` as a ring endomorphism. -/
noncomputable def psi0 : PS n →+* PS n where
  toFun F := (PsiK hB k).val 0 F
  map_one' := U_zero hB k
  map_mul' F G := by
    have := (show IsGElt _ _ _ from PsiK_mem hB k).mult 0 0 F G
    rwa [add_zero] at this
  map_zero' := map_zero _
  map_add' F G := map_add _ F G

lemma psi_eq_U_mul (m : Wt n) (F : PS n) : (PsiK hB k).val m F = (PsiK hB k).val m 1 * psi0 hB k F := by
  have := (show IsGElt _ _ _ from PsiK_mem hB k).mult m 0 1 F
  rwa [add_zero, one_mul] at this

lemma psi0_X (j : Fin n) : psi0 hB k (X j) = X j * (PsiK hB k).val (bsh B (eb j)) 1 := by
  have := (show IsGElt _ _ _ from PsiK_mem hB k).tfix 0 (eb j) 1
  rw [mul_one, zero_add] at this
  exact this

lemma bsh_eb_k (j : Fin n) : bsh B (eb j) k = B k j := by
  rw [bsh_apply_k]
  simp [om, eb, Finsupp.single_apply]

lemma coeff_zero_psi (m : Wt n) (F : PS n) : coeff 0 ((PsiK hB k).val m F) = coeff 0 F := by
  have h := (show IsGElt _ _ _ from PsiK_mem hB k).unip m 0 F (DegGe.of_zero F)
  by_contra hne
  have := h 0 (by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    exact sub_ne_zero.2 (Ne.symm hne))
  simp at this

/-- The substituted variables `y_j (1 + y_k)^{b_kj}`. -/
noncomputable def sv (j : Fin n) : KF n := iK (X j) * ((uK k ^ B k j : (KF n)ˣ) : KF n)

lemma aeval_sv (P : MvPolynomial (Fin n) ℤ) : MvPolynomial.aeval (sv (B := B) k) P = iK (psi0 hB k (fpsHom P)) := by
  have : (MvPolynomial.aeval (sv (B := B) k)).toRingHom = iK.comp ((psi0 hB k).comp fpsHom) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, RingHom.comp_apply, fpsHom_X,
        psi0_X, map_mul, iK_U, bsh_eb_k, sv]
  exact congrArg (fun f => f P) this

end PsiOps

/-! ### Monomials in `KF` -/

lemma ym_eq_prod (a : Fin n →₀ ℕ) : ym a = ∏ i, (X i : PS n) ^ a i := by
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one]
  rw [Finsupp.univ_sum_single]

lemma yK_def (h : Vec n) : yK h = ((∏ j, yU j ^ h j : (KF n)ˣ) : KF n) := rfl

lemma iK_ym (a : Fin n →₀ ℕ) : iK (ym a) = yK (fun i => (a i : ℤ)) := by
  rw [ym_eq_prod, map_prod, yK_def, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, zpow_natCast, Units.val_pow_eq_pow_val]; rfl

/-- The monomial map `h ↦ y^h` into the units of `KF`. -/
noncomputable def ymU : (Fin n → ℤ) →+ Additive (KF n)ˣ where
  toFun h := Additive.ofMul (∏ j, yU j ^ h j)
  map_zero' := by simp
  map_add' h h' := by
    rw [← ofMul_mul]; congr 1
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

lemma ymU_sum (s : Finset (Fin n)) (b : Fin n → ℕ) (w : Fin n → Fin n → ℤ) :
    ∏ j ∈ s, (Additive.toMul (ymU (w j))) ^ b j = Additive.toMul (ymU (∑ j ∈ s, (b j : ℤ) • w j)) := by
  rw [map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zsmul, toMul_zsmul, zpow_natCast]

section Wv

variable (B : Mat n) (k : Fin n)

/-- The exponent vectors of the mutated variables `y'_k = y_k⁻¹`, `y'_j = y_j y_k^{[b_kj]₊}`. -/
def wexp (j : Fin n) : Fin n → ℤ :=
  if j = k then -Pi.single k 1 else Pi.single j 1 + pos (B k j) • Pi.single k 1

/-- The mutated variables as units of `KF`. -/
noncomputable def wvU (j : Fin n) : (KF n)ˣ := Additive.toMul (ymU (wexp B k j))

/-- `τ_0 b`: `k`-coordinate `pp(b) - b_k`, the others unchanged. -/
def tau0 (b : Fin n →₀ ℕ) : Fin n → ℤ := fun i => if i = k then pp B k b - b k else b i

lemma sum_wexp (b : Fin n →₀ ℕ) : ∑ j, (b j : ℤ) • wexp B k j = tau0 B k b := by
  classical
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wexp, tau0]
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, pp, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [if_pos rfl, Pi.neg_apply, Pi.single_eq_same, mul_neg, mul_one, zero_mul, add_zero]
    have : ∀ j ∈ Finset.univ.erase i, (b j : ℤ) * (if j = i then -Pi.single i 1 else
        Pi.single j 1 + pos (B i j) • Pi.single i 1 : Fin n → ℤ) i = (if j = i then 0 else pos (B i j)) * b j := by
      intro j hj
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hj', Pi.single_apply]; ring
    rw [Finset.sum_congr rfl this]
    simp only [if_true, Pi.neg_apply, Pi.single_eq_same]; ring
  · rw [if_neg hi, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have : ∀ j ∈ Finset.univ.erase i, (b j : ℤ) * (if j = k then -Pi.single k 1 else
        Pi.single j 1 + pos (B k j) • Pi.single k 1 : Fin n → ℤ) i = 0 := by
      intro j hj
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      by_cases hjk : j = k
      · simp [hjk, Pi.single_apply, hi]
      · simp [hjk, Pi.single_apply, hi, Ne.symm hj']
    rw [Finset.sum_congr rfl this]
    simp [hi, Pi.single_apply]

lemma prod_wvU (b : Fin n →₀ ℕ) : ∏ j, wvU B k j ^ b j = Additive.toMul (ymU (tau0 B k b)) := by
  rw [← sum_wexp, ← ymU_sum]; rfl

lemma tau0_add_c (b : Fin n →₀ ℕ) {c : ℤ} (hb : (b k : ℤ) ≤ pp B k b + c) :
    tau0 B k b + c • Pi.single k 1 = fun i => ((tauC B k c b i : ℕ) : ℤ) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [tau0, tauC_apply_k]; omega
  · simp [tau0, hi, tauC_apply_ne B c b hi]

end Wv

/-! ### `relC` of a polynomial as a value in `KF` -/

lemma coeff_intCast_mul_ym (z : ℤ) (x a : Fin n →₀ ℕ) :
    coeff a ((z : PS n) * ym x) = if a = x then (z : ℚ) else 0 := by
  classical
  rw [← map_intCast (C (σ := Fin n) (R := ℚ)) z, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp

lemma ymU_single (k : Fin n) (c : ℤ) : Additive.toMul (ymU (c • Pi.single k 1 : Fin n → ℤ)) = yU k ^ c := by
  classical
  show ∏ j, yU j ^ ((c • Pi.single k 1 : Fin n → ℤ) j) = _
  rw [Finset.prod_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma ymU_single_one (j : Fin n) : Additive.toMul (ymU (Pi.single j 1 : Fin n → ℤ)) = yU j := by
  have := ymU_single j 1; rwa [one_smul, zpow_one] at this

section RelPoly

variable (B : Mat n) (k : Fin n)

lemma relC_fps_eq_sum (F1 : MvPolynomial (Fin n) ℤ) (c : ℤ) (hF : CSuppC B k c (fpsHom F1)) :
    relC B k c (fpsHom F1) = ∑ b ∈ F1.support, ((MvPolynomial.coeff b F1 : ℤ) : PS n) * ym (tauC B k c b) := by
  classical
  have hsupp : ∀ b ∈ F1.support, (b k : ℤ) ≤ pp B k b + c := fun b hb =>
    hF b (by rw [coeff_fpsHom]; exact_mod_cast (MvPolynomial.mem_support_iff.1 hb))
  ext a
  rw [coeff_relC, map_sum]
  simp only [coeff_intCast_mul_ym]
  split_ifs with ha
  · have e : ∀ b ∈ F1.support, (if a = tauC B k c b then ((MvPolynomial.coeff b F1 : ℤ) : ℚ) else 0) =
        if tauC B k c a = b then ((MvPolynomial.coeff b F1 : ℤ) : ℚ) else 0 := by
      intro b hb
      have hiff : a = tauC B k c b ↔ tauC B k c a = b := by
        constructor
        · rintro rfl; exact tauC_tauC B k c (hsupp b hb)
        · rintro rfl; exact (tauC_tauC B k c ha).symm
      simp only [hiff]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, coeff_fpsHom]
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h]; simp
  · symm
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg]
    rintro rfl
    exact ha (tauC_mem B k c (hsupp b hb))

/-- `relC_c(F1) = y_k^c · F1(y')` in `KF`, with `y'` the mutated variables. -/
theorem iK_relC (F1 : MvPolynomial (Fin n) ℤ) (c : ℤ) (hF : CSuppC B k c (fpsHom F1)) :
    iK (relC B k c (fpsHom F1)) =
      MvPolynomial.aeval (fun j => (wvU B k j : KF n)) F1 * ((yU k ^ c : (KF n)ˣ) : KF n) := by
  classical
  have hsupp : ∀ b ∈ F1.support, (b k : ℤ) ≤ pp B k b + c := fun b hb =>
    hF b (by rw [coeff_fpsHom]; exact_mod_cast (MvPolynomial.mem_support_iff.1 hb))
  rw [relC_fps_eq_sum B k F1 c hF, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_mul, map_intCast, iK_ym, eq_intCast, mul_assoc]
  congr 1
  rw [show (∏ i, ((wvU B k i : (KF n)ˣ) : KF n) ^ b i) = ((∏ i, wvU B k i ^ b i : (KF n)ˣ) : KF n) by
      simp [Units.coe_prod], prod_wvU, ← Units.val_mul, ← ymU_single, ← toMul_add, ← map_add, tau0_add_c B k b (hsupp b hb)]
  rfl

end RelPoly

/-! ### Values of the seeds `[]` and `[k]` -/

section Values

variable {B0 : Mat n} (hB0 : IsSkew B0) (k : Fin n)

lemma uK_val_zpow (z : ℤ) : ((uK k ^ z : (KF n)ˣ) : KF n) = iK (1 + X k) ^ z := by
  rw [Units.val_zpow_eq_zpow_val]; rfl

lemma yU_val (j : Fin n) : ((yU j : (KF n)ˣ) : KF n) = iK (X j) := rfl

lemma yK_single (j : Fin n) (h : Vec n) (hh : ∀ i, h i = if i = j then 1 else 0) : yK h = iK (X j) := by
  classical
  rw [yK_def, Finset.prod_eq_single j]
  · rw [hh, if_pos rfl, zpow_one]; rfl
  · intro i _ hi; rw [hh, if_neg hi, zpow_zero]
  · simp

lemma yK_zero' (h : Vec n) (hh : ∀ i, h i = 0) : yK h = 1 := by
  rw [yK_def]; simp [hh]

lemma iK_one_add_X_ne_zero : iK (1 + X k : PS n) ≠ 0 := iK_ne_zero (one_add_X_ne_zero k)

lemma isVal_prod_xinit (e : Fin n → ℤ) : IsVal (ev k) (∏ i, xinit i ^ e i) (iK (1 + X k) ^ e k) := by
  classical
  have h := IsVal.prod (φ := ev k) Finset.univ (w := fun i => xinit i ^ e i)
    (f := fun i => (if i = k then iK (1 + X k) else 1) ^ e i) fun i _ =>
      (isVal_xinit i).zpow (by split_ifs; exacts [iK_one_add_X_ne_zero k, one_ne_zero]) (e i)
  have e' : (∏ i, (if i = k then iK (1 + X k : PS n) else 1) ^ e i) = iK (1 + X k) ^ e k := by
    rw [Finset.prod_eq_single k (fun i _ hi => by rw [if_neg hi, one_zpow]) (by simp), if_pos rfl]
  beta_reduce at h
  rwa [e'] at h

lemma isVal_yhat0 (j : Fin n) : IsVal (ev k) ((clusOf B0 []).yhat j) (sv (B := B0) k j) := by
  have h := (isVal_ymon (k := k) (fun i => (1 : Mat n) i j)).mul (isVal_prod_xinit k (fun i => B0 i j))
  rw [yK_single j _ (fun i => by simp [Matrix.one_apply])] at h
  rw [sv, uK_val_zpow]; exact h

include hB0 in
lemma sv_k : sv (B := B0) k k = iK (X k) := by
  rw [sv, FK.diag_zero_of_isSkew hB0 k]; simp

include hB0 in
/-- The values `y'_k = y_k⁻¹`, `y'_j = y_j y_k^{[b_kj]₊}` of the `ŷ` of the seed `[k]`. -/
lemma isVal_yhat1 (j : Fin n) : IsVal (ev k) ((clusOf B0 [k]).yhat j) (wvU B0 k j : KF n) := by
  have hX : iK (X k : PS n) ≠ 0 := iK_ne_zero (X_ne_zero' k)
  have e := FK.yhat_mutate (clusOf B0 []) k hB0 FK.xinit_ne_zero j
  have e1 : clusOf B0 [k] = (clusOf B0 []).mutate k := rfl
  rw [e1, e]
  have h0k := isVal_yhat0 (B0 := B0) k k
  rw [sv_k hB0 k] at h0k
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl]
    have : ((wvU B0 j j : (KF n)ˣ) : KF n) = (iK (X j))⁻¹ := by
      rw [wvU, wexp, if_pos rfl, map_neg, toMul_neg, ymU_single_one]; simp [yU_val]
    rw [this]; exact h0k.inv hX
  · rw [if_neg hj]
    have h1 := ((isVal_yhat0 (B0 := B0) k j).mul (h0k.zpow hX (pos (B0 k j)))).mul
      ((isVal_one.add h0k).zpow (by rw [← map_one iK, ← map_add]; exact iK_one_add_X_ne_zero k) (-B0 k j))
    have : ((wvU B0 k j : (KF n)ˣ) : KF n) =
        sv (B := B0) k j * iK (X k) ^ pos (B0 k j) * (1 + iK (X k)) ^ (-B0 k j) := by
      rw [wvU, wexp, if_neg hj, map_add, toMul_add, ymU_single_one, ymU_single, sv, uK_val_zpow,
        Units.val_mul, Units.val_zpow_eq_zpow_val, yU_val, yU_val,
        show (1 + iK (X k) : KF n) = iK (1 + X k) by simp, zpow_neg]
      have hu := iK_one_add_X_ne_zero k
      field_simp
      rw [mul_div_assoc, div_self (zpow_ne_zero _ hu), mul_one]
    rw [this]; exact h1

include hB0 in
/-- The cluster of the seed `[k]` has value `1`. -/
lemma isVal_x1 (i : Fin n) : IsVal (ev k) ((clusOf B0 [k]).x i) 1 := by
  have e1 : clusOf B0 [k] = (clusOf B0 []).mutate k := rfl
  rw [e1]
  simp only [CSeed.mutate]
  by_cases hi : i = k
  · subst hi
    rw [Function.update_self]
    have hx := isVal_xinit (k := i) i
    rw [if_pos rfl] at hx
    have he1 := (isVal_ymon (k := i) (fun j => pos ((clusOf B0 []).s.C j i))).mul
      (isVal_prod_xinit i (fun j => pos ((clusOf B0 []).s.B j i)))
    have he2 := (isVal_ymon (k := i) (fun j => pos (-(clusOf B0 []).s.C j i))).mul
      (isVal_prod_xinit i (fun j => pos (-(clusOf B0 []).s.B j i)))
    have hd := (he1.add he2).div hx (iK_one_add_X_ne_zero i)
    convert hd using 1
    simp only [clusOf_nil]
    rw [yK_single i _ (fun j => by by_cases h : j = i <;> simp [Matrix.one_apply, h, pos]),
      yK_zero' _ (fun j => by by_cases h : j = i <;> simp [Matrix.one_apply, h, pos]),
      FK.diag_zero_of_isSkew hB0 i]
    simp only [neg_zero, pos, max_self, zpow_zero, mul_one, one_mul, map_add, map_one]
    rw [add_comm, div_self]
    simpa using iK_one_add_X_ne_zero i
  · rw [Function.update_of_ne hi]
    have := isVal_xinit (k := k) i
    rwa [if_neg hi] at this

end Values

/-! ### The identity in `KF` -/

lemma map_aeval_int (f : Amb n →+* Amb n) (y : Fin n → Amb n) (P : MvPolynomial (Fin n) ℤ) :
    f (MvPolynomial.aeval y P) = MvPolynomial.aeval (fun i => f (y i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, eq_intCast, map_intCast]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- **The specialised separation identity**: `F1(y') = Ψ_0(F0) (1 + y_k)^{μ_k} y^h` in `KF`. -/
theorem kf_identity {B0 : Mat n} (hB0 : IsSkew B0) (k : Fin n) (q : List (Fin n)) (l : Fin n) :
    ∃ h : Vec n, MvPolynomial.aeval (fun j => (wvU B0 k j : KF n)) (Laurent.Fpoly (mutate k B0) q l) =
      MvPolynomial.aeval (sv (B := B0) k) (Laurent.Fpoly B0 (k :: q) l) *
        ((uK k ^ (Laurent.gvecL B0 (k :: q) l k) : (KF n)ˣ) : KF n) * yK h := by
  have hB1 : IsSkew (mutate k B0) := mutate_isSkew hB0
  have hC : IsUnit (seedOf B0 [k]).C.det := FK.cmat_det_isUnit hB0 (rootSC_of_isSkew hB0) [k]
  obtain ⟨hx, -⟩ := FK.transp_clusOf hB0 [k] hC q
  obtain ⟨h, hh⟩ := hx l
  refine ⟨h, ?_⟩
  have s1 := Laurent.separation_formula hB1 q l
  have s0 := Laurent.separation_formula hB0 (k :: q) l
  have t1 : FK.transp B0 [k] hC ((clusOf (mutate k B0) q).x l) =
      MvPolynomial.aeval (clusOf B0 [k]).yhat (Laurent.Fpoly (mutate k B0) q l) *
        ∏ i, (clusOf B0 [k]).x i ^ Laurent.gvecL (mutate k B0) q l i := by
    rw [s1, map_mul, map_aeval_int]
    have e1 : (fun j => FK.transp B0 [k] hC ((clusOf (mutate k B0) []).yhat j)) = (clusOf B0 [k]).yhat :=
      funext fun j => FK.transp_yhat_init hB0 [k] hC j
    rw [e1]
    congr 1
    exact FK.transp_prod_xinit hB0 [k] hC _
  have hh' := hh
  rw [show mutateSeq [k] B0 = mutate k B0 from rfl, t1, show [k] ++ q = k :: q from rfl, s0] at hh'
  have hL := (isVal_aeval (isVal_yhat1 hB0 k) (Laurent.Fpoly (mutate k B0) q l)).mul
    (IsVal.prod Finset.univ fun i _ => (isVal_x1 hB0 k i).zpow one_ne_zero (Laurent.gvecL (mutate k B0) q l i))
  have hR := ((isVal_aeval (isVal_yhat0 (B0 := B0) k) (Laurent.Fpoly B0 (k :: q) l)).mul
    (isVal_prod_xinit k (Laurent.gvecL B0 (k :: q) l))).mul (isVal_ymon (k := k) h)
  rw [hh'] at hL
  have := hL.unique hR
  simp only [one_zpow, Finset.prod_const_one, mul_one] at this
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    show algebraMap ℤ (KF n) = Int.castRingHom (KF n) from RingHom.ext_int _ _, this, uK_val_zpow]

/-- **The specialised separation identity in `ℚ[[y]]`**: `relC_c(F1) · y^{q'} = Ψ_μ(F0) · y^p` with `p, q'` of
disjoint supports (`F0 = F_{l;k::q}^{B0}`, `F1 = F_{l;q}^{μ_k B0}`, `μ = g_{l;k::q}`, `c = [μ_k]₊`). -/
theorem ps_identity {B0 : Mat n} (hB0 : IsSkew B0) (k : Fin n) (q : List (Fin n)) (l : Fin n)
    (hF1 : CSuppC B0 k (pos (Laurent.gvecL B0 (k :: q) l k)) (fpsHom (Laurent.Fpoly (mutate k B0) q l))) :
    ∃ p q' : Fin n →₀ ℕ, (∀ j, p j = 0 ∨ q' j = 0) ∧
      relC B0 k (pos (Laurent.gvecL B0 (k :: q) l k)) (fpsHom (Laurent.Fpoly (mutate k B0) q l)) * ym q' =
        (PsiK hB0 k).val (Laurent.gvecL B0 (k :: q) l) (fpsHom (Laurent.Fpoly B0 (k :: q) l)) * ym p := by
  obtain ⟨h, hk⟩ := kf_identity hB0 k q l
  set μ := Laurent.gvecL B0 (k :: q) l
  set c := pos (μ k)
  set h' : Vec n := h + c • Pi.single k 1
  refine ⟨Finsupp.equivFunOnFinite.symm (fun j => (h' j).toNat),
    Finsupp.equivFunOnFinite.symm (fun j => (-h' j).toNat), fun j => by simp; omega, ?_⟩
  apply iK_injective
  have key : yK h * ((yU k ^ c : (KF n)ˣ) : KF n) *
      iK (ym (Finsupp.equivFunOnFinite.symm (fun j => (-h' j).toNat))) =
      iK (ym (Finsupp.equivFunOnFinite.symm (fun j => (h' j).toNat))) := by
    rw [iK_ym, iK_ym]
    show ((Additive.toMul (ymU h) : (KF n)ˣ) : KF n) * _ * ((Additive.toMul (ymU _) : (KF n)ˣ) : KF n) =
      ((Additive.toMul (ymU _) : (KF n)ˣ) : KF n)
    rw [← ymU_single, ← Units.val_mul, ← Units.val_mul, ← toMul_add, ← toMul_add, ← map_add, ← map_add]
    congr 3
    funext j
    simp only [Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm, h']
    omega
  rw [map_mul, map_mul, iK_relC B0 k _ c hF1, hk, psi_eq_U_mul, map_mul, iK_U, ← aeval_sv hB0 k, ← key]
  ring

end QuiverMutation.Positivity
