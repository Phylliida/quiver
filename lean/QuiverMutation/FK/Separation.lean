import QuiverMutation.FK.Transport

/-!
# Separation of additions (Phase I, M6, part 1)

For a skew `B⁰` and a path `ks`, let `R = B_ks = mutateSeq ks B⁰` and let
`T = transp B⁰ ks hC` (M5): `x_i ↦ x_{i;ks}`, `y^h ↦ y^{C_ks h}`.

* `exch_eq_yhat`: the exchange binomial is `y^{[-c_k]_+} x^{[-b_k]_+} (1 + ŷ_k)`.
* `yhat_mutate`: **[FZ IV, Prop 3.9]** in the field: the `ŷ` mutate by the `y`-rule,
  `ŷ'_k = ŷ_k⁻¹` and `ŷ'_j = ŷ_j ŷ_k^{[b_kj]_+} (1 + ŷ_k)^{-b_kj}`.
* `transp_clusOf`: **[FZ IV, Thm 3.7]** (separation of additions) for the seed `ks`: `T` maps
  the seed `q` of the principal-coefficient pattern rooted at `(R; I)` to the seed `ks ++ q` of the
  `B⁰`-pattern, up to frozen monomials: `x ↦ x · y^h` and `ŷ ↦ ŷ`.
* `hasGVecAt_transp_iff`: `T` identifies `g`-vectors at the initial seed of the pattern rooted at
  `R` with `g`-vectors at the seed `ks`; frozen monomials are absorbed (`C_ks` is unimodular).
* `clusOf_append_reverse`: going along `ks` and back is the identity on seeds.

No sign-coherence is used in this file.

[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: coefficients*, arXiv:math/0602259.
-/

namespace QuiverMutation.FK

open Matrix

variable {n : ℕ}

/-! ### Laurent monomials in a cluster -/

/-- The monomial `x^a = ∏ x_i^{a_i}` in a cluster `x`. -/
noncomputable def xm (x : Fin n → Amb n) (a : Vec n) : Amb n := ∏ i, x i ^ a i

lemma xm_ne_zero {x : Fin n → Amb n} (hx : ∀ i, x i ≠ 0) (a : Vec n) : xm x a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)

lemma xm_add {x : Fin n → Amb n} (hx : ∀ i, x i ≠ 0) (a b : Vec n) :
    xm x (a + b) = xm x a * xm x b := by
  simp only [xm, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

lemma xm_zsmul (x : Fin n → Amb n) (z : ℤ) (a : Vec n) : xm x (z • a) = xm x a ^ z := by
  simp only [xm, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, _root_.zpow_mul]

lemma xm_neg (x : Fin n → Amb n) (a : Vec n) : xm x (-a) = (xm x a)⁻¹ := by
  simp only [xm, Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib]

lemma xm_single (x : Fin n → Amb n) (k : Fin n) (z : ℤ) : xm x (Pi.single k z) = x k ^ z := by
  classical
  unfold xm
  rw [Finset.prod_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma xm_update (x : Fin n → Amb n) (k : Fin n) (v : Amb n) (a : Vec n) :
    xm (Function.update x k v) a = v ^ a k * xm x (Function.update a k 0) := by
  classical
  unfold xm
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self, zpow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  simp [Function.update_of_ne hik]

lemma ymon_zsmul (z : ℤ) (h : Vec n) : ymon (z • h) = ymon h ^ z := by
  rw [ymon, ymon, ← mon_zsmul, Prod.smul_mk, smul_zero]

lemma ymon_neg (h : Vec n) : ymon (-h) = (ymon h)⁻¹ := by
  rw [ymon, ymon, ← mon_neg, Prod.neg_mk, neg_zero]

lemma ymon_sub (h h' : Vec n) : ymon (h - h') = ymon h / ymon h' := by
  rw [sub_eq_add_neg, ymon_add, ymon_neg, div_eq_mul_inv]

lemma ymon_sum (s : Finset (Fin n)) (f : Fin n → Vec n) :
    ymon (∑ i ∈ s, f i) = ∏ i ∈ s, ymon (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ymon_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ymon_add, ih]

/-! ### The exchange binomial and the `y`-rule for `ŷ` -/

lemma yhat_eq_xm (t : CSeed n) (j : Fin n) :
    t.yhat j = ymon (fun i => t.s.C i j) * xm t.x (fun i => t.s.B i j) := rfl

/-- The exchange binomial is `y^{[-c_k]_+} x^{[-b_k]_+} (1 + ŷ_k)`. -/
theorem exch_eq_yhat (t : CSeed n) (k : Fin n) (hx : ∀ i, t.x i ≠ 0) :
    t.exch k = ymon (fun j => pos (-t.s.C j k)) * (∏ i, t.x i ^ pos (-t.s.B i k)) *
      (1 + t.yhat k) := by
  have hc : (fun j => pos (t.s.C j k)) = (fun j => pos (-t.s.C j k)) + (fun j => t.s.C j k) := by
    funext j; simp only [Pi.add_apply]; unfold pos; omega
  have hb : (fun i => pos (t.s.B i k)) = (fun i => pos (-t.s.B i k)) + (fun i => t.s.B i k) := by
    funext i; simp only [Pi.add_apply]; unfold pos; omega
  have e := xm_add hx (fun i => pos (-t.s.B i k)) (fun i => t.s.B i k)
  rw [← hb] at e
  unfold xm at e
  rw [CSeed.exch, yhat_eq_xm, hc, ymon_add, e]
  unfold xm
  ring

/-- **[FZ IV, Prop 3.9]** in the field: the `ŷ` of a seed mutate by the `y`-rule. -/
theorem yhat_mutate (t : CSeed n) (k : Fin n) (hB : IsSkew t.s.B) (hx : ∀ i, t.x i ≠ 0)
    (j : Fin n) :
    (t.mutate k).yhat j = if j = k then (t.yhat k)⁻¹
      else t.yhat j * t.yhat k ^ pos (t.s.B k j) * (1 + t.yhat k) ^ (-t.s.B k j) := by
  have hkk : t.s.B k k = 0 := diag_zero_of_isSkew hB k
  have hpos0 : pos (0 : ℤ) = 0 := by simp [pos]
  show ymon (fun i => (t.s.mutate k).C i j) *
      xm (Function.update t.x k (t.exch k / t.x k)) (fun i => (t.s.mutate k).B i j) = _
  rw [xm_update]
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl]
    have e1 : (fun i => (t.s.mutate j).C i j) = -(fun i => t.s.C i j) := by
      funext i; simp [Seed.mutate]
    have e2 : Function.update (fun i => (t.s.mutate j).B i j) j 0 = -(fun i => t.s.B i j) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [hkk]
      · simp [Function.update_of_ne hi, Seed.mutate, mutate_apply_k_right]
    have e3 : (t.s.mutate j).B j j = 0 := by simp [Seed.mutate, mutate_apply_k_right, hkk]
    rw [e1, e2, e3, ymon_neg, xm_neg, zpow_zero, one_mul, yhat_eq_xm, mul_inv]
  · rw [if_neg hj]
    set b := t.s.B k j with hb
    have e3 : (t.s.mutate k).B k j = -b := by simp [Seed.mutate, mutate_apply_k_left, hb]
    rw [e3, exch_eq_yhat t k hx]
    -- the left side as `y^V x^W (1 + ŷ_k)^{-b}`
    have hL : (ymon (fun j => pos (-t.s.C j k)) * (∏ i, t.x i ^ pos (-t.s.B i k)) *
          (1 + t.yhat k) / t.x k) ^ (-b) =
        ymon ((-b) • fun j => pos (-t.s.C j k)) *
          xm t.x ((-b) • (fun i => pos (-t.s.B i k)) + Pi.single k b) * (1 + t.yhat k) ^ (-b) := by
      rw [xm_add hx, xm_zsmul, xm_single, ymon_zsmul, div_zpow, mul_zpow, mul_zpow, div_eq_mul_inv,
        ← _root_.zpow_neg, neg_neg]
      unfold xm
      ring
    rw [hL]
    -- the right side as `y^V x^W (1 + ŷ_k)^{-b}`
    have hR : t.yhat j * t.yhat k ^ pos b * (1 + t.yhat k) ^ (-b) =
        ymon ((fun i => t.s.C i j) + pos b • fun i => t.s.C i k) *
          xm t.x ((fun i => t.s.B i j) + pos b • fun i => t.s.B i k) * (1 + t.yhat k) ^ (-b) := by
      rw [yhat_eq_xm t j, yhat_eq_xm t k, ymon_add, xm_add hx, ymon_zsmul, xm_zsmul, mul_zpow]
      ring
    rw [hR]
    have hV : (fun i => (t.s.mutate k).C i j) + (-b) • (fun j => pos (-t.s.C j k)) =
        (fun i => t.s.C i j) + pos b • fun i => t.s.C i k := by
      funext i
      simp only [Seed.mutate, if_neg hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hb]
      have h1 : pos (-b) = pos b - b := by unfold pos; omega
      have h2 : pos (t.s.C i k) = pos (-t.s.C i k) + t.s.C i k := by unfold pos; omega
      rw [h1, h2]; ring
    have hW : (-b) • (fun i => pos (-t.s.B i k)) + Pi.single k b +
          Function.update (fun i => (t.s.mutate k).B i j) k 0 =
        (fun i => t.s.B i j) + pos b • fun i => t.s.B i k := by
      funext i
      by_cases hi : i = k
      · subst hi
        simp [hkk, hpos0, hb]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          Function.update_of_ne hi, Seed.mutate, mutate, hi, hj, or_self, if_false, ← hb]
        have h1 : pos (-b) = pos b - b := by unfold pos; omega
        have h2 : pos (t.s.B i k) = pos (-t.s.B i k) + t.s.B i k := by unfold pos; omega
        rw [h1, h2]; ring
    rw [← hV, ← hW]
    simp only [ymon_add, xm_add hx]
    ring

/-! ### Separation of additions -/

/-- One step of `transp_clusOf`, for the cluster variables. -/
lemma transp_step_x (T : Amb n →+* Amb n) (C : Mat n) (hT : ∀ h, T (ymon h) = ymon (C *ᵥ h))
    {t u : CSeed n} (hB : t.s.B = u.s.B) (htx : ∀ i, t.x i ≠ 0) (hux : ∀ i, u.x i ≠ 0)
    (h : Fin n → Vec n) (hx : ∀ i, T (t.x i) = u.x i * ymon (h i))
    (hy : ∀ j, T (t.yhat j) = u.yhat j) (k i : Fin n) :
    ∃ h' : Vec n, T ((t.mutate k).x i) = (u.mutate k).x i * ymon h' := by
  by_cases hi : i = k
  · subst hi
    refine ⟨C *ᵥ (fun j => pos (-t.s.C j i)) + ∑ r, pos (-u.s.B r i) • h r - h i -
      (fun j => pos (-u.s.C j i)), ?_⟩
    simp only [CSeed.mutate, Function.update_self]
    rw [map_div₀, exch_eq_yhat t i htx, exch_eq_yhat u i hux, hB]
    simp only [map_mul, map_add, map_one, map_prod, map_zpow₀, hT, hx, hy, mul_zpow,
      Finset.prod_mul_distrib]
    rw [ymon_sub, ymon_sub, ymon_add, ymon_sum]
    simp only [ymon_zsmul]
    have h1 := hux i
    have h2 := ymon_ne_zero (h i)
    have h3 := ymon_ne_zero (fun j => pos (-u.s.C j i))
    field_simp
  · refine ⟨h i, ?_⟩
    simp only [CSeed.mutate, Function.update_of_ne hi]
    exact hx i

/-- One step of `transp_clusOf`, for the `ŷ`. -/
lemma transp_step_yhat (T : Amb n →+* Amb n) {t u : CSeed n} (hB : t.s.B = u.s.B)
    (htx : ∀ i, t.x i ≠ 0) (hux : ∀ i, u.x i ≠ 0) (htB : IsSkew t.s.B)
    (hy : ∀ j, T (t.yhat j) = u.yhat j) (k j : Fin n) :
    T ((t.mutate k).yhat j) = (u.mutate k).yhat j := by
  rw [yhat_mutate t k htB htx, yhat_mutate u k (hB ▸ htB) hux, hB]
  split_ifs
  · rw [map_inv₀, hy]
  · simp only [map_mul, map_zpow₀, map_add, map_one, hy]

/-- **[FZ IV, Thm 3.7]** (separation of additions) for the seed `ks`: `transp B⁰ ks` maps the seed
`q` of the principal-coefficient pattern rooted at `(B_ks; I)` to the seed `ks ++ q` of the
`B⁰`-pattern, `x ↦ x · y^h` and `ŷ ↦ ŷ`. -/
theorem transp_clusOf {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n))
    (hC : IsUnit (seedOf B0 ks).C.det) (q : List (Fin n)) :
    (∀ i, ∃ h : Vec n, transp B0 ks hC ((clusOf (mutateSeq ks B0) q).x i) =
      (clusOf B0 (ks ++ q)).x i * ymon h) ∧
    ∀ j, transp B0 ks hC ((clusOf (mutateSeq ks B0) q).yhat j) = (clusOf B0 (ks ++ q)).yhat j := by
  have hR : IsSkew (mutateSeq ks B0) := mutateSeq_isSkew ks hskew
  induction q using List.reverseRecOn with
  | nil =>
    refine ⟨fun i => ⟨0, ?_⟩, fun j => ?_⟩
    · rw [ymon_zero, mul_one, List.append_nil]; exact transp_xinit hskew ks hC i
    · rw [List.append_nil]; exact transp_yhat_init hskew ks hC j
  | append_singleton q k ih =>
    obtain ⟨hx, hy⟩ := ih
    choose h hh using hx
    have hB : (clusOf (mutateSeq ks B0) q).s.B = (clusOf B0 (ks ++ q)).s.B := by
      rw [clusOf_s, clusOf_s, seedOf_B, seedOf_B, mutateSeq_append]
    have htB : IsSkew (clusOf (mutateSeq ks B0) q).s.B := by
      rw [clusOf_s, seedOf_B]; exact mutateSeq_isSkew q hR
    rw [clusOf_append_singleton, ← List.append_assoc, clusOf_append_singleton]
    exact ⟨fun i => transp_step_x _ _ (transp_ymon B0 ks hC) hB (clusOf_x_ne_zero hR q)
        (clusOf_x_ne_zero hskew _) h hh hy k i,
      fun j => transp_step_yhat _ hB (clusOf_x_ne_zero hR q) (clusOf_x_ne_zero hskew _) htB hy k j⟩

/-! ### `g`-vectors under `transp` -/

/-- A ring endomorphism of `Amb` commutes with evaluation of rational polynomials. -/
lemma map_aeval_amb (f : Amb n →+* Amb n) (y : Fin n → Amb n) (P : MvPolynomial (Fin n) ℚ) :
    f (MvPolynomial.aeval y P) = MvPolynomial.aeval (fun i => f (y i)) P := by
  simpa using MvPolynomial.comp_aeval_apply (f := y) f.toRatAlgHom P

lemma transp_aeval_yhat {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n))
    (hC : IsUnit (seedOf B0 ks).C.det) (P : MvPolynomial (Fin n) ℚ) :
    transp B0 ks hC (MvPolynomial.aeval (clusOf (mutateSeq ks B0) []).yhat P) =
      MvPolynomial.aeval (clusOf B0 ks).yhat P := by
  have e : (fun j => transp B0 ks hC ((clusOf (mutateSeq ks B0) []).yhat j)) =
      (clusOf B0 ks).yhat := funext fun j => transp_yhat_init hskew ks hC j
  rw [map_aeval_amb, e]

lemma transp_prod_xinit {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n))
    (hC : IsUnit (seedOf B0 ks).C.det) (g : Vec n) :
    transp B0 ks hC (∏ i, (clusOf (mutateSeq ks B0) []).x i ^ g i) =
      ∏ i, (clusOf B0 ks).x i ^ g i := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀]
  exact congrArg (· ^ g i) (transp_xinit hskew ks hC i)

/-- `transp B⁰ ks` identifies `g`-vectors at the initial seed of the pattern rooted at `B_ks`
with `g`-vectors at the seed `ks` of the `B⁰`-pattern, up to frozen monomials. -/
theorem hasGVecAt_transp_iff {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n))
    (hC : IsUnit (seedOf B0 ks).C.det) (z' : Amb n) (h g : Vec n) :
    HasGVecAt (clusOf B0 ks) (transp B0 ks hC z' * ymon h) g ↔
      HasGVecAt (clusOf (mutateSeq ks B0) []) z' g := by
  constructor
  · rintro ⟨P, Q, hP, hQ, hQ0, h1, hz⟩
    have hQ0' : MvPolynomial.aeval (clusOf (mutateSeq ks B0) []).yhat Q ≠ 0 := by
      intro h0; apply hQ0; rw [← transp_aeval_yhat hskew ks hC, h0, map_zero]
    refine ⟨P, Q, hP, hQ, hQ0', (seedOf B0 ks).C⁻¹ *ᵥ (h1 - h), ?_⟩
    apply (transp B0 ks hC).injective
    simp only [map_mul, map_div₀, transp_aeval_yhat hskew ks hC, transp_prod_xinit hskew ks hC,
      transp_ymon, mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec, ymon_sub]
    rw [eq_comm, ← mul_div_assoc, div_eq_iff (ymon_ne_zero h)]
    exact hz.symm
  · rintro ⟨P, Q, hP, hQ, hQ0, h1, hz⟩
    refine ⟨P, Q, hP, hQ, ?_, (seedOf B0 ks).C *ᵥ h1 + h, ?_⟩
    · rw [← transp_aeval_yhat hskew ks hC]; exact (map_ne_zero _).2 hQ0
    · rw [hz]
      simp only [map_mul, map_div₀, transp_aeval_yhat hskew ks hC, transp_prod_xinit hskew ks hC,
        transp_ymon, ymon_add]
      ring

/-! ### Going along `ks` and back -/

lemma clusOf_append (B0 : Mat n) (ks ks' : List (Fin n)) :
    clusOf B0 (ks ++ ks') = ks'.foldl (fun t k => t.mutate k) (clusOf B0 ks) := by
  unfold clusOf; rw [List.foldl_append]

lemma clusOf_append_pair_append {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (k : Fin n)
    (r : List (Fin n)) : clusOf B0 (ks ++ [k, k] ++ r) = clusOf B0 (ks ++ r) := by
  rw [clusOf_append, clusOf_append_pair hskew, ← clusOf_append]

lemma clusOf_append_mid_reverse {B0 : Mat n} (hskew : IsSkew B0) (q : List (Fin n)) :
    ∀ p r : List (Fin n), clusOf B0 (p ++ q ++ q.reverse ++ r) = clusOf B0 (p ++ r) := by
  induction q with
  | nil => intro p r; simp
  | cons k q ih =>
    intro p r
    rw [show p ++ k :: q ++ (k :: q).reverse ++ r = p ++ [k] ++ q ++ q.reverse ++ ([k] ++ r) by
      simp, ih, show p ++ [k] ++ ([k] ++ r) = p ++ [k, k] ++ r by simp,
      clusOf_append_pair_append hskew]

/-- Going along `ks` and back along `ks.reverse` is the identity on seeds. -/
theorem clusOf_append_reverse {B0 : Mat n} (hskew : IsSkew B0) (ks ks' : List (Fin n)) :
    clusOf B0 (ks ++ ks.reverse ++ ks') = clusOf B0 ks' := by
  simpa using clusOf_append_mid_reverse hskew ks [] ks'

end QuiverMutation.FK
