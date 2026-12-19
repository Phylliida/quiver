import QuiverMutation.Paper.Time.Subres
import QuiverMutation.Paper.Time.PPRS

/-!
# The subresultant bound for the computed Sturm sequence

* `cont_prim`, `cont_nextRem`: the elements `nextRem a b` of the primitive Sturm sequence are primitive;
* `gauss_bound`: a primitive integer polynomial that is a real multiple of an integer polynomial `R` has
  coefficients at most those of `R`;
* `Inv`, `Inv.step`: the cofactors `s_k = u_k F + v_k G` along a remainder sequence (`deg v_k = d₀ - d_{k-1}`,
  `deg u_k = d₁ - d_{k-1}`, `u_k v_{k+1} - u_{k+1} v_k` a nonzero constant);
* `pprs_bound`: every element of `pprs f F G` other than `F` and `G` has coefficients at most
  `(d₀ + d₁)! · C^{d₀+d₁}`, `C` bounding the coefficients of `F` and `G`.
-/

namespace QuiverMutation.Paper.LPoly

open Polynomial QuiverMutation.LP Subres

/-! ### Primitive parts -/

lemma cont_cons (a : ℤ) (l : List ℤ) : cont (a :: l) = Nat.gcd a.natAbs (cont l) := rfl

lemma cont_map_div {g : ℕ} (hg : 0 < g) : ∀ (l : List ℤ), (∀ a ∈ l, (g : ℤ) ∣ a) →
    cont (l.map (· / (g : ℤ))) * g = cont l
  | [], _ => by simp [cont]
  | a :: l, h => by
    rw [List.map_cons, cont_cons, cont_cons, ← cont_map_div hg l (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have ha := h a List.mem_cons_self
    have e : (a / (g : ℤ)).natAbs * g = a.natAbs := by
      obtain ⟨c, rfl⟩ := ha
      rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hg.ne'), Int.natAbs_mul]; simp [mul_comm]
    rw [← e, Nat.gcd_mul_right]

lemma cont_prim {l : List ℤ} (h : ∃ a ∈ l, a ≠ 0) : cont (prim l) = 1 := by
  have hpos : 0 < cont l := by
    rcases Nat.eq_zero_or_pos (cont l) with h0 | h0
    · obtain ⟨a, ha, ha0⟩ := h; exact absurd ((cont_eq_zero_iff l).1 h0 a ha) ha0
    · exact h0
  have := cont_map_div hpos l (cont_dvd l)
  rw [prim]
  have h2 : cont (l.map (· / (cont l : ℤ))) * cont l = 1 * cont l := by rw [this, one_mul]
  exact Nat.eq_of_mul_eq_mul_right hpos h2

lemma cont_scale_neg_one (c : ℤ) (hc : c = 1 ∨ c = -1) : ∀ l : List ℤ, cont (scale c l) = cont l
  | [] => rfl
  | a :: l => by
    simp only [scale, List.map_cons] at *
    rw [cont_cons, cont_cons]
    have := cont_scale_neg_one c hc l
    simp only [scale] at this
    rw [this]
    rcases hc with rfl | rfl <;> simp

lemma cont_trim : ∀ l : List ℤ, cont (trim l) = cont l
  | [] => rfl
  | a :: l => by
    rw [trim_cons]
    split_ifs with h
    · rw [cont_cons, ← cont_trim l, h.1, h.2]; rfl
    · rw [cont_cons, cont_cons, cont_trim l]

lemma sgnPow_cases (c : ℤ) (k : ℕ) : -sgnPow c k = 1 ∨ -sgnPow c k = -1 := by
  unfold sgnPow; split_ifs <;> simp

lemma exists_ne_of_toPoly {l : List ℤ} (h : toPoly l ≠ 0) : ∃ a ∈ l, a ≠ 0 := by
  by_contra hc; push Not at hc
  exact h ((trim_eq_nil_iff l).1 (trim_of_all_zero l hc))

/-- **The elements `nextRem a b` are primitive.** -/
lemma cont_nextRem {a b : List ℤ} (h : toPoly (nextRem a b) ≠ 0) : cont (nextRem a b) = 1 := by
  rw [nextRem, cont_trim, cont_scale_neg_one _ (sgnPow_cases _ _)]
  apply cont_prim
  by_contra hc; push Not at hc
  apply h
  rw [nextRem, ← trim_eq_nil_iff, trim_trim]
  apply trim_of_all_zero
  intro x hx
  simp only [scale, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show y ∈ (premF b (trim a).length a).2.map (· / _) from hy)
  rw [hc z hz, Int.zero_ediv, mul_zero]

/-! ### Gauss: a primitive multiple -/

lemma dvd_mul_cont (d x : ℤ) : ∀ l : List ℤ, (∀ a ∈ l, d ∣ x * a) → d ∣ x * (cont l : ℤ)
  | [], _ => by simp [cont]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := dvd_mul_cont d x l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h3 : d ∣ ((Int.gcd (x * a) (x * (cont l : ℤ)) : ℕ) : ℤ) := Int.dvd_coe_gcd h1 h2
    rw [Int.gcd_mul_left] at h3
    rw [cont_cons]
    have e : ((x.natAbs * Int.gcd a (cont l : ℤ) : ℕ) : ℤ) = |x| * (Nat.gcd a.natAbs (cont l) : ℤ) := by
      push_cast; rw [Int.gcd, Int.natAbs_natCast, Int.abs_eq_natAbs]
    rw [e] at h3
    rcases abs_choice x with hx | hx
    · rwa [hx] at h3
    · rw [hx] at h3
      have := dvd_neg.2 h3
      rwa [neg_mul, neg_neg] at this

lemma coeff_rP' (S : List ℤ) (i : ℕ) : (rP S).coeff i = (S.getD i 0 : ℝ) := by
  rw [rP_eq, coeff_map, coeff_toPoly]; rfl

/-- **Gauss**: a primitive integer list that is a real multiple of an integer polynomial `R` has coefficients at
most those of `R`. -/
theorem gauss_bound {S : List ℤ} (hS : cont S = 1) {R : ℤ[X]} {c : ℝ} (hc : c ≠ 0)
    (hR : R.map (Int.castRingHom ℝ) = C c * rP S) (i : ℕ) : |S.getD i 0| ≤ |R.coeff i| := by
  have hcoef : ∀ i, (R.coeff i : ℝ) = c * (S.getD i 0 : ℝ) := fun i => by
    have := congrArg (fun p => p.coeff i) hR
    simp only [coeff_map, coeff_C_mul, coeff_rP'] at this
    exact this
  -- a nonzero coefficient of `S`
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, S.getD i₀ 0 ≠ 0 := by
    by_contra h; push Not at h
    have : cont S = 0 := by
      rw [cont_eq_zero_iff]
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      have := h k; rwa [List.getD_eq_getElem _ _ hk] at this
    omega
  set d := S.getD i₀ 0
  have hcross : ∀ i, R.coeff i₀ * S.getD i 0 = R.coeff i * d := fun i => by
    have : ((R.coeff i₀ * S.getD i 0 : ℤ) : ℝ) = ((R.coeff i * d : ℤ) : ℝ) := by
      push_cast; rw [hcoef, hcoef]; ring
    exact_mod_cast this
  have hdvd : d ∣ R.coeff i₀ * (cont S : ℤ) := by
    apply dvd_mul_cont
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hk, hcross k]
    exact dvd_mul_left _ _
  rw [hS, Nat.cast_one, mul_one] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hct : c = t := by
    have h1 := hcoef i₀
    rw [ht] at h1
    push_cast at h1
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast hi₀
    have : (c - t) * d = 0 := by rw [sub_mul]; linarith [h1]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hd
  have ht0 : t ≠ 0 := by rintro rfl; exact hc (by rw [hct]; simp)
  have hRi : R.coeff i = t * S.getD i 0 := by
    have : (R.coeff i : ℝ) = ((t * S.getD i 0 : ℤ) : ℝ) := by rw [hcoef, hct]; push_cast; ring
    exact_mod_cast this
  rw [hRi, abs_mul]
  have : 1 ≤ |t| := Int.one_le_abs ht0
  nlinarith [abs_nonneg (S.getD i 0)]

/-! ### Cofactors along a remainder sequence -/

/-- The cofactors of two consecutive elements `sp = up F₀ + vp G₀`, `sc = uc F₀ + vc G₀`. -/
structure Inv (F0 G0 sp sc up vp uc vc : ℝ[X]) : Prop where
  ep : sp = up * F0 + vp * G0
  ec : sc = uc * F0 + vc * G0
  det : ∃ κ : ℝ, κ ≠ 0 ∧ up * vc - uc * vp = C κ
  vc0 : vc ≠ 0
  dv : vc.natDegree + sp.natDegree = F0.natDegree
  du : uc = 0 ∨ uc.natDegree + sp.natDegree = G0.natDegree
  mv : vp = 0 ∨ vp.natDegree < vc.natDegree
  mu : up = 0 ∨ uc = 0 ∨ up.natDegree < uc.natDegree

lemma Inv.init (F0 G0 : ℝ[X]) : Inv F0 G0 F0 G0 1 0 0 1 :=
  ⟨by ring, by ring, ⟨1, one_ne_zero, by simp⟩, one_ne_zero, by simp, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩

lemma Inv.coprime {F0 G0 sp sc up vp uc vc : ℝ[X]} (h : Inv F0 G0 sp sc up vp uc vc) : IsCoprime uc vc := by
  obtain ⟨κ, hκ, hd⟩ := h.det
  refine ⟨-C κ⁻¹ * vp, C κ⁻¹ * up, ?_⟩
  have : -C κ⁻¹ * vp * uc + C κ⁻¹ * up * vc = C κ⁻¹ * (up * vc - uc * vp) := by ring
  rw [this, hd, ← C_mul, inv_mul_cancel₀ hκ, C_1]

/-- **The invariant propagates** along `a sp + b sn = Q sc`. -/
theorem Inv.step {F0 G0 sp sc sn up vp uc vc Q : ℝ[X]} {a b : ℝ} (h : Inv F0 G0 sp sc up vp uc vc)
    (hrel : C a * sp + C b * sn = Q * sc) (ha : 0 < a) (hb : 0 < b) (hsc : sc ≠ 0) (hsn : sn ≠ 0)
    (hdn : sn.natDegree < sc.natDegree) (hdc : sc.natDegree < sp.natDegree) :
    Inv F0 G0 sc sn uc vc (C b⁻¹ * (Q * uc - C a * up)) (C b⁻¹ * (Q * vc - C a * vp)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hsp : sp ≠ 0 := by rintro rfl; simp at hdc
  -- `deg Q = deg sp - deg sc`
  have hL : (C a * sp + C b * sn).natDegree = sp.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_C_mul ha0]
    rw [natDegree_C_mul hb0]; omega
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hrel
    have := congrArg natDegree hrel
    rw [hL, natDegree_zero] at this
    omega
  have hQd : Q.natDegree + sc.natDegree = sp.natDegree := by
    rw [← natDegree_mul hQ0 hsc, ← hrel, hL]
  have hQ1 : 1 ≤ Q.natDegree := by omega
  obtain ⟨κ, hκ, hdet⟩ := h.det
  refine ⟨h.ec, ?_, ⟨a / b * κ, by positivity, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- `sn = un F₀ + vn G₀`
    have : sn = C b⁻¹ * (Q * sc - C a * sp) := by
      rw [← hrel]
      rw [show C a * sp + C b * sn - C a * sp = C b * sn by ring, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb0,
        C_1, one_mul]
    rw [this, h.ec, h.ep]; ring
  · have : uc * (C b⁻¹ * (Q * vc - C a * vp)) - C b⁻¹ * (Q * uc - C a * up) * vc =
        C (a / b) * (up * vc - uc * vp) := by
      rw [div_eq_mul_inv, C_mul]; ring
    rw [this, hdet, ← C_mul]
  · -- `vn ≠ 0` and its degree
    intro h0
    have hvn : (Q * vc - C a * vp) = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd (C_eq_zero.1 h1) (inv_ne_zero hb0)
      · exact h1
    have hdeg : (C a * vp).natDegree < (Q * vc).natDegree := by
      rw [natDegree_mul hQ0 h.vc0]
      rcases h.mv with h2 | h2
      · rw [h2, mul_zero, natDegree_zero]; omega
      · rw [natDegree_C_mul ha0]; omega
    have := natDegree_sub_eq_left_of_natDegree_lt hdeg
    rw [hvn, natDegree_zero, natDegree_mul hQ0 h.vc0] at this
    omega
  · have hdeg : (C a * vp).natDegree < (Q * vc).natDegree := by
      rw [natDegree_mul hQ0 h.vc0]
      rcases h.mv with h2 | h2
      · rw [h2, mul_zero, natDegree_zero]; omega
      · rw [natDegree_C_mul ha0]; omega
    rw [natDegree_C_mul (inv_ne_zero hb0), natDegree_sub_eq_left_of_natDegree_lt hdeg,
      natDegree_mul hQ0 h.vc0]
    have := h.dv
    omega
  · -- `deg un`
    rcases h.du with hu0 | hud
    · -- `uc = 0`: `up` and `vc` are constants, `sc = vc G₀`
      right
      have hdet' : up * vc = C κ := by rw [hu0, zero_mul, sub_zero] at hdet; exact hdet
      have hup0 : up ≠ 0 := by rintro rfl; rw [zero_mul] at hdet'; exact hκ (C_eq_zero.1 hdet'.symm)
      have hd0 : up.natDegree + vc.natDegree = 0 := by
        rw [← natDegree_mul hup0 h.vc0, hdet', natDegree_C]
      have hsc' : sc = vc * G0 := by rw [h.ec, hu0]; ring
      have hG0 : G0 ≠ 0 := by rintro rfl; rw [mul_zero] at hsc'; exact hsc hsc'
      have hscd : sc.natDegree = G0.natDegree := by
        rw [hsc', natDegree_mul h.vc0 hG0]; omega
      rw [hu0, mul_zero, zero_sub, natDegree_C_mul (inv_ne_zero hb0), natDegree_neg,
        natDegree_C_mul ha0, hscd]
      omega
    · rcases eq_or_ne uc 0 with hu0 | hu0
      · -- impossible to have both; handled above, but `du` may hold vacuously
        right
        have hdet' : up * vc = C κ := by rw [hu0, zero_mul, sub_zero] at hdet; exact hdet
        have hup0 : up ≠ 0 := by rintro rfl; rw [zero_mul] at hdet'; exact hκ (C_eq_zero.1 hdet'.symm)
        have hd0 : up.natDegree + vc.natDegree = 0 := by
          rw [← natDegree_mul hup0 h.vc0, hdet', natDegree_C]
        have hsc' : sc = vc * G0 := by rw [h.ec, hu0]; ring
        have hG0 : G0 ≠ 0 := by rintro rfl; rw [mul_zero] at hsc'; exact hsc hsc'
        have hscd : sc.natDegree = G0.natDegree := by
          rw [hsc', natDegree_mul h.vc0 hG0]; omega
        rw [hu0, mul_zero, zero_sub, natDegree_C_mul (inv_ne_zero hb0), natDegree_neg,
          natDegree_C_mul ha0, hscd]
        omega
      · right
        have hdeg : (C a * up).natDegree < (Q * uc).natDegree := by
          rw [natDegree_mul hQ0 hu0]
          rcases h.mu with h2 | h2 | h2
          · rw [h2, mul_zero, natDegree_zero]; omega
          · exact absurd h2 hu0
          · rw [natDegree_C_mul ha0]; omega
        rw [natDegree_C_mul (inv_ne_zero hb0), natDegree_sub_eq_left_of_natDegree_lt hdeg,
          natDegree_mul hQ0 hu0]
        omega
  · -- `mv`
    right
    have hdeg : (C a * vp).natDegree < (Q * vc).natDegree := by
      rw [natDegree_mul hQ0 h.vc0]
      rcases h.mv with h2 | h2
      · rw [h2, mul_zero, natDegree_zero]; omega
      · rw [natDegree_C_mul ha0]; omega
    rw [natDegree_C_mul (inv_ne_zero hb0), natDegree_sub_eq_left_of_natDegree_lt hdeg,
      natDegree_mul hQ0 h.vc0]
    omega
  · -- `mu`
    rcases eq_or_ne uc 0 with hu0 | hu0
    · left; exact hu0
    · right; right
      have hdeg : (C a * up).natDegree < (Q * uc).natDegree := by
        rw [natDegree_mul hQ0 hu0]
        rcases h.mu with h2 | h2 | h2
        · rw [h2, mul_zero, natDegree_zero]; omega
        · exact absurd h2 hu0
        · rw [natDegree_C_mul ha0]; omega
      rw [natDegree_C_mul (inv_ne_zero hb0), natDegree_sub_eq_left_of_natDegree_lt hdeg,
        natDegree_mul hQ0 hu0]
      omega

/-! ### The bound for every element of the computed sequence -/

lemma natDegree_rP (l : List ℤ) : (rP l).natDegree = (toPoly l).natDegree := by
  rw [rP_eq]; exact natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int _

section Chain

variable {F G : List ℤ} {Cb : ℤ}

/-- The bound for one element after `F` and `G`. -/
theorem elem_bound (hC : ∀ i, |(toPoly F).coeff i| ≤ Cb ∧ |(toPoly G).coeff i| ≤ Cb) (hCb : 1 ≤ Cb)
    {b c : List ℤ} {ub vb uc vc : ℝ[X]} (hI : Inv (rP F) (rP G) (rP b) (rP c) ub vb uc vc)
    (hc0 : toPoly c ≠ 0) (hcb : (toPoly c).natDegree < (toPoly b).natDegree)
    (hcG : (toPoly c).natDegree < (toPoly G).natDegree) (hcont : cont c = 1) (i : ℕ) :
    |c.getD i 0| ≤ ((toPoly F).natDegree + (toPoly G).natDegree).factorial *
      Cb ^ ((toPoly F).natDegree + (toPoly G).natDegree) := by
  set e := (toPoly c).natDegree
  set d0 := (toPoly F).natDegree
  set d1 := (toPoly G).natDegree
  have hF0 : (rP F).natDegree = d0 := natDegree_rP F
  have hG0 : (rP G).natDegree = d1 := natDegree_rP G
  have hdv := hI.dv
  rw [hF0, natDegree_rP] at hdv
  have hec : (uc * (toPoly F).map (Int.castRingHom ℝ) + vc * (toPoly G).map (Int.castRingHom ℝ)) = rP c := by
    rw [hI.ec]; rfl
  have hrc0 : rP c ≠ 0 := rP_ne_zero hc0
  obtain ⟨R, c', hc', hR, hRb⟩ := subres_bound (F := toPoly F) (G := toPoly G) (e := e) (p := d1 - e)
    (k := d1 - e + (d0 - e) - 1) (q := d0 - e) (by omega) (by omega) (by omega) (u₀ := uc) (v₀ := vc)
    (by rw [hec, natDegree_rP]) (by rw [hec]; exact hrc0) hI.vc0 hI.coprime
    (by rcases hI.du with h | h
        · exact Or.inl h
        · right; rw [hG0, natDegree_rP] at h; omega)
    (by omega) hC
  rw [hec] at hR
  refine (gauss_bound hcont hc' hR i).trans ((hRb i).trans ?_)
  have hk : d1 - e + (d0 - e) - 1 + 1 ≤ d0 + d1 := by omega
  have h1 : ((d1 - e + (d0 - e) - 1 + 1).factorial : ℤ) ≤ ((d0 + d1).factorial : ℤ) := by
    exact_mod_cast Nat.factorial_le hk
  have h2 : Cb ^ (d1 - e + (d0 - e) - 1 + 1) ≤ Cb ^ (d0 + d1) := pow_le_pow_right₀ hCb hk
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Every element of the computed Sturm sequence** is `F`, `G`, or has coefficients at most
`(d₀ + d₁)!·C^{d₀+d₁}`. -/
theorem pprs_chain_bound (hC : ∀ i, |(toPoly F).coeff i| ≤ Cb ∧ |(toPoly G).coeff i| ≤ Cb) (hCb : 1 ≤ Cb) :
    ∀ (f : ℕ) (a b : List ℤ) (up vp uc vc : ℝ[X]), Inv (rP F) (rP G) (rP a) (rP b) up vp uc vc →
      toPoly a ≠ 0 → (toPoly b ≠ 0 → degL b < degL a) → (toPoly b).natDegree ≤ (toPoly G).natDegree →
      (trim a).length ≤ f → ∀ s ∈ pprs f a b, s = a ∨ s = b ∨ ∀ i, |s.getD i 0| ≤
        ((toPoly F).natDegree + (toPoly G).natDegree).factorial *
          Cb ^ ((toPoly F).natDegree + (toPoly G).natDegree)
  | 0, a, b, up, vp, uc, vc, _, _, _, _, _ => by
    intro s hs; simp [pprs] at hs; exact Or.inl hs
  | f + 1, a, b, up, vp, uc, vc, hI, ha, hab, hbG, hf => by
    intro s hs
    simp only [pprs] at hs
    split_ifs at hs with hb
    · simp at hs; exact Or.inl hs
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact Or.inl rfl
      have hb0 : toPoly b ≠ 0 := toPoly_ne_of_trim hb
      have hdeg := hab hb0
      have hA := natDegree_toPoly a ha
      have hB := natDegree_toPoly b hb0
      rw [← degL_eq] at hA hB
      have hf' : (trim b).length ≤ f := by omega
      set c := nextRem a b
      have hc_lt : toPoly c ≠ 0 → degL c < degL b := by
        intro hc0
        have h1 := premF_lt hb0 (trim a).length a le_rfl
        have h2 := natDegree_toPoly c hc0
        rw [← degL_eq] at h2
        have h3 : (trim c).length ≤ ((premF b (trim a).length a).2).length := by
          simp only [c, nextRem, trim_trim]
          refine (length_trim_le _).trans ?_
          simp [scale, prim]
        omega
      by_cases hc0 : toPoly c = 0
      · -- the sequence stops at `b`
        cases f with
        | zero => simp [pprs] at hs; exact Or.inr (Or.inl hs)
        | succ f =>
          simp only [pprs] at hs
          rw [if_pos ((trim_eq_nil_iff c).2 hc0)] at hs
          simp at hs; exact Or.inr (Or.inl hs)
      · obtain ⟨α, β, hα, hβ, Q, hQ⟩ := nextRem_rel hb0 hc0
        have hcb : (toPoly c).natDegree < (toPoly b).natDegree := by
          rw [← degL_eq, ← degL_eq]; exact hc_lt hc0
        have hba : (toPoly b).natDegree < (toPoly a).natDegree := by
          rw [← degL_eq, ← degL_eq]; exact hdeg
        have hI' := hI.step hQ hα hβ (rP_ne_zero hb0) (rP_ne_zero hc0)
          (by rw [natDegree_rP, natDegree_rP]; exact hcb) (by rw [natDegree_rP, natDegree_rP]; exact hba)
        have hcbound := elem_bound hC hCb hI' hc0 hcb (lt_of_lt_of_le hcb hbG) (cont_nextRem hc0)
        rcases pprs_chain_bound hC hCb f b c _ _ _ _ hI' hb0 hc_lt (le_of_lt (lt_of_lt_of_le hcb hbG)) hf' s hs
          with h | h | h
        · exact Or.inr (Or.inl h)
        · rw [h]; exact Or.inr (Or.inr hcbound)
        · exact Or.inr (Or.inr h)

end Chain

end QuiverMutation.Paper.LPoly
