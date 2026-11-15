import QuiverMutation.ClusterAlg

/-!
# `g`-vectors at the initial seed

Along a mutation sequence `ks` whose `c`-vectors are sign-coherent at the mutated positions and
which satisfies `G_t B_t = B⁰ C_t` there (`G_t = gmat B⁰ ks`, the `G`-matrix of the recursion of
[NZ, Prop. 1.3]), every cluster variable of `clusOf B⁰ ks` has the form
`x_{l;t} = (P_l / Q_l)(ŷ) · x^{g_{l;t}}` with `P_l, Q_l` polynomials with constant term `1`
(`repAt_of_coherent`). So its `g`-vector with respect to the initial seed [FZ IV, Def. 7.10] is the
`l`-th column of `gmat B⁰ ks` (`hasGVecAt_init_gmat`), and the cluster variables and exchange
binomials along `ks` are nonzero.

Proof: the two monomials of the exchange binomial have the same degree `G b_k - B⁰[±c_k]_+` (this is
`G_t B_t = B⁰ C_t`, [FZ IV, (6.14)]); sign-coherence makes exactly one of them free of `ŷ`, so the
new numerator has constant term `1`, and the new degree is the recursion of `gmat`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `P ↦ P(ŷ)` at the initial seed. -/
noncomputable def AE (B0 : Mat n) : MvPolynomial (Fin n) ℚ →+* Amb n :=
  (algebraMap (LPoly n) (Amb n)).comp (evalYhat B0)

lemma AE_eq_aeval (B0 : Mat n) (P : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.aeval (clusOf B0 []).yhat P = AE B0 P := aeval_yhat_init B0 P

lemma AE_ne_zero {B0 : Mat n} {P : MvPolynomial (Fin n) ℚ}
    (hP : MvPolynomial.constantCoeff P = 1) : AE B0 P ≠ 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have : evalYhat B0 P ≠ 0 := by
    simp only [evalYhat, AddMonoidAlgebra.mapDomainRingHom_apply]
    intro h
    apply hP0
    exact Finsupp.mapDomain_injective (yexp_injective B0) (h.trans Finsupp.mapDomain_zero.symm)
  exact algebraMap_LPoly_ne_zero this

/-- The monomial `u^v` (for `v ≥ 0`). -/
noncomputable def umon (v : Vec n) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (v j).toNat) 1

lemma AE_umon (B0 : Mat n) {v : Vec n} (hv : ∀ j, 0 ≤ v j) :
    AE B0 (umon v) = mon (fun i => ∑ j, B0 i j * v j, v) := by
  simp only [AE, RingHom.coe_comp, Function.comp_apply, evalYhat,
    AddMonoidAlgebra.mapDomainRingHom_apply, umon, MvPolynomial.monomial,
    AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.mapDomain_single, mon, lmon]
  congr 2
  ext i
  · simp [yexp, Int.toNat_of_nonneg (hv _)]
  · simp [yexp, hv i]

lemma ymon_eq_AE (B0 : Mat n) {v : Vec n} (hv : ∀ j, 0 ≤ v j) :
    ymon v = AE B0 (umon v) * mon (fun i => -∑ j, B0 i j * v j, 0) := by
  rw [AE_umon B0 hv, ymon, ← mon_add]; congr 1; ext <;> simp

lemma constantCoeff_umon {v : Vec n} (hv : ∀ j, 0 ≤ v j) :
    MvPolynomial.constantCoeff (umon v) = if v = 0 then 1 else 0 := by
  simp only [umon, MvPolynomial.constantCoeff_monomial]
  by_cases hv0 : v = 0
  · subst hv0
    rw [if_pos rfl, if_pos]
    ext j; simp
  · rw [if_neg hv0, if_neg]
    intro h
    apply hv0
    ext j
    have h1 := congrArg (fun f : Fin n →₀ ℕ => f j) h
    simp at h1
    have := hv j
    simp only [Pi.zero_apply]
    omega

lemma rep_zpow (B0 : Mat n) (P Q : MvPolynomial (Fin n) ℚ) (g : Vec n) {e : ℤ} (he : 0 ≤ e) :
    (AE B0 P / AE B0 Q * mon (g, 0)) ^ e =
      AE B0 (P ^ e.toNat) / AE B0 (Q ^ e.toNat) * mon (e • g, 0) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
  rw [zpow_natCast, mul_pow, div_pow, map_pow, map_pow, Int.toNat_natCast,
    show ((m : ℤ) • g, (0 : Vec n)) = (m : ℤ) • (g, (0 : Vec n)) by simp, mon_zsmul, zpow_natCast]

lemma prod_rep_zpow (B0 : Mat n) (P Q : Fin n → MvPolynomial (Fin n) ℚ) (g : Fin n → Vec n)
    (e : Vec n) (he : ∀ i, 0 ≤ e i) :
    ∏ i, (AE B0 (P i) / AE B0 (Q i) * mon (g i, 0)) ^ e i =
      AE B0 (∏ i, P i ^ (e i).toNat) / AE B0 (∏ i, Q i ^ (e i).toNat) *
        mon (∑ i, e i • g i, 0) := by
  simp only [fun i => rep_zpow B0 (P i) (Q i) (g i) (he i)]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, map_prod, map_prod, ← mon_sum]
  congr 2
  ext j
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

/-! ### The invariant -/

/-- Every cluster variable of `clusOf B0 ks` is `(P/Q)(ŷ) · x^{g}` with `P(0) = Q(0) = 1` and `g`
the corresponding column of `gmat B0 ks`. -/
def RepAt (B0 : Mat n) (ks : List (Fin n)) : Prop :=
  ∀ l, ∃ P Q : MvPolynomial (Fin n) ℚ, MvPolynomial.constantCoeff P = 1 ∧
    MvPolynomial.constantCoeff Q = 1 ∧
    (clusOf B0 ks).x l = AE B0 P / AE B0 Q * mon (fun i => gmat B0 ks i l, 0)

lemma repAt_nil (B0 : Mat n) : RepAt B0 [] := by
  intro l
  refine ⟨1, 1, by simp, by simp, ?_⟩
  simp only [clusOf_nil, xinit, map_one, div_one, one_mul, gmat_nil]
  congr 2
  ext i
  simp [Pi.single_apply, one_apply]

lemma RepAt.x_ne_zero {B0 : Mat n} {ks : List (Fin n)} (h : RepAt B0 ks) (l : Fin n) :
    (clusOf B0 ks).x l ≠ 0 := by
  obtain ⟨P, Q, hP, hQ, hx⟩ := h l
  rw [hx]
  exact mul_ne_zero (div_ne_zero (AE_ne_zero hP) (AE_ne_zero hQ)) (mon_ne_zero _)

/-- The `k`-th column of the `G`-matrix after mutating at `k`. -/
lemma gmat_append_col_k (B0 : Mat n) (ks : List (Fin n)) (k : Fin n)
    (hkk : (seedOf B0 ks).B k k = 0) (i : Fin n) :
    gmat B0 (ks ++ [k]) i k = -gmat B0 ks i k +
      ∑ j, gmat B0 ks i j * pos (sgnCol (seedOf B0 ks).C k * (seedOf B0 ks).B k j) := by
  rw [gmat_append_singleton, mul_apply]
  set s := sgnCol (seedOf B0 ks).C k
  set B := (seedOf B0 ks).B
  have key : ∀ j, gmat B0 ks i j * (1 + rowE s k B)ᵀ j k =
      gmat B0 ks i j * pos (s * B k j) + if j = k then -gmat B0 ks i k else 0 := by
    intro j
    simp only [transpose_apply, add_apply, one_apply, rowE, if_true]
    by_cases hj : j = k
    · subst hj; simp [hkk, pos]
    · simp [hj, Ne.symm hj]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]; ring

lemma gmat_append_col_ne (B0 : Mat n) (ks : List (Fin n)) (k l : Fin n) (hl : l ≠ k)
    (i : Fin n) : gmat B0 (ks ++ [k]) i l = gmat B0 ks i l := by
  rw [gmat_append_singleton, mul_apply]
  simp only [transpose_apply, add_apply, rowE, if_neg hl, add_zero, one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The exchange step, uniformly in the sign: the new cluster variable is `(N/D)(ŷ) x^{w - g_k}`. -/
lemma exch_div_rep (B0 : Mat n) (t : CSeed n) (k : Fin n) (G : Mat n)
    (P Q : Fin n → MvPolynomial (Fin n) ℚ) (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1)
    (hQ : ∀ i, MvPolynomial.constantCoeff (Q i) = 1)
    (hx : ∀ i, t.x i = AE B0 (P i) / AE B0 (Q i) * mon (fun r => G r i, 0))
    (hGB : ∀ r, ∑ j, G r j * t.s.B j k = ∑ j, B0 r j * t.s.C j k) :
    t.exch k / t.x k =
      AE B0 ((umon (fun j => pos (t.s.C j k)) * (∏ i, P i ^ (pos (t.s.B i k)).toNat) *
            (∏ i, Q i ^ (pos (-t.s.B i k)).toNat) +
          umon (fun j => pos (-t.s.C j k)) * (∏ i, P i ^ (pos (-t.s.B i k)).toNat) *
            (∏ i, Q i ^ (pos (t.s.B i k)).toNat)) * Q k) /
        AE B0 ((∏ i, Q i ^ (pos (t.s.B i k)).toNat) * (∏ i, Q i ^ (pos (-t.s.B i k)).toNat) *
          P k) *
        mon (fun r => ∑ i, pos (-t.s.B i k) * G r i - ∑ j, B0 r j * pos (-t.s.C j k) - G r k, 0) := by
  have hpos : ∀ x : ℤ, 0 ≤ pos x := fun x => le_max_right x 0
  have hQ0 : ∀ i, AE B0 (Q i) ≠ 0 := fun i => AE_ne_zero (hQ i)
  have hP0 : ∀ i, AE B0 (P i) ≠ 0 := fun i => AE_ne_zero (hP i)
  have hq1 : AE B0 (∏ i, Q i ^ (pos (t.s.B i k)).toNat) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [map_pow]; exact pow_ne_zero _ (hQ0 i)
  have hq2 : AE B0 (∏ i, Q i ^ (pos (-t.s.B i k)).toNat) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [map_pow]; exact pow_ne_zero _ (hQ0 i)
  have hpk := hP0 k
  have hqk := hQ0 k
  have hxx : t.x = fun i => AE B0 (P i) / AE B0 (Q i) * mon (fun r => G r i, 0) := funext hx
  unfold CSeed.exch
  rw [hxx]
  rw [prod_rep_zpow B0 P Q (fun i r => G r i) _ (fun i => hpos _),
    prod_rep_zpow B0 P Q (fun i r => G r i) _ (fun i => hpos _),
    ymon_eq_AE B0 (fun j => hpos _), ymon_eq_AE B0 (fun j => hpos _)]
  -- the two monomials have the same degree
  set w : Vec n := fun r => ∑ i, pos (-t.s.B i k) * G r i - ∑ j, B0 r j * pos (-t.s.C j k)
  have e1 : ((fun i => -∑ j, B0 i j * pos (t.s.C j k), 0) : LExp n) +
      (∑ i, pos (t.s.B i k) • fun r => G r i, 0) = (w, 0) := by
    ext r
    · have h := hGB r
      simp only [Prod.fst_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
      have hb : ∀ j, G r j * t.s.B j k = G r j * pos (t.s.B j k) - G r j * pos (-t.s.B j k) :=
        fun j => by rw [← mul_sub]; congr 1; unfold pos; omega
      have hc : ∀ j, B0 r j * t.s.C j k = B0 r j * pos (t.s.C j k) - B0 r j * pos (-t.s.C j k) :=
        fun j => by rw [← mul_sub]; congr 1; unfold pos; omega
      simp only [hb, hc, Finset.sum_sub_distrib] at h
      have e3 : ∑ i, pos (t.s.B i k) * G r i = ∑ j, G r j * pos (t.s.B j k) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e4 : ∑ i, pos (-t.s.B i k) * G r i = ∑ j, G r j * pos (-t.s.B j k) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e3, e4]; linarith
    · simp
  have e2 : ((fun i => -∑ j, B0 i j * pos (-t.s.C j k), 0) : LExp n) +
      (∑ i, pos (-t.s.B i k) • fun r => G r i, 0) = (w, 0) := by
    ext r
    · simp only [Prod.fst_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
      ring
    · simp
  have m1 : ∀ (a b : Amb n), a * mon ((fun i => -∑ j, B0 i j * pos (t.s.C j k)), 0) *
      (b * mon (∑ i, pos (t.s.B i k) • fun r => G r i, 0)) = a * b * mon (w, 0) := by
    intro a b; rw [← e1, mon_add]; ring
  have m2 : ∀ (a b : Amb n), a * mon ((fun i => -∑ j, B0 i j * pos (-t.s.C j k)), 0) *
      (b * mon (∑ i, pos (-t.s.B i k) • fun r => G r i, 0)) = a * b * mon (w, 0) := by
    intro a b; rw [← e2, mon_add]; ring
  rw [m1, m2]
  have hmw : mon ((fun r => ∑ i, pos (-t.s.B i k) * G r i - ∑ j, B0 r j * pos (-t.s.C j k) -
      G r k), (0 : Vec n)) = mon (w, 0) * (mon (fun r => G r k, 0))⁻¹ := by
    rw [← mon_neg, ← mon_add]; congr 1
  rw [hmw]
  have hmon : mon ((fun r => G r k), (0 : Vec n)) ≠ 0 := mon_ne_zero _
  have hw : mon (w, (0 : Vec n)) ≠ 0 := mon_ne_zero _
  simp only [map_mul, map_add]
  field_simp

/-- **The invariant propagates** along a sign-coherent step satisfying `G B = B⁰ C`. -/
lemma repAt_append (B0 : Mat n) (hskew : IsSkew B0) (ks : List (Fin n)) (k : Fin n)
    (hrep : RepAt B0 ks)
    (hcoh : ((∀ i, 0 ≤ (seedOf B0 ks).C i k) ∨ (∀ i, (seedOf B0 ks).C i k ≤ 0)) ∧
      ∃ i, (seedOf B0 ks).C i k ≠ 0)
    (hGB : ∀ r, ∑ j, gmat B0 ks r j * (seedOf B0 ks).B j k = ∑ j, B0 r j * (seedOf B0 ks).C j k) :
    RepAt B0 (ks ++ [k]) := by
  choose P Q hP hQ hx using hrep
  have hpos : ∀ x : ℤ, 0 ≤ pos x := fun x => le_max_right x 0
  have hBskew : IsSkew (seedOf B0 ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
  have hkk : (seedOf B0 ks).B k k = 0 := by have := hBskew k k; omega
  intro l
  rw [clusOf_append_singleton]
  by_cases hl : l = k
  · subst hl
    simp only [CSeed.mutate, Function.update_self]
    have hGB' : ∀ r, ∑ j, gmat B0 ks r j * (clusOf B0 ks).s.B j l =
        ∑ j, B0 r j * (clusOf B0 ks).s.C j l := by simpa using hGB
    rw [exch_div_rep B0 (clusOf B0 ks) l (gmat B0 ks) P Q hP hQ hx hGB']
    simp only [clusOf_s]
    obtain ⟨hsgn, ⟨i0, hi0⟩⟩ := hcoh
    set C := (seedOf B0 ks).C
    set B := (seedOf B0 ks).B
    refine ⟨(umon (fun j => pos (C j l)) * (∏ i, P i ^ (pos (B i l)).toNat) *
            (∏ i, Q i ^ (pos (-B i l)).toNat) +
          umon (fun j => pos (-C j l)) * (∏ i, P i ^ (pos (-B i l)).toNat) *
            (∏ i, Q i ^ (pos (B i l)).toNat)) * Q l,
      (∏ i, Q i ^ (pos (B i l)).toNat) * (∏ i, Q i ^ (pos (-B i l)).toNat) * P l, ?_, ?_, ?_⟩
    · -- constant term `1`
      simp only [map_mul, map_add, map_prod, map_pow, hP, hQ, one_pow, Finset.prod_const_one,
        mul_one, constantCoeff_umon (fun j => hpos _)]
      rcases hsgn with h | h
      · have h1 : (fun j => pos (C j l)) ≠ 0 := fun h0 => hi0 (by
          have := congrFun h0 i0; have := h i0; simp only [Pi.zero_apply, pos] at *; omega)
        have h2 : (fun j => pos (-C j l)) = 0 := by
          ext j; have := h j; simp only [Pi.zero_apply, pos]; omega
        rw [if_neg h1, if_pos h2]; ring
      · have h1 : (fun j => pos (-C j l)) ≠ 0 := fun h0 => hi0 (by
          have := congrFun h0 i0; have := h i0; simp only [Pi.zero_apply, pos] at *; omega)
        have h2 : (fun j => pos (C j l)) = 0 := by
          ext j; have := h j; simp only [Pi.zero_apply, pos]; omega
        rw [if_neg h1, if_pos h2]; ring
    · simp [hP, hQ]
    · -- the degree is the new column of `gmat`
      congr 3
      funext r
      rw [gmat_append_col_k B0 ks l hkk r]
      change _ = -gmat B0 ks r l + ∑ j, gmat B0 ks r j * pos (sgnCol C l * B l j)
      have hb : ∀ j, gmat B0 ks r j * B j l =
          gmat B0 ks r j * pos (B j l) - gmat B0 ks r j * pos (-B j l) :=
        fun j => by rw [← mul_sub]; congr 1; unfold pos; omega
      have hGBr := hGB r
      rcases hsgn with h | h
      · have hs : sgnCol C l = 1 := by unfold sgnCol; rw [if_pos h]
        have h2 : ∀ j, pos (-C j l) = 0 := fun j => by have := h j; unfold pos; omega
        have h3 : ∀ i, pos (-B i l) = pos (B l i) := fun i => by rw [hBskew l i, neg_neg]
        simp only [hs, one_mul, h2, h3, mul_zero, Finset.sum_const_zero, sub_zero]
        rw [Finset.sum_congr rfl fun i _ => mul_comm (pos (B l i)) (gmat B0 ks r i)]; ring
      · have hs : sgnCol C l = -1 := by
          unfold sgnCol; rw [if_neg]; intro h'; exact hi0 (le_antisymm (h i0) (h' i0))
        have hc : ∀ j, B0 r j * C j l = -(B0 r j * pos (-C j l)) := fun j => by
          rw [← mul_neg]; congr 1; have := h j; unfold pos; omega
        simp only [hb, hc, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hGBr
        have h4 : ∀ j, pos (-1 * B l j) = pos (B j l) := fun j => by
          rw [hBskew j l]; ring_nf
        simp only [hs, h4]
        rw [Finset.sum_congr rfl fun i _ => mul_comm (pos (-B i l)) (gmat B0 ks r i)]
        linarith
  · simp only [CSeed.mutate, Function.update_of_ne hl]
    obtain ⟨P', Q', hP', hQ', hx'⟩ := (⟨P l, Q l, hP l, hQ l, hx l⟩ :
      ∃ P Q : MvPolynomial (Fin n) ℚ, MvPolynomial.constantCoeff P = 1 ∧
        MvPolynomial.constantCoeff Q = 1 ∧
        (clusOf B0 ks).x l = AE B0 P / AE B0 Q * mon (fun i => gmat B0 ks i l, 0))
    refine ⟨P', Q', hP', hQ', ?_⟩
    rw [hx']
    congr 3
    ext r
    rw [gmat_append_col_ne B0 ks k l hl r]

/-- The coherence hypotheses along `ks`. -/
def CoherentPath (B0 : Mat n) (ks : List (Fin n)) : Prop :=
  ∀ q k, q ++ [k] <+: ks →
    (((∀ i, 0 ≤ (seedOf B0 q).C i k) ∨ (∀ i, (seedOf B0 q).C i k ≤ 0)) ∧
      ∃ i, (seedOf B0 q).C i k ≠ 0) ∧
    ∀ r, ∑ j, gmat B0 q r j * (seedOf B0 q).B j k = ∑ j, B0 r j * (seedOf B0 q).C j k

lemma CoherentPath.of_prefix {B0 : Mat n} {ks ks' : List (Fin n)} (h : CoherentPath B0 ks')
    (hp : ks <+: ks') : CoherentPath B0 ks := fun q k hq => h q k (hq.trans hp)

theorem repAt_of_coherent (B0 : Mat n) (hskew : IsSkew B0) (ks : List (Fin n))
    (h : CoherentPath B0 ks) : RepAt B0 ks := by
  induction ks using List.reverseRecOn with
  | nil => exact repAt_nil B0
  | append_singleton ks k ih =>
    obtain ⟨hcoh, hGB⟩ := h ks k (List.prefix_refl _)
    exact repAt_append B0 hskew ks k (ih (h.of_prefix (List.prefix_append _ _))) hcoh hGB

/-- The `g`-vector of `x_{l;ks}` with respect to the initial seed is the `l`-th column of
`gmat B0 ks`. -/
theorem hasGVecAt_init_gmat (B0 : Mat n) (hskew : IsSkew B0) (ks : List (Fin n))
    (h : CoherentPath B0 ks) (l : Fin n) :
    HasGVecAt (clusOf B0 []) ((clusOf B0 ks).x l) (fun i => gmat B0 ks i l) := by
  obtain ⟨P, Q, hP, hQ, hx⟩ := repAt_of_coherent B0 hskew ks h l
  refine ⟨P, Q, prim_of_constantCoeff (by rw [hP]; norm_num),
    prim_of_constantCoeff (by rw [hQ]; norm_num), by rw [AE_eq_aeval]; exact AE_ne_zero hQ, 0, ?_⟩
  rw [AE_eq_aeval, AE_eq_aeval, ymon_zero, mul_one, hx]
  simp only [clusOf_nil, prod_xv_zpow]

/-- Along a coherent path, the exchange binomials are nonzero. -/
theorem exch_ne_zero_of_coherent (B0 : Mat n) (hskew : IsSkew B0) (ks : List (Fin n)) (k : Fin n)
    (h : CoherentPath B0 (ks ++ [k])) : (clusOf B0 ks).exch k ≠ 0 := by
  have h1 := (repAt_of_coherent B0 hskew _ h).x_ne_zero k
  rw [clusOf_append_singleton] at h1
  simp only [CSeed.mutate, Function.update_self] at h1
  intro h0; apply h1; rw [h0, zero_div]

end QuiverMutation
