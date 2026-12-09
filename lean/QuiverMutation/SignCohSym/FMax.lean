import QuiverMutation.SignCoh.Conseq

/-!
# The unique maximal monomial of `F`-polynomials (FZ IV, Conj. 5.5) for skew-symmetric `B0`

[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: coefficients*, arXiv:math/0602259.

* `recip` — **[FZ IV, Prop. 5.3]** (reciprocity), unconditional: for every `B0` (skew-symmetric, so that the library's
  `Laurent.Fpoly` recursion is available for `B0` and `-B0`) and every path, `F^{B0}_{ℓ;t}(y) = y^{h_ℓ} F^{-B0}_{ℓ;t}(y⁻¹)`
  for some `h_ℓ ∈ ℤⁿ`, as an identity of Laurent polynomials. Proof: induction along the path, jointly with the
  tropical identity `C^{-B0}_t = C^{B0}_t + H_t B_t` (`H_t` with columns `h_ℓ`); the exchange relation of `F^{-B0}`
  at `y⁻¹` becomes the exchange relation of `F^{B0}` up to the monomial `y^{h'_k - h_k}`, with
  `h'_k = [c'_k]_+ + Σ_i [-b_ik]_+ h_i + [-c_k]_+ - h_k`.
* `Fpoly_max_monomial` — **[FZ IV, Conj. 5.5]** for skew-symmetric `B0`: each `F_{ℓ;t}` has a monomial `y^e` with
  coefficient `1` that is divisible by every occurring monomial (hence the unique monomial of maximal degree). From
  `recip` and [FZ IV, Conj. 5.4] for `-B0` (`SignCoh.Fpoly_constantCoeff`).
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh QuiverMutation.Laurent AddMonoidAlgebra

variable {n : ℕ}

/-! ### Laurent polynomials in `y` -/

/-- Laurent polynomials `ℤ[y^{±1}]`. -/
abbrev Lr (n : ℕ) := AddMonoidAlgebra ℤ (Fin n →₀ ℤ)

/-- The inclusion `ℤ[y] → ℤ[y^{±1}]`. -/
noncomputable def iota : MvPolynomial (Fin n) ℤ →+* Lr n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

/-- The substitution `y ↦ y⁻¹`. -/
noncomputable def sig : Lr n →+* Lr n := AddMonoidAlgebra.mapDomainRingHom ℤ negAddMonoidHom

/-- The Laurent monomial `y^f`. -/
noncomputable def monF (f : Fin n → ℤ) : Lr n := AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm f) 1

lemma monF_add (f g : Fin n → ℤ) : monF f * monF g = monF (f + g) := by
  rw [monF, monF, monF, single_mul_single, mul_one]
  congr 1
  ext j; simp

lemma monF_zero : monF (0 : Fin n → ℤ) = 1 := by
  rw [monF, one_def]
  congr 1
  ext j; simp

lemma monF_neg_mul (f : Fin n → ℤ) : monF (-f) * monF f = 1 := by
  rw [monF_add, neg_add_cancel, monF_zero]

lemma monF_pow (f : Fin n → ℤ) (e : ℕ) : monF f ^ e = monF ((e : ℤ) • f) := by
  induction e with
  | zero => simp [monF_zero]
  | succ e ih => rw [pow_succ, ih, monF_add]; congr 1; push_cast; rw [add_smul, one_smul]

lemma monF_sum (f : Fin n → Fin n → ℤ) : monF (∑ i, f i) = ∏ i, monF (f i) := by
  classical
  have : ∀ s : Finset (Fin n), monF (∑ i ∈ s, f i) = ∏ i ∈ s, monF (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [monF_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, monF_add]
  exact this _

lemma sig_monF (f : Fin n → ℤ) : sig (monF f) = monF (-f) := by
  rw [sig, mapDomainRingHom_apply, monF, monF]
  rw [show (AddMonoidAlgebra.mapDomain (⇑(negAddMonoidHom : (Fin n →₀ ℤ) →+ (Fin n →₀ ℤ)))
      (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm f) (1 : ℤ)) : Lr n) =
      AddMonoidAlgebra.single (-(Finsupp.equivFunOnFinite.symm f)) 1 from mapDomain_single]
  congr 1
  ext j; simp

lemma iota_X (j : Fin n) : iota (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) = monF (Pi.single j 1) := by
  rw [iota, mapDomainRingHom_apply, monF]
  rw [show (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) = AddMonoidAlgebra.single (Finsupp.single j 1) 1 from rfl,
    mapDomain_single]
  congr 1
  ext l; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

lemma iota_prodX (e : Fin n → ℕ) :
    iota (∏ j, (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ e j) = monF (fun j => (e j : ℤ)) := by
  simp only [map_prod, map_pow, iota_X, monF_pow, ← monF_sum]
  congr 1
  ext l
  simp [Finset.sum_apply, Pi.single_apply]

lemma iota_injective : Function.Injective (iota (n := n)) := by
  intro a b h
  rw [iota, mapDomainRingHom_apply, mapDomainRingHom_apply] at h
  exact Finsupp.mapDomain_injective (Finsupp.mapRange_injective _ (by simp) Nat.cast_injective) h

/-- `G(y) = y^h F(y⁻¹)`. -/
def Rev (F G : MvPolynomial (Fin n) ℤ) (h : Fin n → ℤ) : Prop := iota G = monF h * sig (iota F)

lemma Rev.sig_eq {F G : MvPolynomial (Fin n) ℤ} {h : Fin n → ℤ} (hr : Rev F G h) :
    sig (iota F) = monF (-h) * iota G := by
  rw [hr, ← mul_assoc, monF_neg_mul, one_mul]

lemma sig_iota_prod {F G : Fin n → MvPolynomial (Fin n) ℤ} {H : Fin n → Fin n → ℤ}
    (hr : ∀ i, Rev (F i) (G i) (H i)) (e : Fin n → ℕ) :
    sig (iota (∏ i, F i ^ e i)) = monF (-∑ i, (e i : ℤ) • H i) * iota (∏ i, G i ^ e i) := by
  simp only [map_prod, map_pow, fun i => (hr i).sig_eq, mul_pow, Finset.prod_mul_distrib, monF_pow, ← monF_sum]
  congr 2
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_neg]

/-! ### Reciprocity [FZ IV, Prop. 5.3] -/

lemma negMut (k : Fin n) (B : Mat n) : mutate k (-B) = -mutate k B := by
  ext i j; simp only [mutate, Matrix.neg_apply, neg_neg]; split_ifs <;> ring

lemma negMutSeq (ks : List (Fin n)) (B : Mat n) : mutateSeq ks (-B) = -mutateSeq ks B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp only [mutateSeq, List.foldl_cons] at ih ⊢; rw [negMut, ih]

lemma pos_sub_pos_neg (x : ℤ) : pos x - pos (-x) = x := by
  unfold pos; rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by omega)]; ring
  · rw [max_eq_right h, max_eq_left (by omega)]; ring

lemma toNat_pos (x : ℤ) : ((pos x).toNat : ℤ) = pos x := Int.toNat_of_nonneg (le_max_right _ _)

lemma isSkew_neg' {B : Mat n} (h : IsSkew B) : IsSkew (-B) := fun i j => by
  simp only [Matrix.neg_apply, h i j]

/-- The `pos`-identity behind the update of `C^{-B0}_t = C^{B0}_t + H_t B_t` at a mutation. -/
lemma trop_step (x c u v β : ℤ) (hx : x = c + u - v) :
    pos x * pos (-β) - pos (-x) * pos β =
      pos c * pos β - pos (-c) * pos (-β) + u * pos β - v * pos (-β) - (pos x + v + pos (-c)) * β := by
  have h1 := pos_sub_pos_neg x
  have h2 := pos_sub_pos_neg c
  unfold pos at *
  rcases le_total 0 β with hb | hb
  · rw [max_eq_left hb, max_eq_right (by omega : -β ≤ 0)]
    linear_combination β * (h1 - h2 + hx)
  · rw [max_eq_right hb, max_eq_left (by omega : 0 ≤ -β)]
    ring

/-- The algebra of the exchange step for `Rev`. -/
lemma fstep_alg {sF iG iG'' iP iQ : Lr n} {hl a1 a2 a3 a4 S1 S2 E : Fin n → ℤ}
    (e1 : sF * (monF (-hl) * iG) = monF (-a1) * (monF (-S1) * iP) + monF (-a2) * (monF (-S2) * iQ))
    (e2 : iG'' * iG = monF a3 * iQ + monF a4 * iP)
    (ex1 : -a1 + -S1 = E + a4) (ex2 : -a2 + -S2 = E + a3) (hG : iG ≠ 0) :
    iG'' = monF (-E + -hl) * sF := by
  have h1 : sF * monF (-hl) * iG = monF E * iG'' * iG := by
    calc sF * monF (-hl) * iG = monF (-a1) * (monF (-S1) * iP) + monF (-a2) * (monF (-S2) * iQ) := by
          rw [← e1]; ring
      _ = monF (-a1 + -S1) * iP + monF (-a2 + -S2) * iQ := by rw [← monF_add, ← monF_add]; ring
      _ = monF E * (monF a3 * iQ + monF a4 * iP) := by rw [ex1, ex2, ← monF_add, ← monF_add]; ring
      _ = monF E * iG'' * iG := by rw [← e2]; ring
  have h2 := mul_right_cancel₀ hG h1
  calc iG'' = monF (-E) * (monF E * iG'') := by rw [← mul_assoc, monF_neg_mul, one_mul]
    _ = monF (-E) * (sF * monF (-hl)) := by rw [h2]
    _ = monF (-E + -hl) * sF := by rw [← monF_add]; ring

/-- **[FZ IV, Prop. 5.3]** (reciprocity) for skew-symmetric `B0`: `F^{B0}_{ℓ;t}(y) = y^{h_ℓ} F^{-B0}_{ℓ;t}(y⁻¹)`,
together with `C^{-B0}_t = C^{B0}_t + H_t B_t`. -/
theorem recip {B0 : Mat n} (hB0 : IsSkew B0) : ∀ ks : List (Fin n), ∃ H : Fin n → Fin n → ℤ,
    (∀ l, Rev (Fpoly (-B0) ks l) (Fpoly B0 ks l) (H l)) ∧
      ∀ j l, (seedOf (-B0) ks).C j l = (seedOf B0 ks).C j l + ∑ i, H i j * mutateSeq ks B0 i l := by
  have hN := isSkew_neg' hB0
  intro ks
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨0, fun l => ?_, fun j l => ?_⟩
    · rw [Rev, Fpoly_nil hB0, Fpoly_nil hN, map_one, map_one, Pi.zero_apply, monF_zero, one_mul]
    · simp
  | append_singleton ks k ih =>
    obtain ⟨H, hR, hC⟩ := ih
    set b := mutateSeq ks B0 with hb
    set C := (seedOf B0 ks).C with hCdef
    set C' := (seedOf (-B0) ks).C with hC'def
    have hbkk : b k k = 0 := by
      have h := mutateSeq_isSkew ks hB0 k k
      change b k k = -b k k at h
      omega
    set v : Fin n → ℤ := fun j => ∑ i, pos (-b i k) * H i j with hv
    set u : Fin n → ℤ := fun j => ∑ i, pos (b i k) * H i j with hu
    set hk : Fin n → ℤ := fun j => pos (C' j k) + v j + pos (-C j k) - H k j with hhk
    have huv : ∀ j, ∑ i, H i j * b i k = u j - v j := fun j => by
      rw [hu, hv]; simp only; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := pos_sub_pos_neg (b i k); linear_combination (-(H i j)) * this
    refine ⟨fun l => if l = k then hk else H l, fun l => ?_, fun j l => ?_⟩
    · by_cases hl : l = k
      · subst hl
        simp only [if_true]
        have eB := Fpoly_append_self hB0 ks l
        have eN := Fpoly_append_self hN ks l
        rw [negMutSeq] at eN
        simp only [Matrix.neg_apply, neg_neg] at eN
        have e1 := congrArg (fun p => sig (iota p)) eN
        have e2 := congrArg iota eB
        simp only [map_mul, map_add] at e1 e2
        rw [sig_iota_prod hR, sig_iota_prod hR, iota_prodX, iota_prodX, sig_monF, sig_monF,
          (hR l).sig_eq] at e1
        rw [iota_prodX, iota_prodX] at e2
        set E : Fin n → ℤ := fun j => -pos (C' j l) - v j - pos (-C j l) with hE
        have ex1 : -(fun j => (((pos (C' j l)).toNat : ℕ) : ℤ)) +
            -∑ i, (((pos (-b i l)).toNat : ℕ) : ℤ) • H i = E + fun j => (((pos (-C j l)).toNat : ℕ) : ℤ) := by
          funext j
          simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toNat_pos, hE, hv]
          ring
        have ex2 : -(fun j => (((pos (-C' j l)).toNat : ℕ) : ℤ)) +
            -∑ i, (((pos (b i l)).toNat : ℕ) : ℤ) • H i = E + fun j => (((pos (C j l)).toNat : ℕ) : ℤ) := by
          funext j
          simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toNat_pos, hE]
          have h1 := pos_sub_pos_neg (C' j l)
          have h2 := pos_sub_pos_neg (C j l)
          have h3 := hC j l
          rw [huv j] at h3
          simp only [hu] at h3
          linear_combination h1 - h2 + h3
        have hG : iota (Fpoly B0 ks l) ≠ 0 := fun h =>
          Fpoly_ne_zero hB0 ks l (iota_injective (h.trans (map_zero _).symm))
        rw [Rev, fstep_alg e1 e2 ex1 ex2 hG]
        congr 2
        funext j; simp only [Pi.add_apply, Pi.neg_apply, hE, hhk]; ring
      · simp only [if_neg hl]; rw [Fpoly_append_ne hB0 ks hl, Fpoly_append_ne hN ks hl]; exact hR l
    · have hBN : (seedOf (-B0) ks).B = -b := by rw [seedOf_B, negMutSeq]
      have hBB : (seedOf B0 ks).B = b := by rw [seedOf_B]
      rw [seedOf_append_singleton, seedOf_append_singleton, mutateSeq_append]
      show (Seed.mutate k (seedOf (-B0) ks)).C j l = (Seed.mutate k (seedOf B0 ks)).C j l +
        ∑ i, (if i = k then hk else H i) j * mutate k b i l
      simp only [Seed.mutate, hBN, hBB, ← hCdef, ← hC'def, Matrix.neg_apply, neg_neg]
      by_cases hlk : l = k
      · subst hlk
        simp only [if_true]
        have hpt : ∀ i, (if i = l then hk else H i) j * mutate l b i l = -(H i j * b i l) := by
          intro i
          by_cases hi : i = l
          · subst hi; simp [mutate, hbkk]
          · simp [mutate, hi]
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_neg_distrib, hC j l]
        ring
      · simp only [if_neg hlk]
        have hpt : ∀ i, (if i = k then hk else H i) j * mutate k b i l =
            H i j * b i l + pos (b i k) * H i j * pos (b k l) - pos (-b i k) * H i j * pos (-b k l) +
              (if i = k then -(hk j + H k j) * b k l else 0) := by
          intro i
          by_cases hi : i = k
          · subst hi; simp [mutate, hlk, hbkk, pos]; ring
          · simp [mutate, hi, hlk]; ring
        rw [Finset.sum_congr rfl (fun i _ => hpt i)]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          if_true, ← Finset.sum_mul]
        have hu' : ∑ i, pos (b i k) * H i j = u j := rfl
        have hv' : ∑ i, pos (-b i k) * H i j = v j := rfl
        have hkj : hk j = pos (C' j k) + v j + pos (-C j k) - H k j := rfl
        rw [hu', hv', hkj]
        have ht := trop_step (C' j k) (C j k) (u j) (v j) (b k l) (by rw [hC j k, huv j]; ring)
        linear_combination hC j l + ht


/-! ### The maximal monomial [FZ IV, Conj. 5.5] -/

/-- `ℕⁿ → ℤⁿ`. -/
noncomputable def castV : (Fin n →₀ ℕ) →+ (Fin n →₀ ℤ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

lemma castV_injective : Function.Injective (castV (n := n)) :=
  Finsupp.mapRange_injective _ (by simp) Nat.cast_injective

lemma iota_apply_castV (F : MvPolynomial (Fin n) ℤ) (m : Fin n →₀ ℕ) :
    (iota F) (castV m) = MvPolynomial.coeff m F := by
  rw [iota, mapDomainRingHom_apply]
  exact Finsupp.mapDomain_apply castV_injective F m

lemma iota_apply_notin (F : MvPolynomial (Fin n) ℤ) {z : Fin n →₀ ℤ} (hz : z ∉ Set.range (castV (n := n))) :
    (iota F) z = 0 := by
  rw [iota, mapDomainRingHom_apply]
  exact Finsupp.mapDomain_notin_range F z hz

lemma sig_apply (f : Lr n) (y : Fin n →₀ ℤ) : (sig f) y = f (-y) := by
  rw [sig, mapDomainRingHom_apply]
  have := Finsupp.mapDomain_apply (f := (negAddMonoidHom : (Fin n →₀ ℤ) →+ (Fin n →₀ ℤ)))
    neg_injective f (-y)
  simpa using this

lemma monF_mul_apply (h : Fin n → ℤ) (f : Lr n) (z : Fin n →₀ ℤ) :
    (monF h * f) z = f (-(Finsupp.equivFunOnFinite.symm h) + z) := by
  rw [monF, single_mul_apply, one_mul]

/-- **[FZ IV, Conj. 5.5]** for every skew-symmetric `B0`: each `F`-polynomial `F_{ℓ;t}` has a monomial `y^e` with
coefficient `1` that is divisible by every monomial occurring in `F_{ℓ;t}`; in particular `y^e` is its unique monomial
of maximal degree (`Fpoly_max_monomial'`). -/
theorem Fpoly_max_monomial {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    ∃ e : Fin n →₀ ℕ, MvPolynomial.coeff e (Fpoly B0 ks l) = 1 ∧
      ∀ m ∈ (Fpoly B0 ks l).support, m ≤ e := by
  obtain ⟨H, hR, -⟩ := recip hB0 ks
  have hrev := hR l
  set hh := Finsupp.equivFunOnFinite.symm (H l) with hhh
  -- coefficients of `F^{B0}` through those of `F^{-B0}`
  have key : ∀ z, (iota (Fpoly B0 ks l)) z = (iota (Fpoly (-B0) ks l)) (hh - z) := fun z => by
    rw [hrev, monF_mul_apply, sig_apply, ← hhh]; congr 1; abel
  have hc0 : MvPolynomial.coeff 0 (Fpoly (-B0) ks l) = 1 := by
    have := Fpoly_constantCoeff (isSkew_neg' hB0) ks l
    rwa [MvPolynomial.constantCoeff_eq] at this
  -- `y^h` occurs in `F^{B0}` with coefficient `1`, so `h ∈ ℕⁿ`
  have hhv : (iota (Fpoly B0 ks l)) hh = 1 := by
    rw [key, sub_self, show (0 : Fin n →₀ ℤ) = castV 0 from (map_zero _).symm, iota_apply_castV, hc0]
  obtain ⟨e, he⟩ : hh ∈ Set.range (castV (n := n)) := by
    by_contra hn; rw [iota_apply_notin _ hn] at hhv; exact zero_ne_one hhv
  refine ⟨e, ?_, fun m hm => ?_⟩
  · rw [← iota_apply_castV, he, hhv]
  · rw [MvPolynomial.mem_support_iff, ← iota_apply_castV, key, ← he] at hm
    obtain ⟨m', hm'⟩ : castV e - castV m ∈ Set.range (castV (n := n)) := by
      by_contra hn; exact hm (iota_apply_notin _ hn)
    have : e = m + m' := castV_injective (by rw [map_add, hm']; abel)
    rw [this]; exact le_self_add

/-- [FZ IV, Conj. 5.5], degree form: the monomial `y^e` of `Fpoly_max_monomial` is the unique monomial of maximal
total degree of `F_{ℓ;t}`. -/
theorem Fpoly_max_monomial' {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    ∃ e ∈ (Fpoly B0 ks l).support, MvPolynomial.coeff e (Fpoly B0 ks l) = 1 ∧
      (∀ m ∈ (Fpoly B0 ks l).support, m ≤ e) ∧
        ∀ m ∈ (Fpoly B0 ks l).support, m ≠ e → m.degree < e.degree := by
  obtain ⟨e, he1, hle⟩ := Fpoly_max_monomial hB0 ks l
  refine ⟨e, by rw [MvPolynomial.mem_support_iff, he1]; exact one_ne_zero, he1, hle, fun m hm hne => ?_⟩
  obtain ⟨m', rfl⟩ := exists_add_of_le (hle m hm)
  have hm' : m' ≠ 0 := fun h => hne (by rw [h, add_zero])
  rw [map_add]
  have : 0 < m'.degree := by
    rw [Nat.pos_iff_ne_zero]; intro h; exact hm' ((Finsupp.degree_eq_zero_iff m').1 h)
  omega

end QuiverMutation.SignCohSym
