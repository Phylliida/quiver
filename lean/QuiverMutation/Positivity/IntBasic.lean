import QuiverMutation.Positivity.KSplit

/-!
# Integrality: basic closure properties

`IntUpTo e F`: all coefficients of `F` of degree `≤ e` are integers. `IntG e Φ`: all `U_m = Φ_m(1)` are.
* closed under products and inverses (`intG_mul`, `intG_inv`), ring inverses (`int_ring_inv`);
* `intG_liU`: `exp{q Li_a, ·}` is integral when `q ⟨m,a⟩ ∈ ℤ` for all `m`;
* `kap_liU`: its leading term in degree `tdeg a` is `q y^a`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-- The integers inside `ℚ`. -/
abbrev ZZ : Subring ℚ := (Int.castRingHom ℚ).range

lemma int_mem_ZZ (k : ℤ) : (k : ℚ) ∈ ZZ := ⟨k, rfl⟩

def IntUpTo (e : ℕ) (F : PS n) : Prop := ∀ a, tdeg a ≤ e → coeff a F ∈ ZZ

def IntG (e : ℕ) (Φ : OpFam n) : Prop := ∀ m, IntUpTo e (Φ m 1)

lemma IntUpTo.add {e : ℕ} {F G : PS n} (hF : IntUpTo e F) (hG : IntUpTo e G) : IntUpTo e (F + G) :=
  fun a ha => by rw [map_add]; exact ZZ.add_mem (hF a ha) (hG a ha)

lemma IntUpTo.sub {e : ℕ} {F G : PS n} (hF : IntUpTo e F) (hG : IntUpTo e G) : IntUpTo e (F - G) :=
  fun a ha => by rw [map_sub]; exact ZZ.sub_mem (hF a ha) (hG a ha)

lemma IntUpTo.one (e : ℕ) : IntUpTo e (1 : PS n) := fun a _ => by
  rw [coeff_one]; split_ifs
  · exact ZZ.one_mem
  · exact ZZ.zero_mem

lemma IntUpTo.monom (e : ℕ) (b : Fin n →₀ ℕ) : IntUpTo e (ym b : PS n) := fun a _ => by
  rw [SignCoh.ym, coeff_monomial]; split_ifs
  · exact ZZ.one_mem
  · exact ZZ.zero_mem

lemma tdeg_le_of_antidiagonal {a : Fin n →₀ ℕ} {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)} (hp : p ∈ antidiagonal a) :
    tdeg p.1 ≤ tdeg a ∧ tdeg p.2 ≤ tdeg a := by
  rw [mem_antidiagonal] at hp
  rw [← hp, map_add]; omega

lemma IntUpTo.mul {e : ℕ} {F G : PS n} (hF : IntUpTo e F) (hG : IntUpTo e G) : IntUpTo e (F * G) := by
  intro a ha
  rw [coeff_mul]
  refine ZZ.sum_mem fun p hp => ?_
  have h := tdeg_le_of_antidiagonal hp
  exact ZZ.mul_mem (hF _ (h.1.trans ha)) (hG _ (h.2.trans ha))

lemma IntUpTo.pow {e : ℕ} {F : PS n} (hF : IntUpTo e F) : ∀ k : ℕ, IntUpTo e (F ^ k)
  | 0 => by rw [pow_zero]; exact IntUpTo.one e
  | k + 1 => by rw [pow_succ]; exact (IntUpTo.pow hF k).mul hF

/-- Ring inverses of integral series with constant term `1` are integral. -/
lemma int_ring_inv {e : ℕ} {U V : PS n} (hU : IntUpTo e U) (h0 : coeff 0 U = 1) (h : U * V = 1) :
    IntUpTo e V := by
  classical
  intro a
  induction' hk : tdeg a using Nat.strong_induction_on with k ih generalizing a
  intro ha
  rw [← hk] at ha
  have hc := congrArg (coeff a) h
  rw [coeff_mul, ← Finset.add_sum_erase _ _
    (show ((0 : Fin n →₀ ℕ), a) ∈ antidiagonal a from mem_antidiagonal.2 (zero_add a))] at hc
  simp only [h0, one_mul] at hc
  have : coeff a V = coeff a 1 - ∑ x ∈ (antidiagonal a).erase (0, a), coeff x.1 U * coeff x.2 V := by
    rw [← hc]; ring
  rw [this]
  refine ZZ.sub_mem (IntUpTo.one e a ha) (ZZ.sum_mem fun p hp => ?_)
  obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
  have h2 := tdeg_le_of_antidiagonal hp
  have hp1 : p.1 ≠ 0 := by
    intro h1
    apply hne
    rw [mem_antidiagonal, h1, zero_add] at hp
    exact Prod.ext h1 hp
  have hlt : tdeg p.2 < tdeg a := by
    rw [mem_antidiagonal] at hp
    rw [← hp, map_add]
    have := one_le_tdeg hp1
    omega
  exact ZZ.mul_mem (hU _ (h2.1.trans ha)) (ih _ (hk ▸ hlt) p.2 rfl ((h2.2).trans ha))

variable {B : Mat n} {S : Set (Fin n →₀ ℕ)}

lemma intG_apply {Φ : OpFam n} (hΦ : IsGElt B S Φ) {e : ℕ} (hI : IntG e Φ) (m : Wt n) {F : PS n}
    (hF : IntUpTo e F) : IntUpTo e (Φ m F) := by
  intro a ha
  rw [hΦ.coeff_apply]
  refine ZZ.sum_mem fun p hp => ?_
  have h := tdeg_le_of_antidiagonal hp
  exact ZZ.mul_mem (hF _ (h.1.trans ha)) (hI _ _ (h.2.trans ha))

lemma intG_mul {Φ Ψ : OpFam n} (hΦ : IsGElt B S Φ) {e : ℕ} (hI : IntG e Φ) (hJ : IntG e Ψ) :
    IntG e (Φ * Ψ) := fun m => by
  show IntUpTo e (Φ m (Ψ m 1))
  exact intG_apply hΦ hI m (hJ m)

lemma intG_inv {hS : AddClosed S} {u : (OpFam n)ˣ} (hu : u ∈ G B S hS) {e : ℕ} (hI : IntG e u.val) :
    IntG e (u⁻¹).val := by
  classical
  have hΦ : IsGElt B S u.val := hu
  intro m a
  induction' hk : tdeg a using Nat.strong_induction_on with k ih generalizing a
  intro ha
  rw [← hk] at ha
  have hc := congrArg (coeff a) (val_inv_apply u m 1)
  rw [hΦ.coeff_apply, ← Finset.add_sum_erase _ _
    (show (a, (0 : Fin n →₀ ℕ)) ∈ antidiagonal a from mem_antidiagonal.2 (add_zero a))] at hc
  simp only [hΦ.coeff_one_zero, mul_one] at hc
  have : coeff a ((u⁻¹).val m 1) = coeff a 1 -
      ∑ x ∈ (antidiagonal a).erase (a, 0), coeff x.1 ((u⁻¹).val m 1) * coeff x.2 (u.val (m + bsh B x.1) 1) := by
    rw [← hc]; ring
  rw [this]
  refine ZZ.sub_mem (IntUpTo.one e a ha) (ZZ.sum_mem fun p hp => ?_)
  obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
  have h2 := tdeg_le_of_antidiagonal hp
  have hp2 : p.2 ≠ 0 := by
    intro h1
    apply hne
    rw [mem_antidiagonal, h1, add_zero] at hp
    exact Prod.ext hp h1
  have hlt : tdeg p.1 < tdeg a := by
    rw [mem_antidiagonal] at hp
    rw [← hp, map_add]
    have := one_le_tdeg hp2
    omega
  exact ZZ.mul_mem (ih _ (hk ▸ hlt) p.1 rfl (h2.1.trans ha)) (hI _ _ (h2.2.trans ha))

lemma intG_one (e : ℕ) : IntG e (1 : OpFam n) := fun _ => IntUpTo.one e

/-- Membership of the integral elements of `G B S` is closed under products and inverses. -/
lemma intG_units_mul {hS : AddClosed S} {u v : (OpFam n)ˣ} (hu : u ∈ G B S hS) {e : ℕ}
    (hI : IntG e u.val) (hJ : IntG e v.val) : IntG e (u * v).val :=
  intG_mul (B := B) (S := S) hu hI hJ

/-! ### Integral ray elements -/

lemma expS_nat_smul_logS {X : PS n} (hX : DegGe tdeg 1 X) (j : ℕ) :
    expS ((j : ℚ) • logS (1 + X)) = (1 + X) ^ j := by
  induction j with
  | zero => simp [expS_zero']
  | succ j ih =>
    rw [Nat.cast_succ, add_smul, one_smul, ← expS_add ((degGe_logS _).smul _) (degGe_logS _), ih,
      expS_logS_one_add hX, pow_succ]

lemma intUpTo_expS_int {X : PS n} (hX : DegGe tdeg 1 X) {e : ℕ} (hXi : IntUpTo e X) (k : ℤ) :
    IntUpTo e (expS ((k : ℚ) • logS (1 + X))) := by
  have hb : IntUpTo e (1 + X) := (IntUpTo.one e).add hXi
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · rw [Int.cast_natCast, expS_nat_smul_logS hX]; exact hb.pow j
  · refine int_ring_inv (U := (1 + X) ^ j) (hb.pow j) ?_ ?_
    · rw [← expS_nat_smul_logS hX]; exact coeff_zero_expS _ ((degGe_logS _).smul _)
    · rw [← expS_nat_smul_logS hX, expS_add ((degGe_logS _).smul _) ((degGe_logS _).smul _)]
      push_cast
      rw [← add_smul, add_neg_cancel, zero_smul, expS_zero']

variable (hB : IsSkew B)

lemma intG_liU {a : Fin n →₀ ℕ} (ha : a ≠ 0) (q : ℚ) (hq : ∀ m : Wt n, q * pair m a ∈ ZZ) (e : ℕ) :
    IntG e (liU hB a q).val := by
  intro m
  rw [liU_one hB ha]
  obtain ⟨k, hk⟩ := hq m
  rw [← hk]
  exact intUpTo_expS_int (degGe_ym ha) (IntUpTo.monom e a) k

include hB in
/-- The leading term of `exp{q Li_a, ·}` in degree `tdeg a` is `q y^a`. -/
lemma kap_liU {a : Fin n →₀ ℕ} (ha : a ≠ 0) (q : ℚ) :
    kap tdeg (tdeg a) (liU hB a q).val = q • ym a := by
  classical
  have hd : 1 ≤ tdeg a := one_le_tdeg ha
  have h0 : coeff 0 (q • (ym a : PS n)) = 0 := by
    rw [coeff_smul, ym, coeff_monomial, if_neg (Ne.symm ha), mul_zero]
  have hs : SuppIn (Sall n) (q • (ym a : PS n)) := fun x hx _ => hx
  set X := expU hB AddClosed.sall h0 hs
  have hX : kap tdeg (tdeg a) X.val = q • ym a := by
    rw [expU_val]
    refine kap_expG B hd h0 fun x hx => ?_
    rw [coeff_smul, ym, coeff_monomial] at hx
    split_ifs at hx with h
    · rw [h]
    · simp at hx
  have hm := liU_mem hB a q
  have hXm : X ∈ G B (Sall n) AddClosed.sall := expU_mem _ _ _ _
  have hdiff : X⁻¹ * liU hB a q ∈ G B (geS (Sall n) tdeg (tdeg a + 1)) (AddClosed.sall.geS _ _) := by
    refine inv_mul_mem_geS AddClosed.sall hXm hm fun m => ?_
    rw [expU_val, liU, expU_val]
    refine (expG_eqUpTo_of B (degGe_one_of_coeff_zero h0) ?_ m 1).symm
    intro x hx
    by_contra hlt
    push_neg at hlt
    apply hx
    rw [map_sub, coeff_smul, coeff_smul, ym, coeff_monomial]
    by_cases hxa : x = a
    · subst hxa
      have : coeff x (liH x) = 1 := by
        have := coeff_liH_smul ha (t := 1) one_ne_zero
        rw [one_smul] at this; rw [this]; simp [liC]
      rw [this, if_pos rfl, sub_self]
    · rw [if_neg hxa, coeff_liH_of_not (fun t ht hxt => ?_)]
      · simp
      rcases Nat.lt_or_ge t 2 with h | h
      · interval_cases t
        · exact ht rfl
        · exact hxa (by rw [hxt, one_smul])
      · rw [hxt, map_nsmul, smul_eq_mul] at hlt
        nlinarith
  have hk := kap_eq_zero_of_geS (B := B) AddClosed.sall hd hdiff
  have e1 : liU hB a q = X * (X⁻¹ * liU hB a q) := by group
  set T := geS (Sall n) tdeg (tdeg a)
  have hT : AddClosed T := AddClosed.sall.geS _ _
  have hsT : SuppIn T (q • (ym a : PS n)) := by
    intro x hx0 hx
    rw [coeff_smul, ym, coeff_monomial] at hx
    split_ifs at hx with h
    · rw [h]; exact ⟨ha, le_rfl⟩
    · simp at hx
  have hXT : X ∈ G B T hT := by
    have : X = expU hB hT h0 hsT := Units.ext rfl
    rw [this]; exact expU_mem _ _ _ _
  have hmT : liU hB a q ∈ G B T hT := liU_mem_of hB a q hT fun t ht => ⟨by
    intro h; rw [smul_eq_zero] at h; exact h.elim (fun h' => by omega) ha, by
    rw [map_nsmul, smul_eq_mul]; exact Nat.le_mul_of_pos_left _ ht⟩
  rw [e1, Units.val_mul, IsGElt.kap_mul (show IsGElt _ _ _ from hXT)
    (show IsGElt _ _ _ from (G B _ _).mul_mem ((G B _ _).inv_mem hXT) hmT) geS_ge hd, hX, hk, add_zero]

end QuiverMutation.Positivity
