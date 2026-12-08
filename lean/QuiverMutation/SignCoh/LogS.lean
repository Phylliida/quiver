import QuiverMutation.SignCoh.Decomp

/-!
# Exponential and logarithm of power series

`expS X = Σ X^k / k!` (`X` without constant term), `logS U = Σ_{k ≥ 1} (-1)^{k+1} (U-1)^k / k` (`U` with constant
term `1`). The logarithm is characterized by `E_m(log U) · U = E_m(U)` (`euler_logS_mul`), which gives
`log (U V) = log U + log V` and `log (exp X) = X`; it commutes with continuous ring endomorphisms (`logS_map`).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-- `exp` of a series. -/
noncomputable def expS (X : PS n) : PS n := dsum fun k => ((k.factorial : ℚ)⁻¹) • X ^ k

/-- `log` of a series. -/
noncomputable def logS (U : PS n) : PS n :=
  dsum fun k => if k = 0 then 0 else (((-1) ^ (k + 1) / k : ℚ)) • (U - 1) ^ k

/-- Partial sums of `log`. -/
noncomputable def logPart (N : ℕ) (U : PS n) : PS n :=
  ∑ k ∈ range (N + 1), if k = 0 then 0 else (((-1) ^ (k + 1) / k : ℚ)) • (U - 1) ^ k

lemma DegGe.pow {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {X : PS n} (h : DegGe f d X) (k : ℕ) :
    DegGe f (k * d) (X ^ k) := by
  induction k with
  | zero => simpa using DegGe.of_zero (f := f) (1 : PS n)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

lemma logS_eqUpTo {U : PS n} (hU : DegGe tdeg 1 (U - 1)) (N : ℕ) : EqUpTo N (logS U) (logPart N U) := by
  refine dsum_eqUpTo (fun k => ?_) N
  split_ifs with hk
  · exact DegGe.zero
  · exact ((hU.pow k).smul _).mono (by simp)

lemma expS_eqUpTo {X : PS n} (hX : DegGe tdeg 1 X) (N : ℕ) :
    EqUpTo N (expS X) (∑ k ∈ range (N + 1), ((k.factorial : ℚ)⁻¹) • X ^ k) :=
  dsum_eqUpTo (fun k => ((hX.pow k).smul _).mono (by simp)) N

lemma euler_pow (m : Wt n) (X : PS n) (k : ℕ) :
    euler m (X ^ (k + 1)) = ((k + 1 : ℕ) : ℚ) • (X ^ k * euler m X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, euler_mul, ih, smul_mul_assoc,
      show X ^ k * euler m X * X = X ^ (k + 1) * euler m X by ring]
    rw [show ((k + 1 + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) + 1 by push_cast; ring, add_smul, one_smul]

lemma DegGe.dsum_f {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {X : ℕ → PS n} (hX : ∀ k, DegGe f d (X k)) :
    DegGe f d (SignCoh.dsum X) := fun a ha => by
  rw [coeff_dsum] at ha
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact hX k a hk

lemma dsum_single_one {F : PS n} (hF : DegGe tdeg 1 F) : dsum (fun k => if k = 1 then F else 0) = F := by
  ext c
  rw [coeff_dsum]
  by_cases h0 : tdeg c = 0
  · have : c = 0 := (Finsupp.degree_eq_zero_iff c).1 (by simpa [tdeg] using h0)
    subst this
    have hz : coeff 0 F = 0 := by by_contra hne; have := hF 0 hne; simp at this
    simp [hz]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h1; exact absurd (mem_range.2 (by omega)) h1

lemma EqUpTo.euler {N : ℕ} {F G : PS n} (m : Wt n) (h : EqUpTo N F G) : EqUpTo N (euler m F) (euler m G) :=
  fun a ha => by rw [coeff_euler, coeff_euler, h a ha]

lemma neg_sub_pow_eq (U : PS n) (j : ℕ) : (1 - U) ^ j = ((-1 : ℚ) ^ j) • (U - 1) ^ j := by
  rw [show 1 - U = (-1 : ℚ) • (U - 1) by rw [neg_one_smul, neg_sub], smul_pow]

lemma coeff_zero_logS (U : PS n) : coeff 0 (logS U) = 0 := by
  simp [logS, coeff_dsum]

/-- The logarithmic derivative of `log`. -/
theorem euler_logS_mul {U : PS n} (hU : DegGe tdeg 1 (U - 1)) (m : Wt n) :
    euler m (logS U) * U = euler m U := by
  refine eq_of_eqUpTo fun N => ?_
  have hE : EqUpTo N (euler m (logS U)) (euler m (logPart (N + 1) U)) :=
    EqUpTo.euler m ((logS_eqUpTo hU (N + 1)).mono (Nat.le_succ N))
  have hcomp : euler m (logPart (N + 1) U) = (∑ j ∈ range (N + 1), (1 - U) ^ j) * euler m U := by
    simp only [logPart, map_sum]
    rw [Finset.sum_range_succ', Finset.sum_mul, if_pos rfl, map_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (Nat.succ_ne_zero j), map_smul, euler_pow, map_sub, euler_one, sub_zero, smul_smul, neg_sub_pow_eq, smul_mul_assoc]
    congr 1
    have : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hcomp] at hE
  refine (hE.mul (EqUpTo.refl U)).trans ?_
  have hg : (∑ j ∈ range (N + 1), (1 - U) ^ j) * euler m U * U =
      euler m U - euler m U * (1 - U) ^ (N + 1) := by
    have := geom_sum_mul_neg (1 - U) (N + 1)
    rw [sub_sub_cancel] at this
    rw [mul_comm _ (euler m U), mul_assoc, this]; ring
  rw [hg]
  apply EqUpTo.of_degGe
  have h1 : DegGe tdeg 1 (1 - U) := by rw [← neg_sub]; exact hU.neg
  simpa using ((DegGe.of_zero (euler m U)).mul (h1.pow (N + 1))).neg

lemma isUnit_of_coeff_zero_one {W : PS n} (hW : coeff 0 W = 1) : IsUnit W := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hW]; exact isUnit_one

/-- Uniqueness of a logarithmic primitive. -/
lemma eq_of_euler_mul {L L' W : PS n} (hW : coeff 0 W = 1) (h0 : coeff 0 L = coeff 0 L')
    (h : ∀ m, euler m L * W = euler m L' * W) : L = L' := by
  have hu := isUnit_of_coeff_zero_one hW
  have h' : ∀ m, euler m (L - L') = 0 := fun m => by
    rw [map_sub, sub_eq_zero]; exact hu.mul_left_injective (h m)
  have := euler_injective_off_const h' (by rw [map_sub, h0, sub_self])
  exact sub_eq_zero.1 this

lemma coeff_zero_of_degGe_one {X : PS n} (h : DegGe tdeg 1 X) : coeff 0 X = 0 := by
  by_contra hne; have := h 0 hne; simp at this

/-- `log (U V) = log U + log V`. -/
theorem logS_mul {U V : PS n} (hU : DegGe tdeg 1 (U - 1)) (hV : DegGe tdeg 1 (V - 1)) :
    logS (U * V) = logS U + logS V := by
  have hUV : DegGe tdeg 1 (U * V - 1) := by
    have e : U * V - 1 = (U - 1) * V + (V - 1) := by ring
    rw [e]
    exact (show DegGe tdeg 1 ((U - 1) * V) by simpa using hU.mul (DegGe.of_zero V)).add hV
  have hc : ∀ {W : PS n}, DegGe tdeg 1 (W - 1) → coeff 0 W = 1 := fun {W} hW => by
    have := coeff_zero_of_degGe_one hW
    rw [map_sub, sub_eq_zero] at this; simpa using this
  refine eq_of_euler_mul (hc hUV) (by rw [map_add, coeff_zero_logS, coeff_zero_logS, coeff_zero_logS,
    add_zero]) fun m => ?_
  rw [euler_logS_mul hUV, map_add, add_mul, euler_mul,
    show euler m (logS U) * (U * V) = (euler m (logS U) * U) * V by ring,
    show euler m (logS V) * (U * V) = U * (euler m (logS V) * V) by ring,
    euler_logS_mul hU, euler_logS_mul hV]

lemma euler_expS (m : Wt n) {X : PS n} (hX : DegGe tdeg 1 X) : euler m (expS X) = euler m X * expS X := by
  refine eq_of_eqUpTo fun N => ?_
  refine (EqUpTo.euler m ((expS_eqUpTo hX (N + 1)).mono (Nat.le_succ N))).trans ?_
  refine EqUpTo.trans ?_ ((EqUpTo.refl _).mul (expS_eqUpTo hX N)).symm
  rw [Finset.sum_range_succ', map_add, map_sum, Finset.mul_sum]
  simp only [pow_zero, map_smul, euler_one, smul_zero, add_zero]
  refine EqUpTo.sum _ fun j _ => ?_
  rw [euler_pow, smul_smul, mul_smul_comm]
  have : ((((j + 1).factorial : ℕ) : ℚ)⁻¹ * ((j + 1 : ℕ) : ℚ)) = ((j.factorial : ℕ) : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast
    have : ((j : ℚ) + 1) ≠ 0 := by positivity
    have : ((j.factorial : ℚ)) ≠ 0 := by positivity
    field_simp
  rw [this, mul_comm (X ^ j)]; exact EqUpTo.refl _

lemma coeff_zero_expS (X : PS n) (hX : DegGe tdeg 1 X) : coeff 0 (expS X) = 1 := by
  simp only [expS, coeff_dsum, map_zero, zero_add, Finset.range_one, Finset.sum_singleton]
  simp

/-- `log (exp X) = X`. -/
theorem logS_expS {X : PS n} (hX : DegGe tdeg 1 X) : logS (expS X) = X := by
  have hE : DegGe tdeg 1 (expS X - 1) := by
    intro a ha
    by_contra hlt
    have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
    subst this
    apply ha; rw [map_sub, coeff_zero_expS X hX]; simp
  refine eq_of_euler_mul (coeff_zero_expS X hX) (by rw [coeff_zero_logS, coeff_zero_of_degGe_one hX])
    fun m => ?_
  rw [euler_logS_mul hE, euler_expS m hX]

/-- `log` commutes with continuous unital multiplicative maps. -/
theorem logS_map {T : PS n →ₗ[ℚ] PS n} (hT : IsCont T) (hmul : ∀ F G, T (F * G) = T F * T G)
    (h1 : T 1 = 1) {U : PS n} (hU : DegGe tdeg 1 (U - 1)) : logS (T U) = T (logS U) := by
  have hTU : DegGe tdeg 1 (T U - 1) := by
    rw [← h1, ← map_sub]; exact hT _ _ hU
  have hpow : ∀ k, T ((U - 1) ^ k) = (T U - 1) ^ k := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, hmul, ih, map_sub, h1, pow_succ]
  refine eq_of_eqUpTo fun N => ?_
  refine (logS_eqUpTo hTU N).trans (EqUpTo.trans ?_ (hT.eqUpTo (logS_eqUpTo hU N)).symm)
  simp only [logPart, map_sum]
  refine EqUpTo.sum _ fun k _ => ?_
  split_ifs
  · simp; exact EqUpTo.refl _
  · rw [map_smul, hpow]; exact EqUpTo.refl _

lemma supp_mul_strict {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {X Y : PS n}
    (hX : ∀ a, coeff a X ≠ 0 → a ∈ T) (hY : ∀ a, coeff a Y ≠ 0 → a ∈ T) :
    ∀ a, coeff a (X * Y) ≠ 0 → a ∈ T := by
  classical
  intro c hc
  rw [coeff_mul] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  rw [← hp]; exact hT _ _ (hX _ (left_ne_zero_of_mul hne)) (hY _ (right_ne_zero_of_mul hne))

/-- Support of `log`. -/
theorem SuppIn.logS {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {U : PS n} (hU : SuppIn T U)
    (hU1 : DegGe tdeg 1 (U - 1)) : SuppIn T (logS U) := by
  classical
  have h1 : ∀ a, coeff a (U - 1) ≠ 0 → a ∈ T := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; exact absurd (coeff_zero_of_degGe_one hU1) ha
    · exact hU a h0 (by simpa [coeff_one, h0] using ha)
  have hk : ∀ k, ∀ a, coeff a ((U - 1) ^ (k + 1)) ≠ 0 → a ∈ T := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact supp_mul_strict hT ih h1
  intro a _ ha
  rw [SignCoh.logS, coeff_dsum] at ha
  obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  split_ifs at hne with hk0
  · simp at hne
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [coeff_smul] at hne
    exact hk j a (right_ne_zero_of_mul hne)

/-- `log U ≡ U − 1` modulo degree `> d` when `U − 1` has degree `≥ d ≥ 1`. -/
theorem logS_sub_degGe {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {U : PS n}
    (hU1 : DegGe tdeg 1 (U - 1)) (hU : DegGe f d (U - 1)) : DegGe f (d + 1) (logS U - (U - 1)) := by
  have e : logS U - (U - 1) = dsum fun k => if k ≤ 1 then 0 else
      (((-1) ^ (k + 1) / k : ℚ)) • (U - 1) ^ k := by
    conv_lhs => rw [← dsum_single_one hU1, SignCoh.logS]
    rw [sub_eq_add_neg, ← neg_one_smul ℚ (dsum _), ← dsum_smul, ← dsum_add]
    congr 1; ext1 k
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases Nat.lt_trichotomy k 1 with h | h | h
    · have : k = 0 := by omega
      subst this; simp
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), smul_zero, add_zero]
  rw [e]
  refine DegGe.dsum_f fun k => ?_
  split_ifs with hk
  · exact DegGe.zero
  · exact ((hU.pow k).smul _).mono (by nlinarith)

end QuiverMutation.SignCoh
