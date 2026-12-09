import QuiverMutation.Positivity.Integral

/-!
# Integral ray elements with rational positive logarithm are positive

`posMod_of_int`: if `W` lies in the ray of a primitive `w` (with some weight `m`, `⟨m,w⟩ = 1`), its `U_m` are integral
up to degree `d`, and `log W ≡ (1/λ) posRay w c N` modulo degree `> d`, then `λ ∣ c s` in all relevant degrees and
`W` is positive modulo degree `> d`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

lemma exists_pair_one_two {w : Fin 2 →₀ ℕ} (hw : IsPrim w) : ∃ m : Wt 2, pair m w = 1 := by
  set g := Nat.gcd (w 0) (w 1) with hgdef
  have hd0 : g ∣ w 0 := Nat.gcd_dvd_left _ _
  have hd1 : g ∣ w 1 := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · exfalso; apply hw.1
      have h0 := (Nat.gcd_eq_zero_iff.1 h).1
      have h1 := (Nat.gcd_eq_zero_iff.1 h).2
      ext i; fin_cases i <;> simp [h0, h1]
    · exact h
  set w' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => w i / g)
  have hw' : ∀ i, w i = g * w' i := fun i => by
    simp only [w', Finsupp.coe_equivFunOnFinite_symm]
    fin_cases i
    · exact (Nat.mul_div_cancel' hd0).symm
    · exact (Nat.mul_div_cancel' hd1).symm
  have hw'0 : w' ≠ 0 := by
    intro h; apply hw.1; ext i; rw [hw' i, h]; simp
  have hpar : Par w w' := fun i j => by rw [hw' i, hw' j]; push_cast; ring
  obtain ⟨t, ht⟩ := hw.2 w' hw'0 hpar
  have hg1 : g = 1 := by
    obtain ⟨k, hk⟩ := exists_ne_of_ne_zero hw.1
    have e : w k = g * t * w k := by
      conv_lhs => rw [hw' k, ht]
      simp [mul_assoc]
    have : g * t = 1 := by
      have hk' : 0 < w k := Nat.pos_of_ne_zero hk
      nlinarith
    exact Nat.eq_one_of_mul_eq_one_right this
  refine ⟨![Nat.gcdA (w 0) (w 1), Nat.gcdB (w 0) (w 1)], ?_⟩
  have := Nat.gcd_eq_gcd_ab (w 0) (w 1)
  rw [← hgdef, hg1] at this
  simp only [pair, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast at this
  linarith

lemma coeff_expS_low {X : PS n} {D : ℕ} (hD : 1 ≤ D) (hX : DegGe tdeg D X) {a : Fin n →₀ ℕ}
    (ha : tdeg a = D) : coeff a (expS X) = coeff a X := by
  rw [expS, coeff_dsum, Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    rcases Nat.lt_or_ge k 1 with h | h
    · have : k = 0 := by omega
      subst this
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, coeff_one]
      rw [if_neg]; intro h0; rw [h0] at ha; simp at ha; omega
    · have hk2 : 2 ≤ k := by omega
      rw [coeff_smul]
      have := (hX.pow k) a
      rw [mul_eq_zero]; right
      by_contra hne
      have := this hne
      nlinarith
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

/-- `expS` of an integer combination of `log(1 + X_i)` is integral. -/
lemma intUpTo_expS_sum {ι : Type*} (s : Finset ι) (k : ι → ℤ) (X : ι → PS n)
    (hX : ∀ i ∈ s, DegGe tdeg 1 (X i)) {e : ℕ} (hXi : ∀ i ∈ s, IntUpTo e (X i)) :
    IntUpTo e (expS (∑ i ∈ s, ((k i : ℚ)) • logS (1 + X i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, expS_zero']; exact IntUpTo.one e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← expS_add ((degGe_logS _).smul _)
      (DegGe.sum _ _ fun i _ => (degGe_logS _).smul _)]
    exact (intUpTo_expS_int (hX a (Finset.mem_insert_self a s)) (hXi a (Finset.mem_insert_self a s))
      (k a)).mul (ih (fun i hi => hX i (Finset.mem_insert_of_mem hi))
        (fun i hi => hXi i (Finset.mem_insert_of_mem hi)))

lemma coeff_logS_one_add_ym (v x : Fin n →₀ ℕ) :
    coeff x (logS (1 + ym v)) =
      ∑ k ∈ range (tdeg x + 1), if k ≠ 0 ∧ x = k • v then ((-1) ^ (k + 1) / k : ℚ) else 0 := by
  classical
  rw [logS, coeff_dsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_sub_cancel_left]
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, coeff_smul, ym_pow, ym, coeff_monomial]
    by_cases hx : x = k • v
    · rw [if_pos hx, if_pos ⟨hk, hx⟩, mul_one]
    · rw [if_neg hx, if_neg (fun h => hx h.2), mul_zero]

lemma degGe_logS_ym_smul {w : Fin n →₀ ℕ} {s : ℕ} :
    DegGe tdeg (s * tdeg w) (logS (1 + ym (s • w))) := by
  intro x hx
  rw [coeff_logS_one_add_ym] at hx
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  split_ifs at hk with h
  · rw [h.2, map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h.1)
  · exact absurd rfl hk

lemma coeff_logS_ym_low {w : Fin n →₀ ℕ} (hw : w ≠ 0) {s s0 : ℕ} (hs0 : 1 ≤ s0) (hs : s0 ≤ s) :
    coeff (s0 • w) (logS (1 + ym (s • w))) = if s = s0 then 1 else 0 := by
  classical
  have htw := one_le_tdeg hw
  rw [coeff_logS_one_add_ym]
  have key : ∀ k, k ≠ 0 → (s0 • w = k • s • w ↔ k = 1 ∧ s = s0) := by
    intro k hk
    constructor
    · intro h
      have h' := congrArg tdeg h
      simp only [map_nsmul, smul_eq_mul] at h'
      have : s0 = k * s := Nat.eq_of_mul_eq_mul_right htw (by rw [h']; ring)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      constructor <;> nlinarith
    · rintro ⟨rfl, rfl⟩; simp
  by_cases hss : s = s0
  · rw [if_pos hss, Finset.sum_eq_single 1]
    · rw [if_pos ⟨one_ne_zero, by rw [hss, one_smul]⟩]; norm_num
    · intro k _ hk1
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [if_neg]; intro h; exact hk1 ((key k hk0).1 h.2).1
    · intro h; exfalso; apply h; rw [Finset.mem_range, map_nsmul, smul_eq_mul]; nlinarith
  · rw [if_neg hss]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro h; exact hss ((key k h.1).1 h.2).2

variable {B : Mat n} (hB : IsSkew B)

/-- **Integral positive-rational ray elements are positive.** -/
theorem posMod_of_int {d : ℕ} {w : Fin n →₀ ℕ} (hw : IsPrim w) {m : Wt n} (hm : pair m w = 1)
    {W : (OpFam n)ˣ} (hW : W ∈ G B (raySet (Sall n) w) (AddClosed.sall.ray w)) (hI : IntG d W.val)
    {c : ℕ → ℕ} {N lam : ℕ} (hlam : 1 ≤ lam)
    (hlog : EqUpTo d (logG B W.val) ((1 / (lam : ℚ)) • posRay w c N)) : PosMod hB d w W := by
  classical
  have hWS : W ∈ G B (Sall n) AddClosed.sall := G_mono _ _ (fun a ha => ha.1) hW
  obtain ⟨hl0, hls, hle⟩ := log_exists hB (AddClosed.sall.ray w) hW
  set L := logG B W.val
  have hLpar : SuppPar w L := fun a ha => by
    by_cases ha0 : a = 0
    · rw [ha0]; exact Par.zero w
    · exact (hls a ha0 ha).2.2
  have hU : W.val m 1 = expS (euler m L) := by
    have := expG_one_ray hB hw.1 hLpar m
    rw [hle] at this; exact this
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (show lam ≠ 0 by omega)
  have htw := one_le_tdeg hw.1
  have heul : euler m ((1 / (lam : ℚ)) • posRay w c N) =
      ∑ s ∈ Icc 1 N, ((c s : ℚ) / lam) • logS (1 + ym (s • w)) := by
    rw [map_smul, posRay, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 : (s : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hs).1; exact_mod_cast (show s ≠ 0 by omega)
    rw [map_smul, euler_liH, pair_nsmul, hm, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  have hE : EqUpTo d (euler m L) (∑ s ∈ Icc 1 N, ((c s : ℚ) / lam) • logS (1 + ym (s • w))) := by
    rw [← heul]; exact hlog.euler m
  have hdiv : ∀ s, 1 ≤ s → s ≤ N → s * tdeg w ≤ d → lam ∣ c s := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s0 ih =>
      intro hs1 hsN hsd
      set P := ∑ s ∈ (Icc 1 N).filter (· < s0), (((c s / lam : ℕ) : ℤ) : ℚ) • logS (1 + ym (s • w))
      set Z := ∑ s ∈ (Icc 1 N).filter (fun s => ¬ s < s0), ((c s : ℚ) / lam) • logS (1 + ym (s • w))
      have hPZ : (∑ s ∈ Icc 1 N, ((c s : ℚ) / lam) • logS (1 + ym (s • w))) = P + Z := by
        rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (· < s0)]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨hsI, hslt⟩ := Finset.mem_filter.1 hs
        have hsI' := Finset.mem_Icc.1 hsI
        have hdv := ih s hslt hsI'.1 hsI'.2 (le_trans (Nat.mul_le_mul_right _ hslt.le) hsd)
        rw [Int.cast_natCast, Nat.cast_div hdv hlamQ]
      have hZdeg : DegGe tdeg (s0 * tdeg w) Z := DegGe.sum _ _ fun s hs => by
        have hge : s0 ≤ s := not_lt.1 (Finset.mem_filter.1 hs).2
        exact (degGe_logS_ym_smul.mono (Nat.mul_le_mul_right _ hge)).smul _
      have hZc : coeff (s0 • w) Z = (c s0 : ℚ) / lam := by
        rw [map_sum, Finset.sum_eq_single s0]
        · rw [coeff_smul, coeff_logS_ym_low hw.1 hs1 le_rfl, if_pos rfl, mul_one]
        · intro s hs hne
          have hge : s0 ≤ s := not_lt.1 (Finset.mem_filter.1 hs).2
          rw [coeff_smul, coeff_logS_ym_low hw.1 hs1 hge, if_neg hne, mul_zero]
        · intro h; exfalso; apply h
          exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hs1, hsN⟩, lt_irrefl _⟩
      have hEP : EqUpTo d (euler m L - P) Z := by
        have := hE.sub (EqUpTo.refl P)
        rwa [hPZ, add_sub_cancel_left] at this
      have hEPdeg : DegGe tdeg (s0 * tdeg w) (euler m L - P) := by
        intro x hx
        by_contra hlt
        push_neg at hlt
        apply hx
        rw [hEP x (by omega)]
        by_contra hne
        exact absurd (hZdeg x hne) (by omega)
      have hV : IntUpTo d (expS (euler m L - P)) := by
        rw [sub_eq_add_neg, ← expS_add (by
            intro x hx; rw [coeff_euler] at hx
            have h0 : x ≠ 0 := fun h => by rw [h, hl0, mul_zero] at hx; exact hx rfl
            exact one_le_tdeg h0)
          (DegGe.sum _ _ fun i _ => (degGe_logS _).smul _).neg, ← hU]
        refine IntUpTo.mul (hI m) ?_
        have : -P = ∑ s ∈ (Icc 1 N).filter (· < s0), (((-(c s / lam : ℕ) : ℤ)) : ℚ) •
            logS (1 + ym (s • w)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          push_cast; rw [neg_smul]
        rw [this]
        refine intUpTo_expS_sum _ _ _ (fun s hs => degGe_ym ?_) (fun s _ => IntUpTo.monom d _)
        have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1).1
        intro h; rw [smul_eq_zero] at h; exact h.elim (fun h' => by omega) hw.1
      have hcoef : coeff (s0 • w) (expS (euler m L - P)) = (c s0 : ℚ) / lam := by
        rw [coeff_expS_low (by nlinarith) hEPdeg (by rw [map_nsmul, smul_eq_mul]),
          hEP _ (by rw [map_nsmul, smul_eq_mul]; exact hsd), hZc]
      obtain ⟨k, hk⟩ := hV (s0 • w) (by rw [map_nsmul, smul_eq_mul]; exact hsd)
      rw [hcoef] at hk
      have hk1 : (k : ℚ) = (c s0 : ℚ) / lam := by simpa using hk
      have hk' : (c s0 : ℤ) = k * lam := by
        have : ((c s0 : ℤ) : ℚ) = ((k * lam : ℤ) : ℚ) := by
          push_cast; rw [hk1]; field_simp
        exact_mod_cast this
      exact Int.natCast_dvd_natCast.1 ⟨k, by rw [hk']; ring⟩
  -- the integral model
  refine posMod_of_eqUpTo hB hWS (c := fun s => c s / lam) (N := N) (hlog.trans ?_)
  intro x hx
  rw [coeff_smul, posRay, posRay, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [coeff_smul, coeff_smul]
  by_cases hc : coeff x (liH (s • w)) = 0
  · rw [hc, mul_zero, mul_zero, mul_zero]
  · obtain ⟨j, hj, hxj⟩ := coeff_liH_ne_zero hc
    have hsI := Finset.mem_Icc.1 hs
    have hsd : s * tdeg w ≤ d := by
      refine le_trans ?_ hx
      rw [hxj, map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)
    rw [Nat.cast_div (hdiv s hsI.1 hsI.2 hsd) hlamQ]
    ring

end QuiverMutation.Positivity
