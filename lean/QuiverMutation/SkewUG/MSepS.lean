import QuiverMutation.SkewUG.MFamS

/-!
# Separation along the family (SKEWAFF2)

* `exists_short_repS`: every real root is congruent modulo `ℚδ` to `rrW l (e i)` with `|l| ≤ (m+1)^{10}`
  (pigeonhole on the suffixes of a word with `card_classesS`); such roots have entries `≤ 1 + 4|l|`;
* `Dfun`: `D(z) = Σ_j (b(δ) p_j − ℓ b_j) z_j` is constant on classes, and `|D(z)| < sepBoundS` on real roots;
* **`sepS`**: if `(t_R − t_L) · sepBoundS < 1`, at most `(m+1)^{10}` roots become positive between `t_L` and `t_R`;
* **`ncard_QfamS_ge`**: with `D_{i₀} ≠ 0` and `U = (N K b(δ) + 3)/|D_{i₀}|`, at least `N` roots are positive for
  `Qfam U` (the roots `±e_{i₀} + k m₀ δ`, `m₀ ≤ K` the period).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e δ0 c0 : Fin m → ℤ}

/-! ### Congruence modulo `ℚδ` -/

lemma congS_refl (δ u : Fin m → ℤ) : CongS δ u u := ⟨1, 0, one_ne_zero, by simp⟩

lemma congS_symm {δ u w : Fin m → ℤ} (h : CongS δ u w) : CongS δ w u := by
  obtain ⟨a, k, ha, h⟩ := h
  exact ⟨a, -k, ha, by rw [← neg_sub, smul_neg, h, neg_smul]⟩

lemma congS_trans {δ u v w : Fin m → ℤ} (h1 : CongS δ u v) (h2 : CongS δ v w) : CongS δ u w := by
  obtain ⟨a1, k1, ha1, h1⟩ := h1
  obtain ⟨a2, k2, ha2, h2⟩ := h2
  refine ⟨a1 * a2, a2 * k1 + a1 * k2, mul_ne_zero ha1 ha2, ?_⟩
  have e1 : u - w = (u - v) + (v - w) := by abel
  rw [e1, smul_add, show (a1 * a2) • (u - v) = a2 • (a1 • (u - v)) by rw [smul_smul, mul_comm],
    show (a1 * a2) • (v - w) = a1 • (a2 • (v - w)) by rw [smul_smul], h1, h2, smul_smul, smul_smul, ← add_smul]

lemma congS_rrW (hnull : ∀ i, ∑ j, R i j * δ0 j = 0) (l : List (Fin m)) {u w : Fin m → ℤ}
    (h : CongS δ0 u w) : CongS δ0 (rrW R l u) (rrW R l w) := by
  obtain ⟨a, k, ha, h⟩ := h
  refine ⟨a, k, ha, ?_⟩
  have e1 : rrW R l u - rrW R l w = rrW R l (u - w) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, rrW_add, rrW_neg]
  rw [e1, ← rrW_smul, h, rrW_smul, rrW_null hnull]

/-! ### Short representatives -/

lemma exists_short_repS (hA : AffDataS R e δ0) (l : List (Fin m)) (i : Fin m) :
    ∃ l' : List (Fin m), l'.length ≤ (m + 1) ^ 10 ∧ CongS δ0 (rrW R l (UGFinite.e i)) (rrW R l' (UGFinite.e i)) := by
  classical
  suffices H : ∀ N : ℕ, ∀ l : List (Fin m), l.length ≤ N → ∃ l' : List (Fin m), l'.length ≤ (m + 1) ^ 10 ∧
      CongS δ0 (rrW R l (UGFinite.e i)) (rrW R l' (UGFinite.e i)) from H _ l le_rfl
  intro N
  induction N with
  | zero =>
    intro l hl
    exact ⟨l, by omega, congS_refl _ _⟩
  | succ N ih =>
    intro l hl
    by_cases hshort : l.length ≤ (m + 1) ^ 10
    · exact ⟨l, hshort, congS_refl _ _⟩
    set y : ℕ → Fin m → ℤ := fun k => rrW R (l.drop k) (UGFinite.e i) with hy
    obtain ⟨a, b, hab, hbl, hcong⟩ : ∃ a b, a < b ∧ b ≤ l.length ∧ CongS δ0 (y a) (y b) := by
      by_contra hcon
      push Not at hcon
      have hinj : Set.InjOn y (Finset.range (l.length + 1) : Set ℕ) := by
        intro a ha b hb hyab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact hcon a b h' (by omega) (by rw [hyab]; exact congS_refl _ _)
        · exact hcon b a h' (by omega) (by rw [hyab]; exact congS_refl _ _)
      have hcard := card_classesS hA ((Finset.range (l.length + 1)).image y)
        (fun v hv => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
          exact (IsRR.simple i).app _)
        (fun u hu w hw huw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
          simp only [Finset.mem_range] at ha hb
          have hne : a ≠ b := fun h' => huw (by rw [h'])
          rcases lt_or_gt_of_ne hne with h' | h'
          · exact hcon a b h' (by omega)
          · exact fun hc => hcon b a h' (by omega) (congS_symm hc))
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fin] at hcard
      omega
    have e1 : rrW R l (UGFinite.e i) = rrW R (l.take a) (y a) := by
      rw [hy]; simp only; rw [← rrW_append, List.take_append_drop]
    have e2 : rrW R (l.take a) (y b) = rrW R (l.take a ++ l.drop b) (UGFinite.e i) := by
      rw [hy]; simp only; rw [rrW_append]
    have hlen : (l.take a ++ l.drop b).length ≤ N := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    obtain ⟨l', hl', hc'⟩ := ih _ hlen
    refine ⟨l', hl', ?_⟩
    rw [e1]
    exact congS_trans (by rw [← e2]; exact congS_rrW hA.null _ hcong) hc'

lemma abs_rrW_e_le (hA : AffDataS R e δ0) (i : Fin m) :
    ∀ (l : List (Fin m)) (j : Fin m), |rrW R l (UGFinite.e i) j| ≤ 1 + 4 * l.length := by
  intro l
  induction l with
  | nil =>
    intro j
    simp only [rrW_nil, List.length_nil, CharP.cast_eq_zero, mul_zero, add_zero, e_apply]
    split_ifs <;> simp
  | cons a l ih =>
    intro j
    rw [rrW_cons, rr_apply]
    have h1 := ih j
    have h2 := abs_pair_le4 hA ((IsRR.simple i).app l) a
    have h4 : |(∑ k, R a k * rrW R l (UGFinite.e i) k) * (if j = a then (1 : ℤ) else 0)| ≤ 4 := by
      rw [abs_mul]
      have h3 : |(if j = a then (1 : ℤ) else 0)| ≤ 1 := by split_ifs <;> simp
      nlinarith [abs_nonneg (∑ k, R a k * rrW R l (UGFinite.e i) k), abs_nonneg (if j = a then (1 : ℤ) else 0)]
    simp only [List.length_cons]
    push_cast
    calc _ ≤ |rrW R l (UGFinite.e i) j| + |(∑ k, R a k * rrW R l (UGFinite.e i) k) * (if j = a then (1 : ℤ) else 0)| :=
          abs_sub _ _
      _ ≤ 1 + 4 * (l.length : ℤ) + 4 := add_le_add h1 h4
      _ = 1 + 4 * ((l.length : ℤ) + 1) := by ring

/-! ### The functional `D` -/

/-- `D_j = b(δ) p_j − ℓ b_j`. -/
def Dv (p b δ : Fin m → ℤ) (j : Fin m) : ℤ := bdel b δ * p j - lev p δ * b j

/-- `D(z) = Σ_j D_j z_j`. -/
def Dfun (p b δ z : Fin m → ℤ) : ℤ := ∑ j, Dv p b δ j * z j

lemma Dfun_delta (p b δ : Fin m → ℤ) : Dfun p b δ δ = 0 := by
  simp only [Dfun, Dv, sub_mul, Finset.sum_sub_distrib]
  have e1 : ∑ j, bdel b δ * p j * δ j = bdel b δ * lev p δ := by
    simp only [lev, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, lev p δ * b j * δ j = lev p δ * bdel b δ := by
    simp only [bdel, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

lemma Dfun_add (p b δ z w : Fin m → ℤ) : Dfun p b δ (z + w) = Dfun p b δ z + Dfun p b δ w := by
  simp only [Dfun, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Dfun_smul (p b δ z : Fin m → ℤ) (c : ℤ) : Dfun p b δ (c • z) = c * Dfun p b δ z := by
  simp only [Dfun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Dfun_cong {p b z w : Fin m → ℤ} (h : CongS δ0 z w) : Dfun p b δ0 z = Dfun p b δ0 w := by
  obtain ⟨a, k, ha, h⟩ := h
  have e1 : Dfun p b δ0 (a • (z - w)) = Dfun p b δ0 (k • δ0) := by rw [h]
  rw [Dfun_smul, Dfun_smul, Dfun_delta, mul_zero, sub_eq_add_neg, Dfun_add,
    show -w = (-1 : ℤ) • w by simp, Dfun_smul] at e1
  have : Dfun p b δ0 z + -1 * Dfun p b δ0 w = 0 := (mul_eq_zero.1 e1).resolve_left ha
  linarith

/-- The separation bound. -/
def sepBoundS (p b δ : Fin m → ℤ) : ℤ := (∑ j, |Dv p b δ j|) * (1 + 4 * (m + 1) ^ 10) + 1

lemma Dfun_lt_sep (hA : AffDataS R e δ0) {p b z : Fin m → ℤ} (hz : IsRR R z) :
    |Dfun p b δ0 z| < sepBoundS p b δ0 := by
  obtain ⟨l, i, rfl⟩ := hz.exists_word
  obtain ⟨l', hl', hc⟩ := exists_short_repS hA l i
  rw [Dfun_cong hc]
  have hb : ∀ j, |rrW R l' (UGFinite.e i) j| ≤ 1 + 4 * (m + 1) ^ 10 := fun j => by
    have := abs_rrW_e_le hA i l' j
    have : (l'.length : ℤ) ≤ (m + 1) ^ 10 := by exact_mod_cast hl'
    linarith
  calc |Dfun p b δ0 (rrW R l' (UGFinite.e i))| ≤ ∑ j, |Dv p b δ0 j * rrW R l' (UGFinite.e i) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |Dv p b δ0 j| * (1 + 4 * (m + 1) ^ 10) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
    _ < sepBoundS p b δ0 := by unfold sepBoundS; rw [Finset.sum_mul]; omega

/-! ### Membership in the family -/

lemma evQ_int (q z : Fin m → ℤ) : evQ (fun j => (q j : ℚ)) z = ((∑ j, z j * q j : ℤ) : ℚ) := by
  simp [evQ]

lemma mem_QfamS {p b : Fin m → ℤ} (hbd : 0 < bdel b δ0) (t : ℚ) (z : Fin m → ℤ) :
    0 < evQ (qfam p b δ0 t) z ↔ ((∑ j, z j * b j : ℤ) : ℚ) < t * Dfun p b δ0 z := by
  rw [evQ_qfam, evQ_vvec, evQ_int, evQ_int]
  have hbd' : (0 : ℚ) < bdel b δ0 := by exact_mod_cast hbd
  have hD : (Dfun p b δ0 z : ℚ) = bdel b δ0 * ((∑ j, z j * p j : ℤ) : ℚ) - lev p δ0 * ((∑ j, z j * b j : ℤ) : ℚ) := by
    simp only [Dfun, Dv]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hD]
  constructor
  · intro h
    have : 0 < (-((∑ j, z j * b j : ℤ) : ℚ) / bdel b δ0 + t * (((∑ j, z j * p j : ℤ) : ℚ) -
        lev p δ0 * ((∑ j, z j * b j : ℤ) : ℚ) / bdel b δ0)) * bdel b δ0 := mul_pos h hbd'
    field_simp at this
    linarith
  · intro h
    have : 0 < (-((∑ j, z j * b j : ℤ) : ℚ) / bdel b δ0 + t * (((∑ j, z j * p j : ℤ) : ℚ) -
        lev p δ0 * ((∑ j, z j * b j : ℤ) : ℚ) / bdel b δ0)) * bdel b δ0 := by
      field_simp; linarith
    exact (mul_pos_iff_of_pos_right hbd').1 this

lemma mem_NsetQ (hA : AffDataS R e δ0) {p b : Fin m → ℤ} (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ0) (t : ℚ)
    (z : Fin m → ℤ) :
    z ∈ NsetS R (Qfam p b δ0 t) ↔ z ∈ Spos R ∧ ((∑ j, z j * b j : ℤ) : ℚ) < t * Dfun p b δ0 z := by
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, (mem_QfamS hbd t z).1 ((Qfam_pos_iffS hA.sgcm hb t hz).1 h)⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, (Qfam_pos_iffS hA.sgcm hb t hz).2 ((mem_QfamS hbd t z).2 h)⟩

/-! ### Separation -/

/-- **Separation.** -/
theorem sepS (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) {p b : Fin m → ℤ} (hb : ∀ j, 0 < b j)
    (hbd : 0 < bdel b δ0) {tL tR : ℚ} (htL : 0 ≤ tL) (hle : tL ≤ tR)
    (hw : (tR - tL) * (sepBoundS p b δ0 : ℚ) < 1) (hf : (NsetS R (Qfam p b δ0 tR)).Finite) :
    (NsetS R (Qfam p b δ0 tR) \ NsetS R (Qfam p b δ0 tL)).ncard ≤ (m + 1) ^ 10 := by
  classical
  set T := hf.toFinset.filter (fun z => z ∉ NsetS R (Qfam p b δ0 tL)) with hT
  have hTe : NsetS R (Qfam p b δ0 tR) \ NsetS R (Qfam p b δ0 tL) = ↑T := by
    ext z; simp [hT]
  rw [hTe, Set.ncard_coe_finset]
  have hmemT : ∀ z ∈ T, z ∈ NsetS R (Qfam p b δ0 tR) ∧ z ∉ NsetS R (Qfam p b δ0 tL) := by
    intro z hz
    simp only [hT, Finset.mem_filter, Set.Finite.mem_toFinset] at hz
    exact hz
  have hcard := card_classesS hA T (fun v hv => (hmemT v hv).1.1.1) (fun z1 h1 z2 h2 hne hc12 => by
    obtain ⟨r1, n1⟩ := hmemT z1 h1
    obtain ⟨r2, n2⟩ := hmemT z2 h2
    rw [mem_NsetQ hA hb hbd] at r1 r2 n1 n2
    have hs1 := r1.1
    push Not at n1 n2
    have n1' := n1 hs1
    have n2' := n2 r2.1
    have hDe := Dfun_cong (p := p) (b := b) hc12
    rw [hDe] at r1 n1'
    set D := Dfun p b δ0 z2
    have hB1 : (1 : ℚ) ≤ ((∑ j, z1 j * b j : ℤ) : ℚ) := by
      have := ht_pos_of_Spos hA.sgcm hs1
      have h' : ht z1 ≤ ∑ j, z1 j * b j := Finset.sum_le_sum fun j _ => by
        have := hb j; have := hs1.2 j; nlinarith
      exact_mod_cast (show (1 : ℤ) ≤ ∑ j, z1 j * b j by omega)
    have hDpos : 0 < D := by
      by_contra hc'; push Not at hc'
      have h3 : tR * (D : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (htL.trans hle) (by exact_mod_cast hc')
      linarith [r1.2]
    have hDH : (D : ℚ) < sepBoundS p b δ0 := by
      have := Dfun_lt_sep hA (p := p) (b := b) r2.1.1
      exact_mod_cast lt_of_le_of_lt (le_abs_self _) this
    have hwD : (tR - tL) * D < 1 := by
      have h1 : (tR - tL) * D ≤ (tR - tL) * (sepBoundS p b δ0 : ℚ) :=
        mul_le_mul_of_nonneg_left hDH.le (by linarith)
      linarith
    have hdiff1 : ((∑ j, z1 j * b j : ℤ) : ℚ) - ((∑ j, z2 j * b j : ℤ) : ℚ) < 1 := by nlinarith [r1.2, n2']
    have hdiff2 : ((∑ j, z2 j * b j : ℤ) : ℚ) - ((∑ j, z1 j * b j : ℤ) : ℚ) < 1 := by nlinarith [r2.2, n1']
    have heq : ∑ j, z1 j * b j = ∑ j, z2 j * b j := by
      have e1 : ∑ j, z1 j * b j - ∑ j, z2 j * b j < 1 := by exact_mod_cast hdiff1
      have e2 : ∑ j, z2 j * b j - ∑ j, z1 j * b j < 1 := by exact_mod_cast hdiff2
      omega
    obtain ⟨k, hk⟩ := cong_intS hA hc hc12
    have hk0 : k = 0 := by
      have : ∑ j, (z1 - z2) j * b j = k * bdel b δ0 := by
        rw [hk]; simp only [Pi.smul_apply, smul_eq_mul, bdel, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, heq, sub_self] at this
      rcases mul_eq_zero.1 this.symm with h' | h'
      · exact h'
      · exact absurd h' hbd.ne'
    apply hne
    have : z1 - z2 = 0 := by rw [hk, hk0, zero_smul]
    exact sub_eq_zero.1 this)
  simpa using hcard

/-! ### Many positive roots far along the family -/

/-- **Many positive roots.** -/
theorem ncard_QfamS_ge (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) {p b : Fin m → ℤ}
    (hb : ∀ j, 0 < b j ∧ b j ≤ 2) (hbd : 0 < bdel b δ0) {i0 : Fin m} (hv : Dv p b δ0 i0 ≠ 0) (N : ℕ)
    (hf : (NsetS R (Qfam p b δ0
      (((N * Kper m * bdel b δ0 + 3 : ℤ) : ℚ) / |(Dv p b δ0 i0 : ℚ)|))).Finite) :
    N ≤ (NsetS R (Qfam p b δ0 (((N * Kper m * bdel b δ0 + 3 : ℤ) : ℚ) / |(Dv p b δ0 i0 : ℚ)|))).ncard := by
  classical
  have h := hA.sgcm
  have hb' : ∀ j, 0 < b j := fun j => (hb j).1
  set U : ℚ := ((N * Kper m * bdel b δ0 + 3 : ℤ) : ℚ) / |(Dv p b δ0 i0 : ℚ)| with hU
  set s : ℤ := if 0 < Dv p b δ0 i0 then 1 else -1 with hs
  have hs1 : s = 1 ∨ s = -1 := by rw [hs]; split_ifs <;> simp
  have hsD : s * Dv p b δ0 i0 = |Dv p b δ0 i0| := by
    rw [hs]; split_ifs with h'
    · rw [one_mul, abs_of_pos h']
    · push Not at h'; rw [abs_of_neg (lt_of_le_of_ne h' hv)]; ring
  obtain ⟨m0, hm0, hper⟩ := root_string_periodS hA hc ((IsRR.simple (C := R) i0).app ([] : List (Fin m)))
  have hm0le := period_le hA hc (IsRR.simple (C := R) i0) hm0 (by simpa using hper)
  simp only [Fintype.card_fin] at hm0le
  set z : ℕ → Fin m → ℤ := fun k => s • UGFinite.e i0 + ((k + 1 : ℤ) * m0) • δ0 with hz
  have hzR : ∀ k, IsRR R (z k) := by
    intro k
    rcases hs1 with h1 | h1
    · have := (hper ((k + 1 : ℤ) * m0)).2 (Dvd.intro_left _ rfl)
      simpa [hz, h1] using this
    · have := (hper (-((k + 1 : ℤ) * m0))).2 (by rw [dvd_neg]; exact Dvd.intro_left _ rfl)
      have := this.neg h
      rw [hz, h1]
      convert this using 1
      simp only [rrW_nil, neg_smul, one_smul, neg_add_rev, neg_neg]
      abel
  have hzpos : ∀ k, ∀ j, 0 ≤ z k j := by
    intro k j
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_apply]
    have hδ := hA.pos j
    have hk : (1 : ℤ) ≤ (k + 1 : ℤ) * m0 := by nlinarith
    rcases hs1 with h1 | h1 <;> rw [h1] <;> split_ifs <;> nlinarith
  have hzinj : Function.Injective z := by
    intro k1 k2 hk
    have := congr_fun hk i0
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have hδ := hA.pos i0
    have : ((k1 + 1 : ℤ) * m0) = ((k2 + 1 : ℤ) * m0) := by
      have := mul_right_cancel₀ hδ.ne' (by linarith : ((k1 + 1 : ℤ) * m0) * δ0 i0 = ((k2 + 1 : ℤ) * m0) * δ0 i0)
      exact this
    have := mul_right_cancel₀ hm0.ne' this
    omega
  have hDz : ∀ k, Dfun p b δ0 (z k) = |Dv p b δ0 i0| := by
    intro k
    simp only [hz]
    rw [Dfun_add, Dfun_smul, Dfun_smul, Dfun_delta, mul_zero, add_zero]
    have : Dfun p b δ0 (UGFinite.e i0) = Dv p b δ0 i0 := by
      simp only [Dfun, e_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this, hsD]
  have hbz : ∀ k, k < N → ((∑ j, z k j * b j : ℤ) : ℚ) < U * Dfun p b δ0 (z k) := by
    intro k hk
    rw [hDz k, hU]
    have hDa : (0 : ℚ) < |(Dv p b δ0 i0 : ℚ)| := abs_pos.2 (by exact_mod_cast hv)
    have e1 : ((|Dv p b δ0 i0| : ℤ) : ℚ) = |(Dv p b δ0 i0 : ℚ)| := by push_cast; rfl
    rw [e1, div_mul_cancel₀ _ hDa.ne']
    have hsum : ∑ j, z k j * b j = s * b i0 + ((k + 1 : ℤ) * m0) * bdel b δ0 := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, e_apply,
        bdel, Finset.mul_sum]
      congr 1
      · simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    have hb0 := hb i0
    have hk' : ((k + 1 : ℤ) * m0) * bdel b δ0 ≤ N * Kper m * bdel b δ0 := by
      apply mul_le_mul_of_nonneg_right _ hbd.le
      have : (m0 : ℤ) ≤ Kper m := by unfold Kper; push_cast; exact hm0le
      have : ((k + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hk
      push_cast at this
      nlinarith
    have : ∑ j, z k j * b j < N * Kper m * bdel b δ0 + 3 := by
      rw [hsum]; rcases hs1 with h1 | h1 <;> rw [h1] <;> omega
    exact_mod_cast this
  have hsub : ∀ k ∈ Finset.range N, z k ∈ NsetS R (Qfam p b δ0 U) := fun k hk =>
    (mem_NsetQ hA hb' hbd U (z k)).2 ⟨⟨hzR k, hzpos k⟩, hbz k (Finset.mem_range.1 hk)⟩
  have := Set.ncard_le_ncard (s := ↑((Finset.range N).image z)) (t := NsetS R (Qfam p b δ0 U))
    (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact hsub k hk) hf
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hzinj, Finset.card_range] at this
  exact this

end SkewUG

end QuiverMutation
