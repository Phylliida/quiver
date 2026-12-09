import QuiverMutation.Skew.ST.ChainS
import QuiverMutation.Skew.ST.DescentS

/-!
# Normalized-height descent for species

Among the terms incident to a Hom-pair, minimize `ht(x)² / d(x)`, where `x` is the unsigned class
and `d(x) = dim End(X)`. The universal maps rule out same-sign passes at the minimum. The real-root
estimate in `ChainS` bounds the norm of every class that passes it.
-/

namespace QuiverMutation.Skew

open Matrix ChainS

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n} {d : Fin n → ℤ} {B0 : Mat n}
variable {V : Fin n → SRepS S}

/-- A term incident to a Hom-pair that minimizes squared height divided by endomorphism dimension,
expressing the comparison by integer cross-products. -/
def IsDescentIndexS (V : Fin n → SRepS S) (c : Fin n) : Prop :=
  c ∈ homPairSet V ∧ ∀ b ∈ homPairSet V,
    (homDimS (V b).X (V b).X : ℤ) * (V c).X.totDim ^ 2 ≤
      (homDimS (V c).X (V c).X : ℤ) * (V b).X.totDim ^ 2

lemma exists_isDescentIndexS (hV : IsNoncrossingS V) (hH : (homPairSet V).Nonempty) :
    ∃ c, IsDescentIndexS V c := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (homPairSet V)
    (fun a => ((V a).X.totDim : ℚ) ^ 2 / (homDimS (V a).X (V a).X : ℚ)) hH
  refine ⟨c, hc, fun b hb => ?_⟩
  have hc₀ : (0 : ℚ) < homDimS (V c).X (V c).X := by
    exact_mod_cast homDimS_self_pos (hV.isExc c)
  have hb₀ : (0 : ℚ) < homDimS (V b).X (V b).X := by
    exact_mod_cast homDimS_self_pos (hV.isExc b)
  have h := (div_le_div_iff₀ hc₀ hb₀).1 (hmin b hb)
  rw [mul_comm _ (homDimS (V b).X (V b).X : ℚ), mul_comm _ (homDimS (V c).X (V c).X : ℚ)] at h
  exact_mod_cast h

private lemma score_lt_of_scaled_lt {a b x y p q : ℤ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : p * a = q * b) (hlt : q * y < x) :
    a * y ^ 2 < b * x ^ 2 := by
  have hq₀ : 0 ≤ q := by omega
  have hqy : 0 ≤ q * y := mul_nonneg hq₀ hy
  have hfactor : a ≤ b * q ^ 2 := calc
    a ≤ p * a := by simpa using mul_le_mul_of_nonneg_right hp ha.le
    _ = q * b := hm
    _ ≤ q * (q * b) := by simpa using mul_le_mul_of_nonneg_right hq (mul_nonneg hq₀ hb.le)
    _ = b * q ^ 2 := by ring
  calc
    a * y ^ 2 ≤ (b * q ^ 2) * y ^ 2 := mul_le_mul_of_nonneg_right hfactor (sq_nonneg y)
    _ = b * (q * y) ^ 2 := by ring
    _ < b * x ^ 2 := mul_lt_mul_of_pos_left (by
      simpa only [pow_two] using mul_self_lt_mul_self hqy hlt) hb

/-- If a direct sum of copies of the partner fits coordinatewise in the minimizing term, the
endomorphism dimensions and multiplicities would give the partner a strictly smaller score. -/
private lemma not_min_of_scaled_dimv_le (hR : RealS S d B0) (hV : IsNoncrossingS V)
    {c b : Fin n} (hc : IsDescentIndexS V c) (hb : b ∈ homPairSet V) (hcb : c ≠ b)
    {m r h : ℕ} (hle : ((V b).X.pow m).dimv ≤ (V c).X.dimv) (hn : h ≠ 0)
    (hrEq : h = r * homDimS (V c).X (V c).X) (hmEq : h = m * homDimS (V b).X (V b).X) : False := by
  have hne : ((V b).X.pow m).dimv ≠ (V c).X.dimv := by
    intro he
    rw [dimv_powS, SRepS.dimv_eq_smul_cls (V b), SRepS.dimv_eq_smul_cls (V c), smul_smul] at he
    exact (pow_ne_zero _ (by norm_num)) (hV.smul_eq_smul hR hcb.symm he).2
  have hlt := Descent.totDim_lt hle hne
  change htS ((V b).X.pow m).dimv < htS (V c).X.dimv at hlt
  rw [dimv_powS, htS_smul] at hlt
  have hy : 0 ≤ (V b).X.totDim := Finset.sum_nonneg fun i _ => (V b).X.dimv_nonneg i
  have hr : r ≠ 0 := fun hr => hn (by rw [hrEq, hr, zero_mul])
  have hm : m ≠ 0 := fun hm => hn (by rw [hmEq, hm, zero_mul])
  exact (not_lt_of_ge (hc.2 b hb)) (score_lt_of_scaled_lt (p := (r : ℤ)) (q := (m : ℤ))
    (homDimS_self_pos (hV.isExc c)) (homDimS_self_pos (hV.isExc b)) hy (by omega) (by omega)
    (by exact_mod_cast hrEq.symm.trans hmEq) hlt)

namespace IsNoncrossingS

/-- Lemma 2′ of the normalized-height descent. Every pass at a minimizing index has opposite sign. -/
theorem s_ne_of_mem_passSet_p4 (hR : RealS S d B0) (hV : IsNoncrossingS V)
    {c j : Fin n} (hc : IsDescentIndexS V c) (hj : j ∈ passSet V c) : (V j).s ≠ (V c).s := by
  intro hs
  rcases hV.s_eq c with hc₀ | hc₁
  · have hj₀ := hs.trans hc₀
    have hext := (hV.mem_passSet_pos_pos hc₀ hj₀).1 hj
    obtain ⟨b, hb⟩ := exists_homPair_of_pos hc.1 hc₀
    have hC := hV.isExc c
    have hB := hV.isExc b
    rcases univMapOutS_mono_or_epi hC (hV.homDimS_eq_zero_of_neg_pos hb.2.1 hc₀) with hmono | hepi
    · have h := extDimS_le_of_injective (V j).X _ hmono
      rw [extDimS_pow_left, (hV.homDimS_eq_zero_of_neg_pos hb.2.1 hj₀).2, mul_zero] at h
      exact hext (Nat.eq_zero_of_le_zero h)
    · exact not_min_of_scaled_dimv_le hR hV hc hb.right_mem hb.ne
        (dimv_le_of_surjective _ hepi) hb.2.2
        (homDimS_eq_mIn _ _ hC.1 hC.2.1) (homDimS_eq_mOut _ _ hB.1 hB.2.1)
  · have hj₁ := hs.trans hc₁
    have hext := (hV.mem_passSet_neg_neg hc₁ hj₁).1 hj
    obtain ⟨b, hb⟩ := exists_homPair_of_neg hc.1 hc₁
    have hC := hV.isExc c
    have hB := hV.isExc b
    rcases univMapInS_mono_or_epi hC (hV.homDimS_eq_zero_of_neg_pos hc₁ hb.1) with hmono | hepi
    · exact not_min_of_scaled_dimv_le hR hV hc hb.left_mem hb.ne.symm
        (dimv_le_of_injective _ hmono) hb.2.2
        (homDimS_eq_mOut _ _ hC.1 hC.2.1) (homDimS_eq_mIn _ _ hB.1 hB.2.1)
    · have h := extDimS_le_of_surjective (V j).X _ hepi
      rw [extDimS_pow_right, (hV.homDimS_eq_zero_of_neg_pos hj₁ hb.1).2, mul_zero] at h
      exact hext (Nat.eq_zero_of_le_zero h)

end IsNoncrossingS

private lemma sum_natAbs_eq_natAbs_ht {v : Vec n} (hv : Nonneg v ∨ Nonpos v) :
    ∑ i, (v i).natAbs = (htS v).natAbs := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum]
  rcases hv with hv | hv
  · have hht : 0 ≤ htS v := Finset.sum_nonneg fun i _ => hv i
    rw [Int.natAbs_of_nonneg hht, htS]
    exact Finset.sum_congr rfl fun i _ => Int.natAbs_of_nonneg (hv i)
  · rw [Int.ofNat_natAbs_of_nonpos (htS_nonpos hv), htS, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Int.ofNat_natAbs_of_nonpos (hv i)

private lemma natAbs_sub_lt_of_pos_lt_double {a b : ℤ} (ha : 0 < a) (hab : a < 2 * b) :
    (a - b).natAbs < b.natAbs := by omega

namespace IsNoncrossingS

/-- The class of each term that passes a minimizing index strictly decreases in `ℓ¹` norm. -/
theorem sum_natAbs_cls_ncMut_lt (hR : RealS S d B0) (hV : IsNoncrossingS V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c j : Fin n}
    (hc : IsDescentIndexS V c) (hj : j ∈ passSet V c) :
    ∑ i, ((Skew.ncMut V c j).cls i).natAbs < ∑ i, ((V j).cls i).natAbs := by
  let x := (V c).X.dimv
  let y := (V j).X.dimv
  let p := bil (symz d B0) x y / rootLen d B0 x
  let z : Vec n := p • x - y
  have hlen (a : Fin n) : rootLen d B0 (V a).X.dimv = homDimS (V a).X (V a).X := by
    simpa only [SRepS.cls, Int.natAbs_zero, pow_zero, one_smul] using
      rootLen_cls hR (A := ⟨(V a).X, 0⟩) (hV.isExc a)
  have hreal (a : Fin n) : IsRealRoot (cartan B0) (V a).X.dimv := by
    rcases hV.s_eq a with ha | ha
    · simpa only [SRepS.cls_of_s_eq_zero ha] using hroot a
    · simpa only [SRepS.cls_of_s_eq_neg_one ha, neg_neg] using realRoot_neg hR.1 (hroot a)
  have hsign := hV.s_ne_of_mem_passSet_p4 hR hc hj
  have hjc := ne_of_mem_passSet hj
  -- In either direction the two terms form a Hom-pair and mutation reflects the passer.
  obtain ⟨hxy, hjH, hcls⟩ : 0 < bil (symz d B0) x y ∧ j ∈ homPairSet V ∧
      ((Skew.ncMut V c j).cls = z ∨ (Skew.ncMut V c j).cls = -z) := by
    rcases hV.s_eq c with hc₀ | hc₁
    · have hj₁ := (hV.s_eq j).resolve_left fun hj₀ => hsign (hj₀.trans hc₀.symm)
      have hpair : IsHomPair V c j := ⟨hc₀, hj₁, (mem_passSet_pos_neg hc₀ hj₁).1 hj⟩
      have hbil : bil (symz d B0) x y = homDimS (V c).X (V j).X := hV.homPair_bil hR hpair
      refine ⟨by rw [hbil]; exact_mod_cast Nat.pos_of_ne_zero hpair.2.2, hpair.right_mem, Or.inl ?_⟩
      have hext : (V c).ext (V j) 1 = homDimS (V c).X (V j).X := SRepS.ext_eq_homDim (by omega)
      change (Skew.ncMut V c j).cls = p • (V c).X.dimv - (V j).X.dimv
      have hp : p = (homDimS (V c).X (V j).X : ℤ) / homDimS (V c).X (V c).X := by
        dsimp only [p, x]
        rw [hbil, hlen c]
      rw [hV.cls_ncMut_of_ne_pos hR hc₀ hjc, SRepS.cls_of_s_eq_zero hc₀,
        SRepS.cls_of_s_eq_neg_one hj₁, hext, hp, sub_eq_add_neg, add_comm]
    · have hj₀ := (hV.s_eq j).resolve_right fun hj₁ => hsign (hj₁.trans hc₁.symm)
      have hpair : IsHomPair V j c := ⟨hj₀, hc₁, (mem_passSet_neg_pos hc₁ hj₀).1 hj⟩
      have hbil : bil (symz d B0) x y = homDimS (V j).X (V c).X := hV.homPair_bil_swap hR hpair
      refine ⟨by rw [hbil]; exact_mod_cast Nat.pos_of_ne_zero hpair.2.2, hpair.left_mem, Or.inr ?_⟩
      have hext : (V j).ext (V c) 1 = homDimS (V j).X (V c).X := SRepS.ext_eq_homDim (by omega)
      change (Skew.ncMut V c j).cls = -(p • (V c).X.dimv - (V j).X.dimv)
      have hp : p = (homDimS (V j).X (V c).X : ℤ) / homDimS (V c).X (V c).X := by
        dsimp only [p, x]
        rw [hbil, hlen c]
      rw [hV.cls_ncMut_of_ne_neg hR hc₁ hjc, SRepS.cls_of_s_eq_neg_one hc₁,
        SRepS.cls_of_s_eq_zero hj₀, hext, hp, smul_neg, ← sub_eq_add_neg, neg_sub]
  have hmin : rootLen d B0 y * htS x ^ 2 ≤ rootLen d B0 x * htS y ^ 2 := by
    change rootLen d B0 (V j).X.dimv * (V c).X.totDim ^ 2 ≤
      rootLen d B0 (V c).X.dimv * (V j).X.totDim ^ 2
    rw [hlen j, hlen c]
    exact hc.2 j hjH
  have hx₀ := (V c).X.dimv_nonneg
  have hlt : p * htS x < 2 * htS y := root_estimate hR.1 (hreal c) (hreal j) hx₀
    (V j).X.dimv_nonneg (hV.dimv_ne hR hjc.symm) hxy hmin
  have hp₀ : 0 < p := Int.ediv_pos_of_pos_of_dvd hxy
    (realRoot_rootLen_pos hR.1 (hreal c)).le (realRoot_rootLen_dvd hR.1 (hreal c) y)
  have hz : (htS z).natAbs < (htS y).natAbs := by
    change (htS (p • x - y)).natAbs < (htS y).natAbs
    rw [htS_sub, htS_smul]
    exact natAbs_sub_lt_of_pos_lt_double (mul_pos hp₀ (htS_pos hx₀ (hV.isExc c).1)) hlt
  have hnew : (htS (Skew.ncMut V c j).cls).natAbs = (htS z).natAbs := by
    rcases hcls with he | he
    · rw [he]
    · rw [he, htS_neg, Int.natAbs_neg]
  have hold : (htS (V j).cls).natAbs = (htS y).natAbs := by
    rcases hV.s_eq j with hj₀ | hj₁
    · rw [SRepS.cls_of_s_eq_zero hj₀]
    · rw [SRepS.cls_of_s_eq_neg_one hj₁, htS_neg, Int.natAbs_neg]
  rw [sum_natAbs_eq_natAbs_ht (Skew.ncMut V c j).cls_nonneg_or_nonpos,
    sum_natAbs_eq_natAbs_ht (V j).cls_nonneg_or_nonpos, hnew, hold]
  exact hz

/-- Mutation at a normalized-height minimizer strictly decreases the total size of the family. -/
theorem size_ncMut_lt (hR : RealS S d B0) (hV : IsNoncrossingS V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c : Fin n}
    (hc : IsDescentIndexS V c) : size (Skew.ncMut V c) < size V := by
  have hpass : (passSet V c).Nonempty := by
    rcases hV.s_eq c with hc₀ | hc₁
    · obtain ⟨b, hb⟩ := exists_homPair_of_pos hc.1 hc₀
      exact ⟨b, (mem_passSet_pos_neg hc₀ hb.2.1).2 hb.2.2⟩
    · obtain ⟨b, hb⟩ := exists_homPair_of_neg hc.1 hc₁
      exact ⟨b, (mem_passSet_neg_pos hc₁ hb.1).2 hb.2.2⟩
  obtain ⟨b, hb⟩ := hpass
  unfold size
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨b, Finset.mem_univ _, hV.sum_natAbs_cls_ncMut_lt hR hroot hc hb⟩
  by_cases hj : j ∈ passSet V c
  · exact (hV.sum_natAbs_cls_ncMut_lt hR hroot hc hj).le
  · by_cases hjc : j = c
    · subst j
      simp only [hV.cls_ncMut_self, Pi.neg_apply, Int.natAbs_neg, le_rfl]
    · rw [ncMut_of_not_mem hjc hj]

end IsNoncrossingS

/-- Every noncrossing family with real-root classes outside the signed-simple families admits
an elementary mutation that strictly decreases its size. -/
theorem ncMut_descent (hR : RealS S d B0) (hV : IsNoncrossingS V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) (hns : ¬ IsSignedSimpleS V) :
    ∃ c, size (ncMut V c) < size V := by
  obtain ⟨c, hc⟩ := exists_isDescentIndexS hV (hV.homPairSet_nonempty hR hroot hns)
  exact ⟨c, hV.size_ncMut_lt hR hroot hc⟩

/-- Every noncrossing family of a realizing species with real-root classes reaches a
signed-simple family by noncrossing mutation. -/
theorem ncConnectedS (hR : RealS S d B0) : NCConnectedS S B0 :=
  ncConnected_of_measure hR size fun _ hV hroot hns => ncMut_descent hR hV hroot hns

end QuiverMutation.Skew
