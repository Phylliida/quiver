import QuiverMutation.BBH.CompLess4

/-!
# BBH Theorem 4.2 c) for `C > 4`: `V(C)` is connected

* `inward_path` — for `C ≥ 4` and `|z| ≥ 2`, a point of `V(C)` is joined inside its `z`-slice to a
  point with `|x| ≤ 2` (`< 2` if `C > 4`), moving `x` towards `0` along the slice curve.
* `connect_small` — every point of `V(C)` (`C ≥ 4`) with some coordinate of absolute value `< 2`
  lies in a connected subset of `V(C)` meeting the base `E(0) ∪ rot3(E(0))` (circles in the
  coordinate planes), via ellipse slices and the diagonal curve `(s(t), s(t), t)`.
* **`VC_preconnected_gt4`** — `V(C)` is connected for `C > 4`.
-/

namespace QuiverMutation.BBH

open Set

variable {C : ℝ}

/-- `s(t) = √((C − t²)/(2 − t))` on `(−2, 2)` (the diagonal point of the ellipse slice). -/
noncomputable def gD (C t : ℝ) : R3 := (sB C t, sB C t, t)

lemma gD_mem_slice (hC : 4 ≤ C) {t : ℝ} (ht : |t| < 2) : gD C t ∈ emb t '' VS C t := by
  rw [abs_lt] at ht
  have ht2 : 0 < 2 - t := by linarith
  have hnum : 0 ≤ C - t ^ 2 := by nlinarith
  have hs2 : sB C t ^ 2 = (C - t ^ 2) / (2 - t) := Real.sq_sqrt (div_nonneg hnum ht2.le)
  refine ⟨(sB C t, sB C t), ?_, rfl⟩
  simp only [VS, mem_setOf_eq, fz]
  have : sB C t ^ 2 * (2 - t) = C - t ^ 2 := by rw [hs2]; field_simp
  nlinarith

lemma gD_continuousOn : ContinuousOn (gD C) (Ioo (-2) 2) := by
  unfold gD sB
  apply ContinuousOn.prodMk
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => by simp only [mem_Ioo] at ht; linarith [ht.2])).sqrt
  apply ContinuousOn.prodMk
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => by simp only [mem_Ioo] at ht; linarith [ht.2])).sqrt
  · exact continuousOn_id

/-- The base `E(0) ∪ rot3(E(0))`. -/
def baseSet (C : ℝ) : Set R3 := emb 0 '' VS C 0 ∪ rot3 '' (emb 0 '' VS C 0)

/-- The base point `(√C, 0, 0)`. -/
noncomputable def bpt (C : ℝ) : R3 := (Real.sqrt C, 0, 0)

lemma bpt_mem_E0 (hC : 0 ≤ C) : bpt C ∈ emb 0 '' VS C 0 :=
  ⟨(Real.sqrt C, 0), by simp [VS, fz, Real.sq_sqrt hC], rfl⟩

lemma bpt_mem_rotE0 (hC : 0 ≤ C) : bpt C ∈ rot3 '' (emb 0 '' VS C 0) :=
  ⟨(0, Real.sqrt C, 0), ⟨(0, Real.sqrt C), by simp [VS, fz, Real.sq_sqrt hC], rfl⟩, rfl⟩

lemma rot3i_bpt_mem (hC : 0 ≤ C) : rot3i (bpt C) ∈ emb 0 '' VS C 0 :=
  ⟨(0, Real.sqrt C), by simp [VS, fz, Real.sq_sqrt hC], rfl⟩

lemma rot3_bpt_mem (hC : 0 ≤ C) : rot3 (bpt C) ∈ rot3 '' (emb 0 '' VS C 0) :=
  ⟨bpt C, bpt_mem_E0 hC, rfl⟩

lemma baseSet_preconnected (hC : 0 ≤ C) : IsPreconnected (baseSet C) := by
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  have hE := emb_image_preconnected 0 (ellipse_preconnected h0 C)
  exact union_preconnected hE (hE.image _ continuous_rot3.continuousOn) (bpt_mem_E0 hC)
    (bpt_mem_rotE0 hC)

lemma baseSet_sub : baseSet C ⊆ VC C := by
  rintro _ (h | ⟨q, hq, rfl⟩)
  · exact emb_slice_sub h
  · have := emb_slice_sub hq
    simp only [VC, mem_setOf_eq] at this ⊢; rw [fM_rot3, this]

/-- Points with `|z| < 2` connect to the base inside `T ⊆ V(C)` (`C ≥ 4`); `T` lies in the union of the
ellipse slices with `|height| < 2`, the diagonal curve and `E(0)`. -/
lemma connect_z (hC : 4 ≤ C) {p : R3} (hp : p ∈ VC C) (hz : |p.2.2| < 2) :
    ∃ T ⊆ emb p.2.2 '' VS C p.2.2 ∪ gD C '' Ioo (-2) 2 ∪ emb 0 '' VS C 0,
      IsPreconnected T ∧ p ∈ T ∧ bpt C ∈ T := by
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  have hcurve : IsPreconnected (gD C '' Ioo (-2) 2) := isPreconnected_Ioo.image _ gD_continuousOn
  have hz' : p.2.2 ∈ Ioo (-2 : ℝ) 2 := by rw [mem_Ioo, ← abs_lt]; exact hz
  have h1 := union_preconnected (emb_image_preconnected _ (ellipse_preconnected hz C)) hcurve
    (gD_mem_slice hC hz) ⟨p.2.2, hz', rfl⟩
  have h2 := union_preconnected h1 (emb_image_preconnected 0 (ellipse_preconnected h0 C))
    (Or.inr ⟨0, by norm_num, rfl⟩) (gD_mem_slice hC h0)
  exact ⟨_, subset_rfl, h2, Or.inl (Or.inl (mem_emb_slice hp)), Or.inr (bpt_mem_E0 (by linarith))⟩

/-- Every point of `V(C)` (`C ≥ 4`) with some coordinate of absolute value `< 2` lies in a connected
subset of `V(C)` containing the base point; the subset avoids points all of whose coordinates have
absolute value `≥ 2`... and lies in `V(C)`. -/
lemma connect_small (hC : 4 ≤ C) {p : R3} (hp : p ∈ VC C)
    (h : |p.1| < 2 ∨ |p.2.1| < 2 ∨ |p.2.2| < 2) :
    ∃ T ⊆ VC C, IsPreconnected T ∧ p ∈ T ∧ bpt C ∈ T ∧
      ∀ q ∈ T, |q.1| < 2 ∨ |q.2.1| < 2 ∨ |q.2.2| < 2 := by
  have hC0 : 0 ≤ C := by linarith
  -- the ambient pieces all have a small coordinate and lie in `V(C)`
  have hsmall : ∀ {z : ℝ}, |z| < 2 → ∀ q ∈ emb z '' VS C z, |q.2.2| < 2 := by
    rintro z hz _ ⟨q, -, rfl⟩; exact hz
  have hcurve_small : ∀ q ∈ gD C '' Ioo (-2) 2, |q.2.2| < 2 := by
    rintro _ ⟨t, ht, rfl⟩; simp only [gD]; rw [abs_lt]; exact ht
  have hcurve_V : gD C '' Ioo (-2) 2 ⊆ VC C := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : |t| < 2 := by rw [abs_lt]; exact ht
    exact emb_slice_sub (gD_mem_slice hC ht')
  have hsub : ∀ {z : ℝ}, |z| < 2 → emb z '' VS C z ∪ gD C '' Ioo (-2) 2 ∪ emb 0 '' VS C 0 ⊆ VC C ∧
      ∀ q ∈ emb z '' VS C z ∪ gD C '' Ioo (-2) 2 ∪ emb 0 '' VS C 0, |q.2.2| < 2 := by
    intro z hz
    refine ⟨union_subset (union_subset emb_slice_sub hcurve_V) emb_slice_sub, ?_⟩
    rintro q ((hq | hq) | hq)
    · exact hsmall hz q hq
    · exact hcurve_small q hq
    · exact hsmall (by norm_num) q hq
  have hbase := baseSet_preconnected hC0
  have hbase_small : ∀ q ∈ baseSet C, |q.1| < 2 ∨ |q.2.1| < 2 ∨ |q.2.2| < 2 := by
    rintro q (⟨r, -, rfl⟩ | ⟨_, ⟨r, -, rfl⟩, rfl⟩)
    · right; right; simp [emb]
    · right; left; simp [emb, rot3]
  rcases h with h | h | h
  · -- `|x| < 2`: rotate (`rot3 p` has third coordinate `x`)
    have hq : rot3 p ∈ VC C := by simp only [VC, mem_setOf_eq] at hp ⊢; rw [fM_rot3, hp]
    obtain ⟨T, hTs, hT, hpT, hbT⟩ := connect_z hC hq (by simpa [rot3] using h)
    obtain ⟨hsV, hss⟩ := hsub (show |(rot3 p).2.2| < 2 by simpa [rot3] using h)
    refine ⟨rot3i '' T ∪ baseSet C, union_subset ?_ baseSet_sub,
      union_preconnected (hT.image _ continuous_rot3i.continuousOn) hbase
        ⟨bpt C, hbT, rfl⟩ (Or.inl (rot3i_bpt_mem hC0)),
      Or.inl ⟨rot3 p, hpT, rot3i_rot3 p⟩, Or.inr (Or.inl (bpt_mem_E0 hC0)), ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      have := hsV (hTs hr)
      simp only [VC, mem_setOf_eq] at this ⊢; rw [fM_rot3i, this]
    · rintro q (⟨r, hr, rfl⟩ | hq)
      · left; have := hss r (hTs hr); simpa [rot3i] using this
      · exact hbase_small q hq
  · -- `|y| < 2`: rotate the other way
    have hq : rot3i p ∈ VC C := by simp only [VC, mem_setOf_eq] at hp ⊢; rw [fM_rot3i, hp]
    obtain ⟨T, hTs, hT, hpT, hbT⟩ := connect_z hC hq (by simpa [rot3i] using h)
    obtain ⟨hsV, hss⟩ := hsub (show |(rot3i p).2.2| < 2 by simpa [rot3i] using h)
    refine ⟨rot3 '' T ∪ baseSet C, union_subset ?_ baseSet_sub,
      union_preconnected (hT.image _ continuous_rot3.continuousOn) hbase
        ⟨bpt C, hbT, rfl⟩ (Or.inr (rot3_bpt_mem hC0)),
      Or.inl ⟨rot3i p, hpT, rot3_rot3i p⟩, Or.inr (Or.inl (bpt_mem_E0 hC0)), ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      have := hsV (hTs hr)
      simp only [VC, mem_setOf_eq] at this ⊢; rw [fM_rot3, this]
    · rintro q (⟨r, hr, rfl⟩ | hq)
      · right; left; have := hss r (hTs hr); simpa [rot3] using this
      · exact hbase_small q hq
  · obtain ⟨T, hTs, hT, hpT, hbT⟩ := connect_z hC hp h
    obtain ⟨hsV, hss⟩ := hsub h
    exact ⟨T, hTs.trans hsV, hT, hpT, hbT, fun q hq => Or.inr (Or.inr (hss q (hTs hq)))⟩

/-! ### The inward slice path -/

/-- **Inward path.** For `C ≥ 4`, `|z| ≥ 2` and `p = (x, y, z) ∈ V(C)`, there is a connected subset
of the slice `z = const` of `V(C)` containing `p` and a point `q` with `|q.1| ≤ 2`, and `|q.1| < 2` if
`C > 4`. -/
lemma inward_path (hC : 4 ≤ C) {p : R3} (hp : p ∈ VC C) (hz : 2 ≤ |p.2.2|) :
    ∃ S ⊆ VC C, IsPreconnected S ∧ p ∈ S ∧ (∀ q ∈ S, q.2.2 = p.2.2) ∧
      ∃ q ∈ S, |q.1| ≤ 2 ∧ (4 < C → |q.1| < 2) := by
  obtain ⟨x, y, z⟩ := p
  simp only at hz ⊢
  simp only [VC, mem_setOf_eq, fM_mk] at hp
  set w := 2 * y - z * x with hw
  set τ : ℝ := if 0 ≤ w then 1 else -1 with hτ
  have hz4 : 0 ≤ z ^ 2 - 4 := by nlinarith [sq_abs z, abs_nonneg z]
  let D : ℝ → ℝ := fun X => (z ^ 2 - 4) * X ^ 2 - 4 * (z ^ 2 - C)
  have hDx : D x = w ^ 2 := by simp only [D, hw]; nlinarith [hp]
  -- the target abscissa
  set X1 : ℝ := if z ^ 2 ≤ C then 0
    else (if 0 ≤ x then 1 else -1) * Real.sqrt (4 * (z ^ 2 - C) / (z ^ 2 - 4)) with hX1
  -- properties of `X1`
  have hX1D : 0 ≤ D X1 ∧ (∀ X ∈ uIcc x X1, D X1 ≤ D X) ∧ |X1| ≤ 2 ∧ (4 < C → |X1| < 2) := by
    by_cases hzC : z ^ 2 ≤ C
    · have e : X1 = 0 := by simp [hX1, hzC]
      rw [e]
      refine ⟨by simp only [D]; nlinarith, fun X _ => by simp only [D]; nlinarith [sq_nonneg X],
        by norm_num, fun _ => by norm_num⟩
    · push Not at hzC
      have hz4' : 0 < z ^ 2 - 4 := by
        rcases eq_or_lt_of_le hz4 with h | h
        · exfalso; nlinarith
        · exact h
      set xt := Real.sqrt (4 * (z ^ 2 - C) / (z ^ 2 - 4)) with hxt
      have hxt2 : xt ^ 2 = 4 * (z ^ 2 - C) / (z ^ 2 - 4) :=
        Real.sq_sqrt (div_nonneg (by linarith) hz4'.le)
      have hxt0 : 0 ≤ xt := Real.sqrt_nonneg _
      have hDt : D xt = 0 := by
        simp only [D]; rw [hxt2]; field_simp; ring
      -- `xt ≤ |x|`
      have hxx : xt ≤ |x| := by
        have : xt ^ 2 ≤ x ^ 2 := by
          have h1 : (z ^ 2 - 4) * xt ^ 2 ≤ (z ^ 2 - 4) * x ^ 2 := by
            have := hDx; simp only [D] at this hDt; nlinarith [sq_nonneg w]
          exact le_of_mul_le_mul_left h1 hz4'
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hxt0]
        exact Real.sqrt_le_sqrt this
      have hX1e : X1 = (if 0 ≤ x then 1 else -1) * xt := by simp [hX1, not_le.2 hzC]
      have hXsq : X1 ^ 2 = xt ^ 2 := by
        rw [hX1e]; split_ifs <;> ring
      have habs : |X1| = xt := by
        rw [hX1e]; split_ifs <;> simp [abs_of_nonneg hxt0]
      refine ⟨by simp only [D]; rw [hXsq]; simp only [D] at hDt; linarith, fun X hX => ?_, ?_, ?_⟩
      · simp only [D]; rw [hXsq]
        have hXX : xt ^ 2 ≤ X ^ 2 := by
          -- `X` lies between `x` and `±xt` (same sign as `x`), so `|X| ≥ xt`
          rw [mem_uIcc] at hX
          have : xt ≤ |X| := by
            rw [hX1e] at hX
            by_cases hx0 : 0 ≤ x
            · simp only [hx0, if_true, one_mul] at hX
              rw [abs_of_nonneg hx0] at hxx
              rcases hX with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                first
                | (rw [abs_of_nonneg (by linarith)]; linarith)
                | (rw [abs_of_nonpos (by linarith)]; linarith)
            · push Not at hx0
              simp only [show ¬ (0 ≤ x) by linarith, if_false, neg_one_mul] at hX
              rw [abs_of_neg hx0] at hxx
              rcases hX with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                first
                | (rw [abs_of_nonneg (by linarith)]; linarith)
                | (rw [abs_of_nonpos (by linarith)]; linarith)
          nlinarith [abs_nonneg X, sq_abs X]
        nlinarith
      · rw [habs]
        have : xt ^ 2 ≤ 4 := by
          rw [hxt2, div_le_iff₀ hz4']; nlinarith
        nlinarith
      · intro h4; rw [habs]
        have : xt ^ 2 < 4 := by
          rw [hxt2, div_lt_iff₀ hz4']; nlinarith
        nlinarith
  obtain ⟨hDX1, hmono, hX1abs, hX1abs'⟩ := hX1D
  have hDnn : ∀ X ∈ uIcc x X1, 0 ≤ D X := fun X hX => le_trans hDX1 (hmono X hX)
  let γ : ℝ → R3 := fun X => (X, (z * X + τ * Real.sqrt (D X)) / 2, z)
  have hτsq : τ * τ = 1 := by simp only [hτ]; split_ifs <;> norm_num
  have hγV : ∀ X ∈ uIcc x X1, γ X ∈ VC C := by
    intro X hX
    have hsq := Real.sq_sqrt (hDnn X hX)
    simp only [VC, mem_setOf_eq, fM_mk, γ]
    have : (τ * Real.sqrt (D X)) ^ 2 = D X := by
      rw [mul_pow, hsq, show τ ^ 2 = τ * τ by ring, hτsq, one_mul]
    simp only [D] at this ⊢
    nlinarith [this]
  have hγx : γ x = (x, y, z) := by
    simp only [γ, Prod.mk.injEq, true_and, and_true]
    rw [hDx, Real.sqrt_sq_eq_abs]
    simp only [hτ, hw]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hγc : ContinuousOn γ (uIcc x X1) := by
    simp only [γ, D]
    apply ContinuousOn.prodMk continuousOn_id
    apply ContinuousOn.prodMk _ continuousOn_const
    exact ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (by fun_prop : ContinuousOn
        (fun X => (z ^ 2 - 4) * X ^ 2 - 4 * (z ^ 2 - C)) _).sqrt)).div_const _
  refine ⟨γ '' uIcc x X1, ?_, isPreconnected_uIcc.image _ hγc, ⟨x, left_mem_uIcc, hγx⟩, ?_,
    γ X1, ⟨X1, right_mem_uIcc, rfl⟩, by simpa [γ] using hX1abs, fun h4 => by simpa [γ] using hX1abs' h4⟩
  · rintro _ ⟨X, hX, rfl⟩; exact hγV X hX
  · rintro _ ⟨X, -, rfl⟩; rfl

/-- **`V(C)` is connected for `C > 4`.** -/
theorem VC_preconnected_gt4 (hC : 4 < C) : IsPreconnected (VC C) := by
  apply isPreconnected_of_forall (bpt C)
  intro p hp
  by_cases h : |p.1| < 2 ∨ |p.2.1| < 2 ∨ |p.2.2| < 2
  · obtain ⟨T, hT, hTc, hpT, hbT, -⟩ := connect_small hC.le hp h
    exact ⟨T, hT, hbT, hpT, hTc⟩
  · push Not at h
    obtain ⟨S, hS, hSc, hpS, -, q, hqS, -, hq⟩ := inward_path hC.le hp h.2.2
    obtain ⟨T, hT, hTc, hqT, hbT, -⟩ := connect_small hC.le (hS hqS) (Or.inl (hq hC))
    exact ⟨S ∪ T, union_subset hS hT, Or.inr hbT, Or.inl hpS, union_preconnected hSc hTc hqS hqT⟩

end QuiverMutation.BBH
