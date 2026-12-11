import QuiverMutation.SpecBounds.PerronGap

/-!
# Mahler-measure value bounds (R15.3, "Value bounds")

`docs/adjacent-descent/PROVER-INSIGHTS.md`, R15.3: for a root `α` of a monic integer polynomial `Q` and an
integer polynomial `P` with `P(α) ≠ 0` and `|P(z)| ≤ A max(1,|z|)^e` on `ℂ`,
`|P(α)| ≥ 1 / (A^{deg Q − 1} M(Q)^e)`, where `M(Q) = ∏ max(1,|γ|)` over the complex roots `γ` of `Q` is the
Mahler measure of `Q`.

* `mahlerProd Q`: `∏ max(1,|γ|)` over the complex roots of `Q` (with multiplicity);
* `mahlerProd_le_of_circle`: `M(Q) ≤ B` if `|Q| ≤ B` on the unit circle (Jensen; Mathlib's
  `mahlerMeasure_eq_leadingCoeff_mul_prod_roots` and `circleAverage_mono_on_of_le_circle`);
* `max_one_norm_root_le`: `max(1,|α|) ≤ M(Q)` for a root `α`;
* `norm_value_lower`: the norm argument. With `F = minpoly ℤ α` and its conjugates `α_i`, `∏ P(α_i)` is the
  nonzero integer `Res(F, P)` (`one_le_norm_prod_eval`), the conjugates are roots of `Q`, and each factor
  `i ≠ i₀` is `≤ A max(1,|α_i|)^e`.
-/

namespace SpecBounds

open Polynomial

/-- The Mahler measure of a monic integer polynomial: `∏ max(1, |γ|)` over its complex roots. -/
noncomputable def mahlerProd (Q : ℤ[X]) : ℝ :=
  ((Q.map (Int.castRingHom ℂ)).roots.map (fun a => max 1 ‖a‖)).prod

lemma one_le_mahlerProd (Q : ℤ[X]) : 1 ≤ mahlerProd Q :=
  one_le_prod_max_one_norm_roots _

lemma aeval_eq_eval_map (Q : ℤ[X]) (z : ℂ) : aeval z Q = (Q.map (Int.castRingHom ℂ)).eval z := by
  rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]

/-- A product of reals `≥ 1` over a sub-multiset is at most the whole product. -/
lemma multiset_prod_le_of_le {s t : Multiset ℝ} (hst : s ≤ t) (h1 : ∀ x ∈ t, 1 ≤ x) :
    s.prod ≤ t.prod := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hst
  rw [Multiset.prod_add]
  have hs : 0 ≤ s.prod := Multiset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (Multiset.mem_add.2 (Or.inl hx)))
  have hu : 1 ≤ u.prod := Multiset.one_le_prod fun x hx => h1 x (Multiset.mem_add.2 (Or.inr hx))
  nlinarith

/-- **A root is at most the Mahler measure.** -/
theorem max_one_norm_root_le {Q : ℤ[X]} (hQ : Q ≠ 0) {z : ℂ} (hz : aeval z Q = 0) :
    max 1 ‖z‖ ≤ mahlerProd Q := by
  have hQc : Q.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hQ
  have hmem : z ∈ (Q.map (Int.castRingHom ℂ)).roots := by
    rw [mem_roots hQc, IsRoot, ← aeval_eq_eval_map]; exact hz
  unfold mahlerProd
  have hle : ({max 1 ‖z‖} : Multiset ℝ) ≤ (Q.map (Int.castRingHom ℂ)).roots.map (fun a => max 1 ‖a‖) :=
    Multiset.singleton_le.2 (Multiset.mem_map_of_mem _ hmem)
  have := multiset_prod_le_of_le hle (fun x hx => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx; exact le_max_left _ _)
  simpa using this

/-- **Mahler measure ≤ the maximum on the unit circle** (Jensen's formula). -/
theorem mahlerProd_le_of_circle {Q : ℤ[X]} (hQ : Q.Monic) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖aeval z Q‖ ≤ B) : mahlerProd Q ≤ B := by
  set p := Q.map (Int.castRingHom ℂ) with hp
  have hpm : p.Monic := hQ.map _
  have hp0 : p ≠ 0 := hpm.ne_zero
  have heq : mahlerProd Q = p.mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hpm.leadingCoeff, norm_one, one_mul]; rfl
  rw [heq, mahlerMeasure_def_of_ne_zero hp0]
  have hB0 : 0 < B := by linarith
  have hlog : p.logMahlerMeasure ≤ Real.log B := by
    rw [logMahlerMeasure_def]
    apply Real.circleAverage_mono_on_of_le_circle
    · exact (analyticOnNhd_id.aeval_polynomial p).meromorphicOn.circleIntegrable_log_norm
    · intro x hx
      rw [abs_one, mem_sphere_zero_iff_norm] at hx
      have hb := h x hx
      rw [aeval_eq_eval_map] at hb
      by_cases h0 : p.eval x = 0
      · rw [h0, norm_zero, Real.log_zero]; exact Real.log_nonneg hB
      · exact Real.log_le_log (norm_pos_iff.2 h0) hb
  calc Real.exp p.logMahlerMeasure ≤ Real.exp (Real.log B) := Real.exp_le_exp.2 hlog
    _ = B := Real.exp_log hB0

/-- **The norm argument** (R15.3 / R16.1 "zero threshold"): a nonzero value `P(α)` at a root `α` of a monic
integer polynomial `Q` satisfies `1 ≤ |P(α)| · A^{deg Q − 1} · M(Q)^e`, given `|P(z)| ≤ A max(1,|z|)^e`. -/
theorem norm_value_lower {Q : ℤ[X]} (hQ : Q.Monic) {r : ℂ} (hr : aeval r Q = 0) {P : ℤ[X]}
    (hP : aeval r P ≠ 0) {A : ℝ} (hA : 1 ≤ A) {e : ℕ}
    (hbd : ∀ z : ℂ, ‖aeval z P‖ ≤ A * max 1 ‖z‖ ^ e) :
    1 ≤ ‖aeval r P‖ * (A ^ (Q.natDegree - 1) * mahlerProd Q ^ e) := by
  classical
  have hint : IsIntegral ℤ r := ⟨Q, hQ, by rw [← aeval_def]; exact hr⟩
  have hintQ : IsIntegral ℚ r := hint.tower_top
  set F := minpoly ℤ r with hF
  set Fc := F.map (Int.castRingHom ℂ) with hFc
  have hFmon : F.Monic := minpoly.monic hint
  have hFcmon : Fc.Monic := hFmon.map _
  have hFc_eq : Fc = (minpoly ℚ r).map (algebraMap ℚ ℂ) := by
    rw [hFc, minpoly_rat_eq hint, Polynomial.map_map]; congr 1
  have hsep : Fc.Separable := by
    rw [hFc_eq]; exact (minpoly.irreducible hintQ).separable.map
  obtain ⟨d, hd, α, hinj, hfam⟩ : ∃ d, d = Fc.natDegree ∧ ∃ α : Fin d → ℂ, Function.Injective α ∧
      Fc = ∏ i, (X - C (α i)) := ⟨_, rfl, exists_root_family Fc hFcmon (nodup_roots hsep)⟩
  have hα : IsRootFamily F α := hfam
  have hdvd : F ∣ Q := minpoly.isIntegrallyClosed_dvd hint hr
  -- `r` is one of the `α i`
  obtain ⟨i0, hi0⟩ : ∃ i0, r = α i0 := by
    have : Fc.eval r = 0 := by rw [← aeval_eq_eval_map]; exact minpoly.aeval ℤ r
    exact (eval_family_eq_zero_iff hα r).mp this
  -- `P` vanishes at no conjugate
  have hPq : ∀ z : ℂ, aeval z (P.map (Int.castRingHom ℚ)) = aeval z P := fun z => by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  have hnz : ∀ i, (P.map (Int.castRingHom ℂ)).eval (α i) ≠ 0 := by
    intro i h0
    apply hP
    have hroot : aeval (α i) (P.map (Int.castRingHom ℚ)) = 0 := by
      rw [hPq, aeval_eq_eval_map]; exact h0
    have hdv : minpoly ℚ (α i) ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd ℚ _ hroot
    rw [minpoly_root_eq hint hα i] at hdv
    obtain ⟨g, hg⟩ := hdv
    rw [← hPq, hg, map_mul, minpoly.aeval, zero_mul]
  have hne : ∏ i, (P.map (Int.castRingHom ℂ)).eval (α i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => hnz i
  have h1 := one_le_norm_prod_eval hFmon hα P hne
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)] at h1
  have hPr : ‖(P.map (Int.castRingHom ℂ)).eval (α i0)‖ = ‖aeval r P‖ := by
    rw [aeval_eq_eval_map, hi0]
  rw [hPr] at h1
  -- the other factors
  have hA0 : 0 ≤ A := by linarith
  have hother : ∏ i ∈ Finset.univ.erase i0, ‖(P.map (Int.castRingHom ℂ)).eval (α i)‖ ≤
      ∏ i ∈ Finset.univ.erase i0, (A * max 1 ‖α i‖ ^ e) := by
    apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
    intro i _
    rw [← aeval_eq_eval_map]; exact hbd (α i)
  have hsplit : ∏ i ∈ Finset.univ.erase i0, (A * max 1 ‖α i‖ ^ e) =
      A ^ (d - 1) * (∏ i ∈ Finset.univ.erase i0, max 1 ‖α i‖) ^ e := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  have hge1 : ∀ i, 1 ≤ max 1 ‖α i‖ := fun i => le_max_left _ _
  have herase : ∏ i ∈ Finset.univ.erase i0, max 1 ‖α i‖ ≤ ∏ i, max 1 ‖α i‖ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have : 0 ≤ ∏ i ∈ Finset.univ.erase i0, max 1 ‖α i‖ :=
      Finset.prod_nonneg fun i _ => le_trans zero_le_one (hge1 i)
    nlinarith [hge1 i0]
  -- conjugates are roots of `Q`
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hroots : ∏ i, max 1 ‖α i‖ ≤ mahlerProd Q := by
    have hle : Fc.roots ≤ (Q.map (Int.castRingHom ℂ)).roots :=
      roots.le_of_dvd ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hQ0)
        (Polynomial.map_dvd _ hdvd)
    rw [roots_of_family hα] at hle
    have := multiset_prod_le_of_le (Multiset.map_le_map (f := fun a : ℂ => max 1 ‖a‖) hle)
      (fun x hx => by obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx; exact le_max_left _ _)
    rw [Multiset.map_map] at this
    unfold mahlerProd
    calc ∏ i, max 1 ‖α i‖ = (Finset.univ.val.map ((fun a : ℂ => max 1 ‖a‖) ∘ α)).prod := rfl
      _ ≤ _ := this
  have hdn : d ≤ Q.natDegree := by
    rw [hd, hFc, natDegree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_le_of_dvd hdvd hQ0
  have hpow : A ^ (d - 1) ≤ A ^ (Q.natDegree - 1) := pow_le_pow_right₀ hA (by omega)
  have hP0 : 0 ≤ ‖aeval r P‖ := norm_nonneg _
  have hE0 : 0 ≤ ∏ i ∈ Finset.univ.erase i0, max 1 ‖α i‖ :=
    Finset.prod_nonneg fun i _ => le_trans zero_le_one (hge1 i)
  calc (1 : ℝ) ≤ ‖aeval r P‖ * ∏ i ∈ Finset.univ.erase i0, ‖(P.map (Int.castRingHom ℂ)).eval (α i)‖ := h1
    _ ≤ ‖aeval r P‖ * (A ^ (d - 1) * (∏ i ∈ Finset.univ.erase i0, max 1 ‖α i‖) ^ e) := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_left hother hP0
    _ ≤ ‖aeval r P‖ * (A ^ (Q.natDegree - 1) * mahlerProd Q ^ e) := by
        apply mul_le_mul_of_nonneg_left _ hP0
        apply mul_le_mul hpow (pow_le_pow_left₀ hE0 (herase.trans hroots) e) (by positivity)
          (by positivity)

end SpecBounds
