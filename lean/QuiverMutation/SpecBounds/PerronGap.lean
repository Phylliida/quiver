import QuiverMutation.SpecBounds.VandBound

/-!
# A general Perron gap (RESULTS "General Perron gap (R15.2)")

`docs/adjacent-descent/PROVER-INSIGHTS.md`, R15.2: **`log₂ ρ ≥ 1/(18 n²)` for a simple, strictly dominant
real root `ρ > 1` of a monic integer polynomial of degree `n`** (`perron_gap`).

Proof (Vandermonde and Frobenius).  Let `F = minpoly ℤ ρ` (degree `d ≤ n`) with complex roots `αᵢ`, `p` a
prime in `(4d, 8d]` (Bertrand), and `G = minpoly ℤ ρ^p`.  Strict dominance and Galois conjugation (embeddings
into `ℂ` sending a root to `ρ`) show that the `αᵢ^p` are distinct, are the roots of `G`, and differ from all
`αⱼ`.  The Vandermonde determinant `V` of the `2d` nodes `αᵢ, αᵢ^p` factors as
`V(α) V(α^p) ∏ (αⱼ^p − αᵢ)`; the first two factors have norm `≥ 1` (discriminants, `|Res(P,P')|`), and
`∏ⱼ F(αⱼ^p) = p^d ∏ⱼ H(αⱼ)` with `F(X^p) = F(X)^p + p H(X)` (Frobenius), so `|V| ≥ p^d`.  Hadamard gives
`|V| ≤ (2d)^d ρ^{d(p+1)(2d−1)}`, hence `p/(2d) ≤ ρ^{(p+1)(2d−1)}`, and `(8d+1)(2d−1) ≤ 16 d²`.
The simplicity of `ρ` is not needed.
-/

namespace SpecBounds

open Polynomial Matrix

/-- A monic complex polynomial with distinct roots is `∏ (X − αᵢ)` for an injective enumeration. -/
theorem exists_root_family (f : ℂ[X]) (hf : f.Monic) (hnd : f.roots.Nodup) :
    ∃ α : Fin f.natDegree → ℂ, Function.Injective α ∧ f = ∏ i, (X - C (α i)) := by
  classical
  set s := f.roots.toFinset with hs
  have hcard : s.card = f.natDegree := by
    rw [hs, Multiset.toFinset_card_of_nodup hnd, ← (IsAlgClosed.splits f).natDegree_eq_card_roots]
  let e : Fin f.natDegree ≃ s := (s.equivFin.trans (finCongr hcard)).symm
  refine ⟨fun i => (e i : ℂ), fun i j h => e.injective (Subtype.ext h), ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hf]
  have hsv : s.val = f.roots := by rw [hs, Multiset.toFinset_val, hnd.dedup]
  rw [← hsv]
  rw [show (Multiset.map (fun a => X - C a) s.val).prod = ∏ a ∈ s, (X - C a) from rfl]
  rw [← Finset.prod_coe_sort s]
  exact (Fintype.prod_equiv e _ _ (fun i => rfl)).symm

/-- Frobenius: `F(X^p) − F(X)^p` is divisible by `p` in `ℤ[X]`. -/
theorem frobenius_dvd (F : ℤ[X]) (p : ℕ) [hp : Fact p.Prime] :
    ∃ H : ℤ[X], expand ℤ p F = F ^ p + C (p : ℤ) * H := by
  have h0 : (expand ℤ p F - F ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self]
  have hdvd : C (p : ℤ) ∣ expand ℤ p F - F ^ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    have := congrArg (fun g => g.coeff k) h0
    simp only [coeff_map, coeff_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  obtain ⟨H, hH⟩ := hdvd
  exact ⟨H, by rw [← hH]; ring⟩

section Conj

variable {r : ℂ} (hint : IsIntegral ℤ r) {d : ℕ} {α : Fin d → ℂ}

include hint in
lemma minpoly_rat_eq : minpoly ℚ r = (minpoly ℤ r).map (Int.castRingHom ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]; rfl

include hint in
lemma aeval_minpoly_rat_iff (z : ℂ) :
    aeval z (minpoly ℚ r) = 0 ↔ ((minpoly ℤ r).map (Int.castRingHom ℂ)).eval z = 0 := by
  rw [minpoly_rat_eq hint, aeval_def, eval₂_map, eval_map]
  have : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
  rw [this]

lemma eval_family_eq_zero_iff (hα : IsRootFamily (minpoly ℤ r) α) (z : ℂ) :
    ((minpoly ℤ r).map (Int.castRingHom ℂ)).eval z = 0 ↔ ∃ i, z = α i := by
  rw [hα, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

include hint in
lemma minpoly_root_eq (hα : IsRootFamily (minpoly ℤ r) α) (i : Fin d) :
    minpoly ℚ (α i) = minpoly ℚ r := by
  have hroot : aeval (α i) (minpoly ℚ r) = 0 :=
    (aeval_minpoly_rat_iff hint _).mpr ((eval_family_eq_zero_iff hα _).mpr ⟨i, rfl⟩)
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint.tower_top) hroot
    (minpoly.monic hint.tower_top)).symm

include hint in
/-- **Conjugation**: an embedding of `ℚ(α)` into `ℂ` sending `αᵢ` to `r` permutes the roots. -/
theorem exists_conj (hα : IsRootFamily (minpoly ℤ r) α) (i : Fin d) :
    ∃ φ : IntermediateField.adjoin ℚ (Set.range α) →ₐ[ℚ] ℂ,
      φ ⟨α i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = r ∧
      ∀ j, ∃ m, φ ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ = α m := by
  have hintQ : IsIntegral ℚ r := hint.tower_top
  have hK : ∀ s ∈ Set.range α, IsIntegral ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
    rintro s ⟨j, rfl⟩
    refine ⟨?_, IsAlgClosed.splits _⟩
    exact ⟨minpoly ℚ r, minpoly.monic hintQ,
      (aeval_minpoly_rat_iff hint _).mpr ((eval_family_eq_zero_iff hα _).mpr ⟨j, rfl⟩)⟩
  have hy : aeval r (minpoly ℚ (α i)) = 0 := by
    rw [minpoly_root_eq hint hα i]; exact minpoly.aeval ℚ r
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval hK
    (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) hy
  refine ⟨φ, hφ, fun j => ?_⟩
  have h0 : aeval (⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range α)) (minpoly ℚ r) = 0 := by
    apply Subtype.val_injective
    have := aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin ℚ (Set.range α)))
      (⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range α))
      (minpoly ℚ r)
    simp only [IntermediateField.coe_val] at this
    rw [← this, IntermediateField.coe_zero]
    exact (aeval_minpoly_rat_iff hint _).mpr ((eval_family_eq_zero_iff hα _).mpr ⟨j, rfl⟩)
  have h1 : aeval (φ ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩) (minpoly ℚ r) = 0 := by
    rw [aeval_algHom_apply, h0, map_zero]
  exact (eval_family_eq_zero_iff hα _).mp ((aeval_minpoly_rat_iff hint _).mp h1)

end Conj

section Dominance

variable {r : ℂ} (hint : IsIntegral ℤ r) {d : ℕ} {α : Fin d → ℂ} {ρ : ℝ}

include hint in
/-- The `p`-th powers of the roots are distinct (strict dominance). -/
theorem pow_injective_of_dom (hα : IsRootFamily (minpoly ℤ r) α) (hinj : Function.Injective α)
    (hr : r = ρ) (hρ : 0 < ρ)
    (hdom : ∀ z, ((minpoly ℤ r).map (Int.castRingHom ℂ)).eval z = 0 → z ≠ r → ‖z‖ < ρ)
    {p : ℕ} (hp : p ≠ 0) : Function.Injective fun i => α i ^ p := by
  intro i j hij
  simp only at hij
  by_contra hne
  obtain ⟨φ, hφ, hperm⟩ := exists_conj hint hα i
  obtain ⟨m, hm⟩ := hperm j
  have hne' : α m ≠ r := by
    intro h
    rw [← hφ, ← hm] at h
    exact hne (hinj (congrArg Subtype.val (φ.injective h)).symm)
  have hpow : α m ^ p = r ^ p := by
    rw [← hm, ← hφ, ← map_pow, ← map_pow]
    congr 1
    exact Subtype.ext (by simp [hij])
  have hlt := hdom (α m) ((eval_family_eq_zero_iff hα _).mpr ⟨m, rfl⟩) hne'
  have hnorm : ‖α m‖ ^ p = ρ ^ p := by
    rw [← norm_pow, hpow, norm_pow, hr, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have := (pow_left_strictMonoOn₀ hp) (norm_nonneg _) hρ.le hlt
  simp only at this
  linarith

include hint in
/-- No root is the `p`-th power of a root (strict dominance, `ρ > 1`, `p ≥ 2`). -/
theorem ne_pow_of_dom (hα : IsRootFamily (minpoly ℤ r) α) (hr : r = ρ) (hρ : 1 < ρ)
    (hdom : ∀ z, ((minpoly ℤ r).map (Int.castRingHom ℂ)).eval z = 0 → z ≠ r → ‖z‖ < ρ)
    {p : ℕ} (hp : 2 ≤ p) (i j : Fin d) : α i ≠ α j ^ p := by
  intro hij
  obtain ⟨φ, hφ, hperm⟩ := exists_conj hint hα j
  obtain ⟨m, hm⟩ := hperm i
  have hpow : α m = r ^ p := by
    rw [← hm, ← hφ, ← map_pow]
    congr 1
    exact Subtype.ext (by simp [hij])
  have hle : ‖α m‖ ≤ ρ := by
    by_cases h : α m = r
    · rw [h, hr, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · exact (hdom (α m) ((eval_family_eq_zero_iff hα _).mpr ⟨m, rfl⟩) h).le
  rw [hpow, norm_pow, hr, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
  have : ρ ^ 1 < ρ ^ p := pow_lt_pow_right₀ hρ (by omega)
  simp at this
  linarith

end Dominance

section PowFamily

variable {r : ℂ} (hint : IsIntegral ℤ r) {d : ℕ} {α : Fin d → ℂ}

include hint in
/-- The `αᵢ^p` are roots of the minimal polynomial of `r^p`. -/
lemma pow_root_minpoly (hα : IsRootFamily (minpoly ℤ r) α) (p : ℕ) (i : Fin d) :
    ((minpoly ℤ (r ^ p)).map (Int.castRingHom ℂ)).eval (α i ^ p) = 0 := by
  have hintQ : IsIntegral ℚ r := hint.tower_top
  have hK : ∀ s ∈ ({r} : Set ℂ), IsIntegral ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
    rintro s rfl; exact ⟨hintQ, IsAlgClosed.splits _⟩
  have hy : aeval (α i) (minpoly ℚ r) = 0 :=
    (aeval_minpoly_rat_iff hint _).mpr ((eval_family_eq_zero_iff hα _).mpr ⟨i, rfl⟩)
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval hK
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton r)) hy
  set x : IntermediateField.adjoin ℚ ({r} : Set ℂ) := ⟨r, IntermediateField.subset_adjoin _ _ (Set.mem_singleton r)⟩
  have h0 : aeval (x ^ p) (minpoly ℚ (r ^ p)) = 0 := by
    apply Subtype.val_injective
    have := aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin ℚ ({r} : Set ℂ)))
      (x ^ p) (minpoly ℚ (r ^ p))
    simp only [IntermediateField.coe_val] at this
    rw [← this, IntermediateField.coe_zero]
    simp [x]
  have h1 : aeval (α i ^ p) (minpoly ℚ (r ^ p)) = 0 := by
    rw [← hφ, ← map_pow, aeval_algHom_apply, h0, map_zero]
  exact (aeval_minpoly_rat_iff (hint.pow p) _).mp h1

include hint in
lemma natDegree_family (hα : IsRootFamily (minpoly ℤ r) α) : (minpoly ℤ r).natDegree = d := by
  have h := congrArg natDegree hα
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_prod_of_monic _ _
    (fun i _ => monic_X_sub_C (α i))] at h
  simpa using h

include hint in
lemma natDegree_minpoly_pow_le (hα : IsRootFamily (minpoly ℤ r) α) (p : ℕ) :
    (minpoly ℤ (r ^ p)).natDegree ≤ d := by
  have hintQ : IsIntegral ℚ r := hint.tower_top
  have hfin := IntermediateField.adjoin.finiteDimensional hintQ
  set x : IntermediateField.adjoin ℚ ({r} : Set ℂ) :=
    ⟨r ^ p, pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton r)) p⟩
  have h1 : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ (IntermediateField.adjoin ℚ ({r} : Set ℂ)) :=
    minpoly.natDegree_le x
  have h2 : minpoly ℚ x = minpoly ℚ (r ^ p) := IntermediateField.minpoly_eq x
  rw [h2, IntermediateField.adjoin.finrank hintQ] at h1
  rw [← natDegree_family hint hα]
  have e1 : (minpoly ℤ (r ^ p)).natDegree = (minpoly ℚ (r ^ p)).natDegree := by
    rw [minpoly_rat_eq (hint.pow p), natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have e2 : (minpoly ℤ r).natDegree = (minpoly ℚ r).natDegree := by
    rw [minpoly_rat_eq hint, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  rw [e1, e2]
  exact h1

include hint in
/-- **The minimal polynomial of `r^p` is `∏ (X − αᵢ^p)`** (when the `αᵢ^p` are distinct). -/
theorem pow_family (hα : IsRootFamily (minpoly ℤ r) α) {p : ℕ}
    (hpinj : Function.Injective fun i => α i ^ p) :
    IsRootFamily (minpoly ℤ (r ^ p)) (fun i => α i ^ p) := by
  set Gc := (minpoly ℤ (r ^ p)).map (Int.castRingHom ℂ) with hGc
  have hmon : Gc.Monic := (minpoly.monic (hint.pow p)).map _
  have hnd : (Finset.univ.val.map fun i => α i ^ p).Nodup := Multiset.Nodup.map hpinj Finset.univ.nodup
  have hsub : (Finset.univ.val.map fun i => α i ^ p) ≤ Gc.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_roots hmon.ne_zero).mpr (pow_root_minpoly hint hα p i)
  have hcard : Gc.roots.card ≤ (Finset.univ.val.map fun i => α i ^ p).card := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine (card_roots' _).trans ?_
    rw [hGc, natDegree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_minpoly_pow_le hint hα p
  have hroots := Multiset.eq_of_le_of_card_le hsub hcard
  show Gc = _
  conv_lhs => rw [(IsAlgClosed.splits Gc).eq_prod_roots_of_monic hmon, ← hroots]
  rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

end PowFamily

/-! ### The Perron gap -/

/-- The quantitative core: for the nodes `αᵢ, αᵢ^p` the Vandermonde bounds give `p/(2d) ≤ ρ^{(2d−1)(p+1)}`. -/
theorem two_le_rho_pow (Q : ℤ[X]) (hQ : Q.Monic) (ρ : ℝ) (hρ : 1 < ρ) (hroot : aeval (ρ : ℂ) Q = 0)
    (hdom : ∀ z : ℂ, aeval z Q = 0 → z ≠ (ρ : ℂ) → ‖z‖ < ρ) :
    ∃ K : ℕ, K ≤ 18 * Q.natDegree ^ 2 ∧ 2 ≤ ρ ^ K := by
  classical
  set r : ℂ := (ρ : ℂ) with hr
  have hρ0 : 0 < ρ := by linarith
  have hint : IsIntegral ℤ r := ⟨Q, hQ, by rw [← aeval_def]; exact hroot⟩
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
  -- F divides Q; roots of F are roots of Q
  have hdvd : F ∣ Q := minpoly.isIntegrallyClosed_dvd hint hroot
  have haevalF : ∀ z : ℂ, aeval z F = Fc.eval z := by
    intro z; rw [aeval_def, eval₂_eq_eval_map, hFc, algebraMap_int_eq]
  have hdomF : ∀ z, Fc.eval z = 0 → z ≠ r → ‖z‖ < ρ := by
    intro z hz hne
    apply hdom z _ hne
    obtain ⟨K, hK⟩ := hdvd
    rw [hK, map_mul, haevalF, hz, zero_mul]
  have hdn : d ≤ Q.natDegree := by
    rw [hd, hFc, natDegree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_le_of_dvd hdvd hQ.ne_zero
  have hd1 : 1 ≤ d := by
    have : Fc.eval r = 0 := by rw [← haevalF]; exact minpoly.aeval ℤ r
    obtain ⟨i, _⟩ := (eval_family_eq_zero_iff hα r).mp this
    exact Nat.one_le_iff_ne_zero.mpr (fun h => (Fin.elim0 (h ▸ i)))
  -- the prime
  obtain ⟨p, hpp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * d) (by omega)
  haveI : Fact p.Prime := ⟨hpp⟩
  have hp2' : 2 ≤ p := hpp.two_le
  have hpinj := pow_injective_of_dom hint hα hinj hr hρ0 hdomF (p := p) (by omega)
  have hβ := pow_family hint hα hpinj
  -- Frobenius
  obtain ⟨H, hH⟩ := frobenius_dvd F p
  set Hc := H.map (Int.castRingHom ℂ) with hHc
  have hfrob : ∀ j, Fc.eval (α j ^ p) = p * Hc.eval (α j) := by
    intro j
    have h := congrArg (fun g => (g.map (Int.castRingHom ℂ)).eval (α j)) hH
    simp only [map_expand, expand_eval, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      map_C, eval_add, eval_pow, eval_mul, eval_C] at h
    have h0 : Fc.eval (α j) = 0 := (eval_family_eq_zero_iff hα _).mpr ⟨j, rfl⟩
    rw [← hFc] at h
    rw [h, h0, zero_pow (by omega), zero_add]
    simp [hHc]
  -- the cross product
  have hcross : ∏ i, ∏ j, (α j ^ p - α i) = (p : ℂ) ^ d * ∏ j, Hc.eval (α j) := by
    rw [Finset.prod_comm]
    have : ∀ j, ∏ i, (α j ^ p - α i) = Fc.eval (α j ^ p) := by
      intro j; rw [show Fc = ∏ i, (X - C (α i)) from hα, eval_prod]; simp
    simp only [this, hfrob, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hcross_ne : ∏ j, Hc.eval (α j) ≠ 0 := by
    intro h0
    have : ∏ i, ∏ j, (α j ^ p - α i) = 0 := by rw [hcross, h0, mul_zero]
    rw [Finset.prod_eq_zero_iff] at this
    obtain ⟨i, _, hi⟩ := this
    rw [Finset.prod_eq_zero_iff] at hi
    obtain ⟨j, _, hj⟩ := hi
    exact ne_pow_of_dom hint hα hr hρ hdomF hp2' i j (sub_eq_zero.mp hj).symm
  have hHnorm := one_le_norm_prod_eval hFmon hα H hcross_ne
  -- lower bound
  set v := Fin.append α (fun i => α i ^ p) with hv
  have hV1 := one_le_norm_det_vandermonde hFmon hinj hα
  have hV2 := one_le_norm_det_vandermonde (minpoly.monic (hint.pow p)) hpinj hβ
  have hlow : (p : ℝ) ^ d ≤ ‖(vandermonde v).det‖ := by
    rw [hv, det_vandermonde_append, norm_mul, norm_mul, hcross, norm_mul, norm_pow,
      Complex.norm_natCast]
    have h1 : (p : ℝ) ^ d ≤ (p : ℝ) ^ d * ‖∏ j, Hc.eval (α j)‖ := le_mul_of_one_le_right (by positivity) hHnorm
    calc (p : ℝ) ^ d ≤ 1 * 1 * ((p : ℝ) ^ d * ‖∏ j, Hc.eval (α j)‖) := by linarith
      _ ≤ _ := by gcongr
  -- upper bound
  have hαle : ∀ i, max 1 ‖α i‖ ≤ ρ := by
    intro i
    refine max_le hρ.le ?_
    by_cases h : α i = r
    · rw [h, hr, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    · exact (hdomF (α i) ((eval_family_eq_zero_iff hα _).mpr ⟨i, rfl⟩) h).le
  have hαple : ∀ i, max 1 ‖α i ^ p‖ ≤ ρ ^ p := by
    intro i
    refine max_le (one_le_pow₀ hρ.le) ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (hαle i)) p
  have hup := norm_sq_det_vandermonde_le v
  rw [Fin.prod_univ_add] at hup
  simp only [hv, Fin.append_left, Fin.append_right] at hup
  have hm : d + d - 1 = 2 * d - 1 := by omega
  set m := 2 * d - 1 with hmdef
  set A := ρ ^ m with hA
  set t : ℝ := ((d + d : ℕ) : ℝ) with ht
  have hup2 : ‖(vandermonde v).det‖ ^ 2 ≤ (t * A ^ 2) ^ d * (t * (A ^ p) ^ 2) ^ d := by
    have eA : ρ ^ (2 * (d + d - 1)) = A ^ 2 := by rw [hm, hA, ← pow_mul, mul_comm]
    have eB : (ρ ^ p) ^ (2 * (d + d - 1)) = (A ^ p) ^ 2 := by
      rw [hm, hA, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    calc ‖(vandermonde v).det‖ ^ 2 ≤ _ := hup
      _ ≤ (∏ _i : Fin d, (t * ρ ^ (2 * (d + d - 1)))) * ∏ _i : Fin d, (t * (ρ ^ p) ^ (2 * (d + d - 1))) := by
          gcongr with i _ i _
          · exact hαle i
          · exact hαple i
      _ = _ := by rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, eA, eB]
  -- combine
  set K := m * (p + 1) with hK
  refine ⟨K, ?_, ?_⟩
  · have : K ≤ 16 * d ^ 2 := by
      rw [hK, hmdef]
      have : p + 1 ≤ 8 * d + 1 := by omega
      calc (2 * d - 1) * (p + 1) ≤ (2 * d - 1) * (8 * d + 1) := Nat.mul_le_mul_left _ this
        _ ≤ 16 * d ^ 2 := by
          obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
          rw [show 2 * (e + 1) - 1 = 2 * e + 1 by omega]
          ring_nf; nlinarith
    have : d ^ 2 ≤ Q.natDegree ^ 2 := Nat.pow_le_pow_left hdn 2
    omega
  · have heq : (t * A ^ 2) ^ d * (t * (A ^ p) ^ 2) ^ d = (t * A ^ (p + 1)) ^ (2 * d) := by ring
    have hsq : (p : ℝ) ^ (2 * d) ≤ (t * A ^ (p + 1)) ^ (2 * d) := by
      calc (p : ℝ) ^ (2 * d) = ((p : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ ‖(vandermonde v).det‖ ^ 2 := by gcongr
        _ ≤ _ := hup2
        _ = _ := heq
    have hle : (p : ℝ) ≤ t * A ^ (p + 1) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp hsq
    have hAK : A ^ (p + 1) = ρ ^ K := by rw [hA, hK, ← pow_mul]
    rw [hAK, ht] at hle
    have hp4 : (4 * d : ℝ) < p := by exact_mod_cast hp1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    push_cast at hle
    by_contra hcon
    push_neg at hcon
    have hK0 : 0 ≤ ρ ^ K := by positivity
    nlinarith

/-- **General Perron gap (R15.2).** If `ρ > 1` is a simple, strictly dominant real root of a monic integer
polynomial `Q` of degree `n`, then `log₂ ρ ≥ 1/(18 n²)`. -/
theorem perron_gap (Q : ℤ[X]) (hQ : Q.Monic) (ρ : ℝ) (hρ : 1 < ρ) (hroot : aeval (ρ : ℂ) Q = 0)
    (_hsimple : (Q.map (Int.castRingHom ℂ)).rootMultiplicity (ρ : ℂ) = 1)
    (hdom : ∀ z : ℂ, aeval z Q = 0 → z ≠ (ρ : ℂ) → ‖z‖ < ρ) :
    1 / (18 * (Q.natDegree : ℝ) ^ 2) ≤ Real.logb 2 ρ := by
  obtain ⟨K, hK, h2⟩ := two_le_rho_pow Q hQ ρ hρ hroot hdom
  have hn : 1 ≤ Q.natDegree := by
    rcases Nat.eq_zero_or_pos Q.natDegree with h | h
    · exfalso
      rw [Polynomial.Monic.natDegree_eq_zero_iff_eq_one hQ] at h
      rw [h, map_one] at hroot; exact one_ne_zero hroot
    · exact h
  set N := 18 * Q.natDegree ^ 2 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have h2N : (2 : ℝ) ≤ ρ ^ N := h2.trans (pow_le_pow_right₀ hρ.le hK)
  have hlog : 1 ≤ (N : ℝ) * Real.logb 2 ρ := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2N
    rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at this
    exact this
  rw [div_le_iff₀ (by push_cast; positivity)]
  push_cast [hN] at hlog
  linarith

end SpecBounds
