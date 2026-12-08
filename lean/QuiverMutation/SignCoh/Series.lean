import QuiverMutation.SignCoh.Basic

/-!
# Coefficientwise convergent series of operators

* `EqUpTo N F G`: `F` and `G` agree in total degree `≤ N`; `eq_of_eqUpTo`.
* `IsCont T` (does not lower the total degree), `IsRaise T` (raises it by `≥ 1`).
* `trunc N F`, and `eq_of_monomial`: continuous linear maps agreeing on monomials are equal.
* `dsum X`: the sum of a sequence with `X k` of degree `≥ k`.
* `opExp D` (`D` raising): `Σ_k D^k / k!`; `opExp_bilin`: if `D₃ β(F,G) = β(D₁F,G) + β(F,D₂G)` for a
  degree-additive bilinear `β`, then `exp D₃ β(F,G) = β(exp D₁ F, exp D₂ G)`.
* `nInv T` (`1 − T` raising): the Neumann inverse.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-! ### Agreement up to a degree -/

/-- `F` and `G` agree in total degree `≤ N`. -/
def EqUpTo (N : ℕ) (F G : PS n) : Prop := ∀ a, tdeg a ≤ N → coeff a F = coeff a G

namespace EqUpTo

variable {N : ℕ} {F G H F' G' : PS n}

lemma refl (F : PS n) : EqUpTo N F F := fun _ _ => rfl

lemma symm (h : EqUpTo N F G) : EqUpTo N G F := fun a ha => (h a ha).symm

lemma trans (h : EqUpTo N F G) (h' : EqUpTo N G H) : EqUpTo N F H := fun a ha => (h a ha).trans (h' a ha)

lemma iff_degGe : EqUpTo N F G ↔ DegGe tdeg (N + 1) (F - G) := by
  constructor
  · intro h a ha
    by_contra hlt
    exact ha (by rw [map_sub, h a (by omega), sub_self])
  · intro h a ha
    by_contra hne
    have := h a (by rw [map_sub]; exact sub_ne_zero.2 hne)
    omega

lemma of_degGe (h : DegGe tdeg (N + 1) (F - G)) : EqUpTo N F G := iff_degGe.2 h

lemma degGe (h : EqUpTo N F G) : DegGe tdeg (N + 1) (F - G) := iff_degGe.1 h

lemma add (h : EqUpTo N F F') (h' : EqUpTo N G G') : EqUpTo N (F + G) (F' + G') := fun a ha => by
  simp [h a ha, h' a ha]

lemma sub (h : EqUpTo N F F') (h' : EqUpTo N G G') : EqUpTo N (F - G) (F' - G') := fun a ha => by
  simp [h a ha, h' a ha]

lemma smul (c : ℚ) (h : EqUpTo N F F') : EqUpTo N (c • F) (c • F') := fun a ha => by
  simp [h a ha]

lemma mul (h : EqUpTo N F F') (h' : EqUpTo N G G') : EqUpTo N (F * G) (F' * G') := by
  apply of_degGe
  have e : F * G - F' * G' = (F - F') * G + F' * (G - G') := by ring
  rw [e]
  have t1 : DegGe tdeg (N + 1) ((F - F') * G) := by simpa using h.degGe.mul (DegGe.of_zero G)
  have t2 : DegGe tdeg (N + 1) (F' * (G - G')) := by simpa using (DegGe.of_zero F').mul h'.degGe
  exact t1.add t2

lemma sum {ι : Type*} (s : Finset ι) {f g : ι → PS n} (h : ∀ i ∈ s, EqUpTo N (f i) (g i)) :
    EqUpTo N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun a ha => by
  simp only [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi a ha

lemma zero_of_degGe (h : DegGe tdeg (N + 1) F) : EqUpTo N F 0 := of_degGe (by simpa using h)

end EqUpTo

lemma eq_of_eqUpTo {F G : PS n} (h : ∀ N, EqUpTo N F G) : F = G :=
  ext fun a => h (tdeg a) a le_rfl

/-- Two sums over nested index sets agree up to degree `N` if the extra terms have degree `> N`. -/
lemma eqUpTo_sum_subset {ι : Type*} {N : ℕ} {s t : Finset ι} (hst : s ⊆ t) (f : ι → PS n)
    (h : ∀ i ∈ t, i ∉ s → DegGe tdeg (N + 1) (f i)) : EqUpTo N (∑ i ∈ s, f i) (∑ i ∈ t, f i) := by
  classical
  rw [← Finset.sum_sdiff hst, add_comm]
  have h0 : EqUpTo N (∑ i ∈ t \ s, f i) 0 :=
    EqUpTo.zero_of_degGe (DegGe.sum _ _ fun i hi => h i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2)
  simpa using (EqUpTo.refl (∑ i ∈ s, f i)).add h0.symm

/-! ### Continuous and raising operators -/

/-- `T` does not lower the total degree. -/
def IsCont (T : PS n →ₗ[ℚ] PS n) : Prop := ∀ d F, DegGe tdeg d F → DegGe tdeg d (T F)

/-- `T` raises the total degree by at least one. -/
def IsRaise (T : PS n →ₗ[ℚ] PS n) : Prop := ∀ d F, DegGe tdeg d F → DegGe tdeg (d + 1) (T F)

lemma IsRaise.isCont {T : PS n →ₗ[ℚ] PS n} (h : IsRaise T) : IsCont T := fun d F hF =>
  (h d F hF).mono (Nat.le_succ d)

lemma IsCont.eqUpTo {T : PS n →ₗ[ℚ] PS n} (hT : IsCont T) {N : ℕ} {F G : PS n} (h : EqUpTo N F G) :
    EqUpTo N (T F) (T G) := EqUpTo.of_degGe (by rw [← map_sub]; exact hT _ _ h.degGe)

lemma isCont_id : IsCont (LinearMap.id : PS n →ₗ[ℚ] PS n) := fun _ _ h => h

lemma IsCont.comp {S T : PS n →ₗ[ℚ] PS n} (hS : IsCont S) (hT : IsCont T) : IsCont (S ∘ₗ T) :=
  fun d F hF => hS d _ (hT d F hF)

lemma IsRaise.pow {D : PS n →ₗ[ℚ] PS n} (hD : IsRaise D) (k : ℕ) :
    ∀ d F, DegGe tdeg d F → DegGe tdeg (d + k) ((D ^ k) F) := by
  induction k with
  | zero => intro d F hF; simpa using hF
  | succ k ih =>
    intro d F hF
    rw [pow_succ', Module.End.mul_apply, ← add_assoc]
    exact hD _ _ (ih d F hF)

lemma IsRaise.pow_degGe {D : PS n →ₗ[ℚ] PS n} (hD : IsRaise D) (k : ℕ) (F : PS n) :
    DegGe tdeg k ((D ^ k) F) := by simpa using hD.pow k 0 F (DegGe.of_zero F)

/-! ### Truncation and monomials -/

/-- The exponents of total degree `≤ N`. -/
noncomputable def lowExps (n N : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := Fin n) N).toFinset

lemma mem_lowExps {N : ℕ} {a : Fin n →₀ ℕ} : a ∈ lowExps n N ↔ tdeg a ≤ N := by
  simp [lowExps]

/-- The truncation of `F` to total degree `≤ N`. -/
noncomputable def trunc (N : ℕ) (F : PS n) : PS n := ∑ a ∈ lowExps n N, monomial a (coeff a F)

lemma trunc_eqUpTo (N : ℕ) (F : PS n) : EqUpTo N (trunc N F) F := fun b hb => by
  classical
  simp only [trunc, map_sum, coeff_monomial]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [Ne.symm hab]
  · intro hb'; exact absurd (mem_lowExps.2 hb) hb'

/-- Continuous linear maps agreeing on monomials are equal. -/
theorem eq_of_monomial {T T' : PS n →ₗ[ℚ] PS n} (hT : IsCont T) (hT' : IsCont T')
    (h : ∀ a, T (monomial a 1) = T' (monomial a 1)) : T = T' := by
  ext1 F
  refine eq_of_eqUpTo fun N => ?_
  have e : ∀ S : PS n →ₗ[ℚ] PS n, S (trunc N F) = ∑ a ∈ lowExps n N, coeff a F • S (monomial a 1) := by
    intro S
    simp only [trunc, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, ← map_smul]; congr 1
    ext b; classical simp [coeff_monomial]
  have h1 := hT.eqUpTo (trunc_eqUpTo N F)
  have h2 := hT'.eqUpTo (trunc_eqUpTo N F)
  rw [e T] at h1; rw [e T'] at h2
  simp only [h] at h1
  exact h1.symm.trans h2

/-! ### Sums of degree-increasing sequences -/

/-- `Σ_k X k`, coefficientwise; meaningful when `X k` has degree `≥ k`. -/
noncomputable def dsum (X : ℕ → PS n) : PS n := fun c => ∑ k ∈ range (tdeg c + 1), coeff c (X k)

lemma coeff_dsum (X : ℕ → PS n) (c : Fin n →₀ ℕ) :
    coeff c (dsum X) = ∑ k ∈ range (tdeg c + 1), coeff c (X k) := rfl

lemma dsum_eqUpTo {X : ℕ → PS n} (hX : ∀ k, DegGe tdeg k (X k)) (N : ℕ) :
    EqUpTo N (dsum X) (∑ k ∈ range (N + 1), X k) := fun a ha => by
  rw [coeff_dsum, map_sum]
  refine Finset.sum_subset (range_subset_range.2 (by omega)) fun k hk hk' => ?_
  by_contra hne
  have := hX k a hne
  simp only [mem_range] at hk'
  omega

lemma dsum_add (X Y : ℕ → PS n) : dsum (X + Y) = dsum X + dsum Y := by
  ext c; simp [coeff_dsum, sum_add_distrib]

lemma dsum_smul (r : ℚ) (X : ℕ → PS n) : dsum (r • X) = r • dsum X := by
  ext c; simp [coeff_dsum, mul_sum]

lemma DegGe.dsum {d : ℕ} {X : ℕ → PS n} (hX : ∀ k, DegGe tdeg d (X k)) : DegGe tdeg d (dsum X) :=
  fun a ha => by
    rw [coeff_dsum] at ha
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    exact hX k a hk

/-! ### The exponential of a raising operator -/

/-- `exp D = Σ_k D^k / k!` (coefficientwise; `D` raising). -/
noncomputable def opExp (D : PS n →ₗ[ℚ] PS n) : PS n →ₗ[ℚ] PS n where
  toFun F := dsum fun k => ((k.factorial : ℚ)⁻¹) • (D ^ k) F
  map_add' F G := by
    rw [← dsum_add]; congr 1; ext1 k; simp [smul_add]
  map_smul' r F := by
    rw [RingHom.id_apply, ← dsum_smul]; congr 1; ext1 k
    simp [smul_comm r]

lemma opExp_apply (D : PS n →ₗ[ℚ] PS n) (F : PS n) :
    opExp D F = dsum fun k => ((k.factorial : ℚ)⁻¹) • (D ^ k) F := rfl

/-- The partial sums of `exp D`. -/
noncomputable def expPart (D : PS n →ₗ[ℚ] PS n) (N : ℕ) (F : PS n) : PS n :=
  ∑ k ∈ range (N + 1), ((k.factorial : ℚ)⁻¹) • (D ^ k) F

lemma opExp_eqUpTo {D : PS n →ₗ[ℚ] PS n} (hD : IsRaise D) (N : ℕ) (F : PS n) :
    EqUpTo N (opExp D F) (expPart D N F) :=
  dsum_eqUpTo (fun k => (hD.pow_degGe k F).smul _) N

lemma opExp_isCont {D : PS n →ₗ[ℚ] PS n} (hD : IsRaise D) : IsCont (opExp D) := fun d F hF =>
  DegGe.dsum fun k => ((hD.pow k d F hF).mono (Nat.le_add_right d k)).smul _

/-- `exp D − 1` raises the degree. -/
lemma opExp_sub_isRaise {D : PS n →ₗ[ℚ] PS n} (hD : IsRaise D) : IsRaise (opExp D - 1) := by
  intro d F hF
  have e : (opExp D - 1) F = dsum fun k => if k = 0 then 0 else ((k.factorial : ℚ)⁻¹) • (D ^ k) F := by
    ext c
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, opExp_apply, coeff_dsum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  rw [e]
  refine DegGe.dsum fun k => ?_
  split_ifs with hk
  · exact DegGe.zero
  · exact ((hD.pow k d F hF).mono (by omega)).smul _

/-- Generalized Leibniz rule. -/
lemma pow_bilin (β : PS n →ₗ[ℚ] PS n →ₗ[ℚ] PS n) {D1 D2 D3 : PS n →ₗ[ℚ] PS n}
    (hL : ∀ F G, D3 (β F G) = β (D1 F) G + β F (D2 G)) (k : ℕ) (F G : PS n) :
    (D3 ^ k) (β F G) = ∑ ij ∈ antidiagonal k, k.choose ij.1 • β ((D1 ^ ij.1) F) ((D2 ^ ij.2) G) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => β ((D1 ^ i) F) ((D2 ^ j) G)) k, pow_succ', Module.End.mul_apply, ih, map_sum]
    simp only [map_nsmul, hL, smul_add, sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [pow_succ', Module.End.mul_apply]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [pow_succ', Module.End.mul_apply, Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

/-- **Exponential of a twisted derivation of a bilinear map.** -/
theorem opExp_bilin (β : PS n →ₗ[ℚ] PS n →ₗ[ℚ] PS n)
    (hβ : ∀ d e F G, DegGe tdeg d F → DegGe tdeg e G → DegGe tdeg (d + e) (β F G))
    {D1 D2 D3 : PS n →ₗ[ℚ] PS n} (h1 : IsRaise D1) (h2 : IsRaise D2) (h3 : IsRaise D3)
    (hL : ∀ F G, D3 (β F G) = β (D1 F) G + β F (D2 G)) (F G : PS n) :
    opExp D3 (β F G) = β (opExp D1 F) (opExp D2 G) := by
  refine eq_of_eqUpTo fun N => ?_
  -- `β` respects agreement up to `N` in each argument
  have hβ1 : ∀ {F F' G : PS n}, EqUpTo N F F' → EqUpTo N (β F G) (β F' G) := fun {F F' G} h =>
    EqUpTo.of_degGe (by
      rw [← LinearMap.sub_apply, ← map_sub]
      simpa using hβ _ 0 _ G h.degGe (DegGe.of_zero G))
  have hβ2 : ∀ {F G G' : PS n}, EqUpTo N G G' → EqUpTo N (β F G) (β F G') := fun {F G G'} h =>
    EqUpTo.of_degGe (by rw [← map_sub]; simpa using hβ 0 _ F _ (DegGe.of_zero F) h.degGe)
  set f : ℕ → ℕ → PS n := fun i j =>
    (((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹)) • β ((D1 ^ i) F) ((D2 ^ j) G) with hf
  have hfdeg : ∀ i j, DegGe tdeg (i + j) (f i j) := fun i j =>
    (hβ i j _ _ (h1.pow_degGe i F) (h2.pow_degGe j G)).smul _
  -- left side
  have hl : EqUpTo N (opExp D3 (β F G)) (∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1 - i), f i j) := by
    refine (opExp_eqUpTo h3 N _).trans ?_
    rw [expPart, ← Finset.sum_range_diag_flip]
    refine EqUpTo.sum _ fun k hk => ?_
    rw [pow_bilin β hL, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine EqUpTo.sum _ fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hf]
    simp only []
    rw [Nat.choose_eq_factorial_div_factorial hik]
    have hfac := Nat.factorial_mul_factorial_dvd_factorial hik
    rw [Nat.cast_div hfac (by positivity)]
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    have : (i.factorial : ℚ) ≠ 0 := by positivity
    have : ((k - i).factorial : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_mul]
    field_simp
    exact EqUpTo.refl _
  -- right side
  have hr : EqUpTo N (β (opExp D1 F) (opExp D2 G))
      (∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), f i j) := by
    refine (hβ1 (opExp_eqUpTo h1 N F)).trans ((hβ2 (opExp_eqUpTo h2 N G)).trans ?_)
    rw [show β (expPart D1 N F) (expPart D2 N G) = ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), f i j by
      simp only [expPart, map_sum, LinearMap.coeFn_sum, Finset.sum_apply, map_smul,
        LinearMap.smul_apply, Finset.smul_sum, smul_smul, hf]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]]
    exact EqUpTo.refl _
  refine hl.trans (EqUpTo.trans ?_ hr.symm)
  refine EqUpTo.sum _ fun i hi => eqUpTo_sum_subset (range_subset_range.2 (by omega)) _ ?_
  intro j _ hj
  simp only [mem_range, not_lt] at hj hi
  exact (hfdeg i j).mono (by omega)

/-! ### Neumann inverse -/

/-- The inverse of `T` when `1 − T` raises the degree: `Σ_k (1 − T)^k`. -/
noncomputable def nInv (T : PS n →ₗ[ℚ] PS n) : PS n →ₗ[ℚ] PS n where
  toFun F := dsum fun k => ((1 - T) ^ k) F
  map_add' F G := by rw [← dsum_add]; congr 1; ext1 k; simp
  map_smul' r F := by rw [RingHom.id_apply, ← dsum_smul]; congr 1; ext1 k; simp

lemma nInv_eqUpTo {T : PS n →ₗ[ℚ] PS n} (hT : IsRaise (1 - T)) (N : ℕ) (F : PS n) :
    EqUpTo N (nInv T F) (∑ k ∈ range (N + 1), ((1 - T) ^ k) F) :=
  dsum_eqUpTo (fun k => hT.pow_degGe k F) N

lemma isCont_of_isRaise_one_sub {T : PS n →ₗ[ℚ] PS n} (hT : IsRaise (1 - T)) : IsCont T := by
  intro d F hF
  have : T F = F - (1 - T) F := by simp
  rw [this]; exact hF.sub ((hT d F hF).mono (Nat.le_succ d))

lemma geom_telescope (N0 : PS n →ₗ[ℚ] PS n) (N : ℕ) (F : PS n) :
    (1 - N0) (∑ k ∈ range (N + 1), (N0 ^ k) F) = F - (N0 ^ (N + 1)) F := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih, LinearMap.sub_apply, Module.End.one_apply,
      ← Module.End.mul_apply, ← pow_succ']
    abel

lemma nInv_right {T : PS n →ₗ[ℚ] PS n} (hT : IsRaise (1 - T)) : T * nInv T = 1 := by
  ext1 F
  refine eq_of_eqUpTo fun N => ?_
  have hc := isCont_of_isRaise_one_sub hT
  refine (hc.eqUpTo (nInv_eqUpTo hT N F)).trans ?_
  have := geom_telescope (1 - T) N F
  simp only [sub_sub_cancel] at this
  rw [Module.End.one_apply, this]
  exact EqUpTo.of_degGe (by simpa using (hT.pow_degGe (N + 1) F).neg)

lemma nInv_left {T : PS n →ₗ[ℚ] PS n} (hT : IsRaise (1 - T)) : nInv T * T = 1 := by
  ext1 F
  refine eq_of_eqUpTo fun N => ?_
  refine (nInv_eqUpTo hT N (T F)).trans ?_
  have e : ∑ k ∈ range (N + 1), ((1 - T) ^ k) (T F) = (1 - (1 - T)) (∑ k ∈ range (N + 1), ((1 - T) ^ k) F) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_sub_cancel, ← Module.End.mul_apply, ← Module.End.mul_apply, (Commute.pow_left (by
      simp [Commute, SemiconjBy, sub_mul, mul_sub]) k).eq]
  rw [e, geom_telescope, Module.End.one_apply]
  exact EqUpTo.of_degGe (by simpa using (hT.pow_degGe (N + 1) F).neg)

end QuiverMutation.SignCoh
