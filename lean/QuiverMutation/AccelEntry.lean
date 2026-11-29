import QuiverMutation.AccelLoopProof

/-!
# The entry cap at the good run (writeup Lemma `caps`(a), the entry part)

Let the simple roots `w₀ e_i` of the chamber of `φ` have heights `≥ h > 0`, and let the standard basis have
heights `|φ(e_a)| ≤ H'`.
* `coord_le`: the coordinates of `±e_a` in the chamber basis are at most `H'/h`. So `N = w₀⁻¹` has entries
  `≤ H'/h`.
* `w0_entry_le`: `w₀ = ±adj N` has entries `≤ n!·max(1, H'/h)ⁿ`.
* `entry_bound`: every positive root of height `≤ H₀` has entries `≤ (H₀/h)·n·n!·max(1, H'/h)ⁿ`.
* `divOK_of_entry`: if all valid states with heights `≤ H₀` have entries `≤ E`, the Euclidean quotients of
  positive pairs lie in `[0, 2E+1]`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n}

/-- A nonnegative combination of the simple roots `w₀ e_k` has height at least `h` times its coefficient sum. -/
lemma sum_le_of_simple {h : ℝ} (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {v : Vec n}
    (hv : ∀ i, 0 ≤ v i) : h * ∑ i, (v i : ℝ) ≤ ev φ (w0 *ᵥ v) := by
  rw [mulVec_eq_sum_simple, ev_sum_smul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm h]
  exact mul_le_mul_of_nonneg_left (hsimple i) (by exact_mod_cast hv i)

lemma coord_abs_le {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {v : Vec n}
    (hv : ∀ i, 0 ≤ v i) (i : Fin n) : (v i : ℝ) ≤ ev φ (w0 *ᵥ v) / h := by
  rw [le_div_iff₀ hh]
  have h1 := sum_le_of_simple hsimple hv
  have h2 : (v i : ℝ) ≤ ∑ j, (v j : ℝ) :=
    Finset.single_le_sum (f := fun j => (v j : ℝ)) (fun j _ => by simp only; exact_mod_cast hv j)
      (Finset.mem_univ i)
  nlinarith

variable (hB : IsSkew B) (hgen : Generic B φ) (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)
include hB hgen hP

/-- **The inverse of the chamber basis has small entries.** -/
lemma coord_le {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (simple a)| ≤ H') {N : Mat n} (hN : N * w0 = 1) (i a : Fin n) :
    |(N i a : ℝ)| ≤ H' / h := by
  have hSc := isCartanLike_cartan hB
  have hr := IsRealRoot.simple (S := cartan B) a
  have hne := hgen _ hr
  obtain ⟨v, hv, hNv, hev⟩ : ∃ v : Vec n, (∀ i, 0 ≤ v i) ∧
      (N *ᵥ simple a = v ∨ N *ᵥ simple a = -v) ∧ ev φ (w0 *ᵥ v) = |ev φ (simple a)| := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmem : -simple a ∈ PosSys B φ := ⟨hr.neg hSc, by rw [ev_neg]; linarith⟩
      rw [hP] at hmem
      obtain ⟨v, ⟨-, hv⟩, hveq⟩ := hmem
      refine ⟨v, hv, Or.inr ?_, ?_⟩
      · rw [show simple a = -(w0 *ᵥ v) by rw [← hveq, neg_neg], mulVec_neg, mulVec_mulVec, hN,
          one_mulVec]
      · rw [← hveq, ev_neg, abs_of_neg hneg]
    · have hmem : simple a ∈ PosSys B φ := ⟨hr, hpos⟩
      rw [hP] at hmem
      obtain ⟨v, ⟨-, hv⟩, hveq⟩ := hmem
      refine ⟨v, hv, Or.inl ?_, ?_⟩
      · rw [hveq, mulVec_mulVec, hN, one_mulVec]
      · rw [← hveq, abs_of_pos hpos]
  have hNa : N i a = (N *ᵥ simple a) i := by simp [mulVec, dotProduct, simple, Pi.single_apply]
  have hvi : (0 : ℝ) ≤ v i := by exact_mod_cast hv i
  have habs : |(N i a : ℝ)| = v i := by
    rcases hNv with h1 | h1
    · rw [hNa, h1, abs_of_nonneg hvi]
    · rw [hNa, h1, Pi.neg_apply, Int.cast_neg, abs_neg, abs_of_nonneg hvi]
  rw [habs]
  have := coord_abs_le hh hsimple hv i
  rw [hev] at this
  calc (v i : ℝ) ≤ |ev φ (simple a)| / h := this
    _ ≤ H' / h := div_le_div_of_nonneg_right (hH' a) hh.le

include hw0 in
/-- **The chamber basis has entries `≤ n!·max(1, H'/h)ⁿ`** (`w₀ = ±adj(w₀⁻¹)`). -/
lemma w0_entry_le {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (simple a)| ≤ H') (i j : Fin n) :
    |(w0 i j : ℝ)| ≤ n.factorial * (max 1 (H' / h)) ^ n := by
  obtain ⟨N, -, hNw, hwN⟩ := hw0.exists_inv (isCartanLike_cartan hB)
  have hc : (1 : ℝ) ≤ max 1 (H' / h) := le_max_left _ _
  -- `adj N = det N • w₀` and `det N = ±1`
  have hadj : N.adjugate = N.det • w0 := by
    have h1 : N * N.adjugate = N.det • (1 : Mat n) := Matrix.mul_adjugate N
    calc N.adjugate = (w0 * N) * N.adjugate := by rw [hwN, Matrix.one_mul]
      _ = w0 * (N.det • (1 : Mat n)) := by rw [Matrix.mul_assoc, h1]
      _ = N.det • w0 := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet : N.det * w0.det = 1 := by rw [← Matrix.det_mul, hNw, Matrix.det_one]
  have hdetabs : |N.det| = 1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hdet) with h | h <;> simp [h]
  have hw : (w0 i j : ℝ) = (N.det : ℝ) * (N.adjugate i j : ℝ) := by
    have : N.det * N.adjugate i j = w0 i j := by
      rw [hadj, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hdet) with h | h <;> simp [h]
    rw [← this]; push_cast; ring
  rw [hw, abs_mul, show |(N.det : ℝ)| = 1 by exact_mod_cast hdetabs, one_mul]
  -- the adjugate bound, through the complex matrix
  set NC : Matrix (Fin n) (Fin n) ℂ := N.map (Int.castRingHom ℂ)
  have hNC : ∀ a b, ‖NC a b‖ ≤ max 1 (H' / h) := fun a b => by
    simp only [NC, Matrix.map_apply, eq_intCast, Complex.norm_intCast]
    exact (coord_le hB hgen hP hh hsimple hH' hNw a b).trans (le_max_right _ _)
  have hb := norm_adjugate_le hc hNC i j
  have hmap : NC.adjugate i j = ((N.adjugate i j : ℤ) : ℂ) := by
    have := RingHom.map_adjugate (Int.castRingHom ℂ) N
    have h2 := congrFun (congrFun this i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at h2
    rw [← h2]
  rw [hmap, Complex.norm_intCast] at hb
  exact hb

include hw0 in
/-- **The entry cap**: every positive root of height `≤ H₀` has entries `≤ (H₀/h)·n!·max(1, H'/h)ⁿ`. -/
theorem entry_bound {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (simple a)| ≤ H') {H0 : ℝ} {β : Vec n} (hβ : β ∈ PosSys B φ)
    (hβH : ev φ β ≤ H0) (i : Fin n) :
    |(β i : ℝ)| ≤ H0 / h * (n.factorial * (max 1 (H' / h)) ^ n) := by
  have hβ' := hβ
  rw [hP] at hβ'
  obtain ⟨v, ⟨-, hv⟩, rfl⟩ := hβ'
  set W := (n.factorial : ℝ) * (max 1 (H' / h)) ^ n
  have hW0 : 0 ≤ W := by positivity
  have hsum := sum_le_of_simple hsimple hv
  have hsum' : ∑ k, (v k : ℝ) ≤ H0 / h := by
    rw [le_div_iff₀ hh]; linarith
  have hexp : ((w0 *ᵥ v) i : ℝ) = ∑ k, (w0 i k : ℝ) * v k := by
    simp [mulVec, dotProduct]
  rw [hexp]
  calc |∑ k, (w0 i k : ℝ) * v k| ≤ ∑ k, |(w0 i k : ℝ)| * v k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ v k by exact_mod_cast hv k)]
    _ ≤ ∑ k, W * v k := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (w0_entry_le hB hgen hw0 hP hh hsimple hH' i k) (by exact_mod_cast hv k)
    _ = W * ∑ k, (v k : ℝ) := by rw [Finset.mul_sum]
    _ ≤ W * (H0 / h) := mul_le_mul_of_nonneg_left hsum' hW0
    _ = H0 / h * W := by ring

/-! ### The Euclidean quotients -/

omit hP in
/-- In the Euclidean branch, `x − k(y − x)` is a positive root of height `≤ φ(x)`. -/
lemma euclid_root (Γ : St B φ) {i j : Fin n} (hpp : PosPair B φ Γ.1 i j)
    (hd : bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 ∧ ev φ (Γ.1 j) < 2 * ev φ (Γ.1 i)) :
    (Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i)) ∈ PosSys B φ ∧
      ev φ (Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i)) ≤ ev φ (Γ.1 i) ∧
      0 ≤ divK φ (Γ.1 i) (Γ.1 j) := by
  obtain ⟨hij, hα, hlt⟩ := hpp
  set x := Γ.1 i
  set y := Γ.1 j
  have hx0 := (Γ.2.pos i).2
  set k := divK φ x y with hkdef
  set δ := ev φ y - ev φ x with hδ
  have hδ0 : 0 < δ := by simp only [hδ]; linarith
  have hevd : ev φ (y - x) = δ := by simp only [hδ, sub_eq_add_neg, ev_add, ev_neg]
  have hfl : (k : ℝ) ≤ ev φ x / δ := by rw [hkdef]; unfold divK; rw [hevd]; exact Int.floor_le _
  have hA : (k : ℝ) * δ ≤ ev φ x := by rw [le_div_iff₀ hδ0] at hfl; linarith
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by
      rw [hkdef]; unfold divK; rw [hevd]; exact_mod_cast Int.floor_nonneg.2 (div_pos hx0 hδ0).le
    exact_mod_cast this
  set f := chain (bil (cartan B) y x) y x
  have hpr := chain_props hB (Γ.2.pos i).1 (Γ.2.pos j).1
  have hf2 : ∀ m : ℕ, f m = y + (m : ℤ) • (x - y) := by
    intro m; simp only [f]; rw [hd.1]; exact chain_two m
  have hβ1 : x - k • (y - x) = f (k.toNat + 1) := by
    rw [hf2]; push_cast; rw [Int.toNat_of_nonneg hk0]; ext l; simp; ring
  have hev1 : ev φ (x - k • (y - x)) = ev φ x - k * δ := by
    simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul, ← hevd]
  have hr1 : IsRealRoot (cartan B) (x - k • (y - x)) := by rw [hβ1]; exact (hpr _).1
  have hp1 : 0 < ev φ (x - k • (y - x)) := by
    have h0 := hgen _ hr1
    exact lt_of_le_of_ne (by rw [hev1]; linarith) (Ne.symm h0)
  refine ⟨⟨hr1, hp1⟩, ?_, hk0⟩
  have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  rw [hev1]; nlinarith [mul_nonneg hkR hδ0.le]

/-- **The quotients are in range** once all positive roots of height `≤ H₀` have entries `≤ E`. -/
lemma divOK_of_entries {H0 : ℝ} {E : ℕ}
    (hent : ∀ v ∈ PosSys B φ, ev φ v ≤ H0 → ∀ l, |v l| ≤ (E : ℤ)) (Γ : St B φ)
    (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) : DivOK B φ E Γ.1 := by
  intro i j hpp hd
  obtain ⟨hmem, hle, hk0⟩ := euclid_root hB hgen Γ hpp hd
  refine ⟨hk0, ?_⟩
  set k := divK φ (Γ.1 i) (Γ.1 j)
  have hij := hpp.1
  have hne : Γ.1 j - Γ.1 i ≠ 0 := fun h => ne_of_unimod Γ.2.unimod hij (sub_eq_zero.1 h).symm
  obtain ⟨l, hl⟩ : ∃ l, (Γ.1 j - Γ.1 i) l ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have h1 := hent _ hmem (hle.trans (hH i)) l
  have h2 := hent _ (Γ.2.pos i) (hH i) l
  have hkl : |k * (Γ.1 j - Γ.1 i) l| ≤ 2 * E := by
    have : k * (Γ.1 j - Γ.1 i) l = Γ.1 i l - (Γ.1 i - k • (Γ.1 j - Γ.1 i)) l := by simp
    rw [this]
    calc |Γ.1 i l - (Γ.1 i - k • (Γ.1 j - Γ.1 i)) l|
        ≤ |Γ.1 i l| + |(Γ.1 i - k • (Γ.1 j - Γ.1 i)) l| := abs_sub _ _
      _ ≤ E + E := add_le_add h2 h1
      _ = 2 * E := by ring
  have hl1 : 1 ≤ |(Γ.1 j - Γ.1 i) l| := Int.one_le_abs hl
  rw [abs_mul, abs_of_nonneg hk0] at hkl
  nlinarith

include hw0 in
/-- **The caps hold at the good run**: for `E ≥ (H₀/h)·n!·max(1, H'/h)ⁿ`, every valid state with heights
`≤ H₀` passes the entry check and has its Euclidean quotients in range (the hypothesis `hcap` of
`accel_impl`). -/
theorem hcap_of {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (simple a)| ≤ H') {H0 : ℝ} (E : ℕ)
    (hE : H0 / h * (n.factorial * (max 1 (H' / h)) ^ n) ≤ E) :
    ∀ Γ : St B φ, (∀ i, ev φ (Γ.1 i) ≤ H0) → capOK E Γ.1 = true ∧ DivOK B φ E Γ.1 := by
  have hent : ∀ v ∈ PosSys B φ, ev φ v ≤ H0 → ∀ l, |v l| ≤ (E : ℤ) := by
    intro v hv hvH l
    have := (entry_bound hB hgen hw0 hP hh hsimple hH' hv hvH l).trans hE
    exact_mod_cast this
  intro Γ hH
  refine ⟨?_, divOK_of_entries hB hgen hP hent Γ hH⟩
  unfold capOK
  exact decide_eq_true fun i j => hent _ (Γ.2.pos i) (hH i) j

end Accel

end QuiverMutation
