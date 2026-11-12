import Mathlib

/-!
# Lemma `liouville` (writeup §6.5)

A nonzero algebraic integer `ξ` all of whose conjugates have modulus at most `X ≥ 1` satisfies
`|ξ| ≥ X^{1-d}`, `d` its degree: the constant coefficient of its minimal polynomial is a nonzero
integer, and it is `±ξ` times the product of the other `d - 1` conjugates.

We also give the form used in the writeup's applications: if `ξ` is a root of a monic integer
polynomial `g` all of whose complex roots have modulus at most `X`, then `|ξ| ≥ X^{1 - deg g}`.
-/

namespace QuiverMutation

open Polynomial

lemma norm_multiset_prod_le {X : ℝ} (hX : 0 ≤ X) (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ X) :
    ‖s.prod‖ ≤ X ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ, mul_comm (X ^ _)]
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _) hX

/-- The constant coefficient of the minimal polynomial over `ℤ` of a nonzero integral element is
nonzero. -/
lemma minpoly_int_coeff_zero_ne_zero {ξ : ℂ} (hξ : IsIntegral ℤ ξ) (h0 : ξ ≠ 0) :
    (minpoly ℤ ξ).coeff 0 ≠ 0 := by
  intro hc
  obtain ⟨q, hq⟩ := X_dvd_iff.2 hc
  have hmon := minpoly.monic hξ
  have hqmon : q.Monic := monic_X.of_mul_monic_left (by rw [← hq]; exact hmon)
  have hqroot : aeval ξ q = 0 := by
    have := minpoly.aeval ℤ ξ
    rw [hq, map_mul, aeval_X] at this
    exact (mul_eq_zero.1 this).resolve_left h0
  have hdeg := natDegree_le_natDegree (minpoly.min ℤ ξ hqmon hqroot)
  rw [hq, natDegree_X_mul hqmon.ne_zero] at hdeg
  omega

/-- **Lemma `liouville`.** -/
theorem liouville {ξ : ℂ} (hξ : IsIntegral ℤ ξ) (h0 : ξ ≠ 0) {X : ℝ} (hX : 1 ≤ X)
    (hconj : ∀ z ∈ ((minpoly ℤ ξ).map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ X) :
    1 ≤ ‖ξ‖ * X ^ ((minpoly ℤ ξ).natDegree - 1) := by
  set f := minpoly ℤ ξ
  set fC := f.map (algebraMap ℤ ℂ)
  have hmon : fC.Monic := (minpoly.monic hξ).map _
  have hspl : fC.Splits := IsAlgClosed.splits fC
  have hdeg : fC.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) _
  have hcoeff := hspl.coeff_zero_eq_prod_roots_of_monic hmon
  have hc0 : fC.coeff 0 = ((f.coeff 0 : ℤ) : ℂ) := by simp [fC, coeff_map]
  have hnorm1 : 1 ≤ ‖fC.roots.prod‖ := by
    have h1 : ‖fC.coeff 0‖ = ‖fC.roots.prod‖ := by rw [hcoeff, norm_mul, norm_pow]; simp
    rw [← h1, hc0, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (minpoly_int_coeff_zero_ne_zero hξ h0)
  have hmem : ξ ∈ fC.roots := by
    rw [mem_roots hmon.ne_zero, IsRoot, eval_map_algebraMap]
    exact minpoly.aeval ℤ ξ
  have hprod := Multiset.prod_erase hmem
  have hcard : Multiset.card (fC.roots.erase ξ) = f.natDegree - 1 := by
    rw [Multiset.card_erase_of_mem hmem, IsAlgClosed.card_roots_eq_natDegree, hdeg,
      Nat.pred_eq_sub_one]
  have hle := norm_multiset_prod_le (by linarith) (fC.roots.erase ξ)
    (fun z hz => hconj z (Multiset.mem_of_mem_erase hz))
  rw [hcard] at hle
  calc (1 : ℝ) ≤ ‖fC.roots.prod‖ := hnorm1
    _ = ‖ξ‖ * ‖(fC.roots.erase ξ).prod‖ := by rw [← hprod, norm_mul]
    _ ≤ ‖ξ‖ * X ^ (f.natDegree - 1) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- **Lemma `liouville`, applied form**: if `ξ ≠ 0` is a root of a monic integer polynomial `g`
whose complex roots all have modulus at most `X ≥ 1`, then `|ξ| X^{deg g - 1} ≥ 1`. -/
theorem liouville_of_root {ξ : ℂ} (h0 : ξ ≠ 0) {g : ℤ[X]} (hg : g.Monic) (hroot : aeval ξ g = 0)
    {X : ℝ} (hX : 1 ≤ X) (hroots : ∀ z ∈ (g.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ X) :
    1 ≤ ‖ξ‖ * X ^ (g.natDegree - 1) := by
  have hξ : IsIntegral ℤ ξ := ⟨g, hg, by rwa [← aeval_def]⟩
  have hdvd : minpoly ℤ ξ ∣ g := minpoly.isIntegrallyClosed_dvd hξ hroot
  have hdvdC : (minpoly ℤ ξ).map (algebraMap ℤ ℂ) ∣ g.map (algebraMap ℤ ℂ) := map_dvd _ hdvd
  have hle : ((minpoly ℤ ξ).map (algebraMap ℤ ℂ)).roots ≤ (g.map (algebraMap ℤ ℂ)).roots :=
    roots.le_of_dvd ((hg.map _).ne_zero) hdvdC
  have h1 := liouville hξ h0 hX fun z hz => hroots z (Multiset.mem_of_le hle hz)
  have hdeg : (minpoly ℤ ξ).natDegree ≤ g.natDegree :=
    natDegree_le_of_dvd hdvd hg.ne_zero
  calc (1 : ℝ) ≤ ‖ξ‖ * X ^ ((minpoly ℤ ξ).natDegree - 1) := h1
    _ ≤ ‖ξ‖ * X ^ (g.natDegree - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) (norm_nonneg _)

end QuiverMutation
