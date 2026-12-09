import QuiverMutation.SkewP.UnitSourceS
import QuiverMutation.UnitRestrict

/-!
# Restriction to a vertex set, skew-symmetrizable (SKEWP, M3)

Symmetrizable version of `UnitRestrict.lean` (the generic `restrictM`, `restrictM_mutate`, `restrictM_cycle` are
reused). `restrictCS d S I` has `2 d_i` on the diagonal outside `I`. `cartan_restrict_pdS`: if `B` is acyclic on `I`
and the admissible companion `S` is positive definite on vectors supported in `I`, then `symz d (restrictM B I)` is
positive definite (both it and `restrictCS d S I` are admissible companions of `restrictM B I`, hence
sign-conjugate by `admissible_uniqueS`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ}

/-- `S` restricted to `I`, with `2 d_i` on the diagonal outside `I`. -/
def restrictCS (d : Fin n → ℤ) (S : Mat n) (I : Finset (Fin n)) : Mat n :=
  fun i j => if i ∈ I ∧ j ∈ I then S i j else if i = j then 2 * d i else 0

lemma restrictM_symz {B : Mat n} (hB : IsSymz d B) (I : Finset (Fin n)) : IsSymz d (restrictM B I) := by
  refine ⟨hB.pos, fun i j => ?_⟩
  unfold restrictM
  by_cases h : i ∈ I ∧ j ∈ I
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hB.2]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩), mul_zero, mul_zero, neg_zero]

lemma restrictCS_symm {S : Mat n} (hsym : ∀ i j, S i j = S j i) (I : Finset (Fin n)) (i j : Fin n) :
    restrictCS d S I i j = restrictCS d S I j i := by
  unfold restrictCS
  by_cases h : i ∈ I ∧ j ∈ I
  · rw [if_pos h, if_pos (And.comm.1 h), hsym]
  · have h' : ¬ (j ∈ I ∧ i ∈ I) := fun h' => h (And.comm.1 h')
    rw [if_neg h, if_neg h']
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij.symm, hij]
    · rw [if_neg hij, if_neg (Ne.symm hij)]

/-- **The restricted companion is admissible for the restricted quiver.** -/
theorem admissible_restrictS {S B : Mat n} (hadm : AdmissibleS d S B) (I : Finset (Fin n)) :
    AdmissibleS d (restrictCS d S I) (restrictM B I) := by
  obtain ⟨hd, habs, hcyc⟩ := hadm
  refine ⟨fun i => ?_, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · by_cases h : i ∈ I
    · simp [restrictCS, h, hd]
    · simp [restrictCS, h]
  · unfold restrictCS restrictM
    by_cases h : i ∈ I ∧ j ∈ I
    · rw [if_pos h, if_pos h]; exact habs i j hij
    · rw [if_neg h, if_neg h, if_neg hij, mul_zero]
  · obtain ⟨hmem, he, hwB⟩ := restrictM_cycle hw
    have hS : ∀ i j, restrictCS d S I (w i) (w j) = S (w i) (w j) := fun i j => by
      unfold restrictCS; rw [if_pos ⟨hmem i, hmem j⟩]
    simp only [hS, IsFwd, IsBwd, he]
    exact hcyc ℓ w hwB

/-- **The Cartan matrix of an acyclic restriction is admissible for it.** -/
theorem cartan_restrict_admissibleS {B : Mat n} (hB : IsSymz d B) {I : Finset (Fin n)} (r : Fin n → ℕ)
    (hr : ∀ a b, a ∈ I → b ∈ I → 0 < B a b → r a < r b) :
    AdmissibleS d (symz d (restrictM B I)) (restrictM B I) := by
  classical
  have hX := restrictM_symz hB I
  refine ⟨fun i => by simp [symz, cartan]; ring, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · unfold symz cartan; rw [if_neg hij, mul_neg, abs_neg, abs_mul, abs_mul, abs_abs]
  · obtain ⟨hmem, he, -⟩ := restrictM_cycle hw
    have hno := not_oriented_of_rankS (P := fun a => a ∈ I) r
      (fun a b ha hb h => hr a b ha hb (by unfold restrictM at h; rwa [if_pos ⟨ha, hb⟩] at h)) hX hw hmem
    rw [iff_false_intro hno, iff_false]
    have hF : (Finset.univ.filter fun i => 0 < symz d (restrictM B I) (w i) (w (finRotate ℓ i))) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ h => by
        unfold symz cartan at h; rw [if_neg (cyc_neS hX hw i)] at h
        have := hB.pos (w i)
        exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos this.le (neg_nonpos.2 (abs_nonneg _))))
    rw [hF, Finset.card_empty]; exact Nat.not_odd_zero

/-- **Positive definiteness of the acyclic part.** If `B` is acyclic on `I` and the admissible companion `S` is
positive definite on vectors supported in `I`, then the Cartan matrix of `restrictM B I` is positive definite. -/
theorem cartan_restrict_pdS {S B : Mat n} (hB : IsSymz d B) (hadm : AdmissibleS d S B)
    (hsym : ∀ i j, S i j = S j i)
    {I : Finset (Fin n)} (r : Fin n → ℕ) (hr : ∀ a b, a ∈ I → b ∈ I → 0 < B a b → r a < r b)
    (hpd : ∀ x : Vec n, x ≠ 0 → (∀ i, i ∉ I → x i = 0) → 0 < bil S x x) :
    ∀ x : Vec n, x ≠ 0 → 0 < bil (symz d (restrictM B I)) x x := by
  classical
  obtain ⟨ε, hε, hE⟩ := admissible_uniqueS (restrictM_symz hB I) (cartan_restrict_admissibleS hB r hr)
    (admissible_restrictS hadm I) (fun i j => (symz_symm (restrictM_symz hB I) i j).symm)
    (restrictCS_symm hsym I)
  intro x hx
  set y : Vec n := fun i => ε i * x i with hy
  have hcy : bil (symz d (restrictM B I)) x x = bil (restrictCS d S I) y y := by
    rw [bil_eq_sum, bil_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hE]; simp only [hy]
    linear_combination (-(x i * symz d (restrictM B I) i j * x j)) * (ε j * ε j * sign_sq hε i + sign_sq hε j)
  have hy0 : y ≠ 0 := fun h => hx <| funext fun i => by
    have := congrFun h i
    simp only [hy, Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases hε i with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
    · exact h1
  set yI : Vec n := fun i => if i ∈ I then y i else 0 with hyI
  have hsplit : bil (restrictCS d S I) y y = bil S yI yI + ∑ i, (if i ∈ I then 0 else 2 * d i * (y i * y i)) := by
    rw [bil_eq_sum, bil_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [if_pos hi, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ I
      · simp [restrictCS, hyI, hi, hj]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [restrictCS, hyI, hi, hj, hij]
    · rw [if_neg hi]
      simp only [restrictCS, hyI, hi, false_and, if_false, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (Ne.symm hji)]; ring)
        (fun h => absurd (Finset.mem_univ i) h)]
      rw [if_pos rfl]; ring
  rw [hcy, hsplit]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if i ∈ I then 0 else 2 * d i * (y i * y i) : ℤ) := fun i _ => by
    split_ifs
    · exact le_rfl
    · have := hB.pos i; nlinarith [mul_self_nonneg (y i)]
  by_cases hyI0 : yI = 0
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by by_contra h; push Not at h; exact hy0 (funext h)
    have hiI : i ∉ I := fun h => hi (by have := congrFun hyI0 i; simpa [hyI, h] using this)
    rw [hyI0, show bil S 0 0 = 0 by simp [bil], zero_add]
    refine Finset.sum_pos' hnn ⟨i, Finset.mem_univ _, ?_⟩
    rw [if_neg hiI]; have := mul_self_pos.2 hi; have := hB.pos i; nlinarith
  · have h1 := hpd yI hyI0 fun i hi => by simp [hyI, hi]
    have h2 := Finset.sum_nonneg hnn
    linarith

/-- Positive definiteness off `u` gives `PosDefZ` of the Cartan matrix off `u`. -/
lemma posDefZ_cartanOff_ofS {X : Mat n} {u : Fin n}
    (h : ∀ y : Vec n, y ≠ 0 → y u = 0 → 0 < bil (symz d X) y y) :
    UGFinite.PosDefZ (SkewUG.DA (cartanOff X u) (dOff d u)) := by
  classical
  intro x hx
  set y : Vec n := fun j => if hj : j = u then 0 else x ⟨j, hj⟩ with hy
  have hyu : y u = 0 := by simp [hy]
  have hyx : ∀ a : {j // j ≠ u}, y a.1 = x a := fun a => by simp [hy, a.2]
  have hy0 : y ≠ 0 := fun h0 => hx <| funext fun a => by rw [← hyx a, h0]; rfl
  have key : UGFinite.Q (SkewUG.DA (cartanOff X u) (dOff d u)) x x = bil (symz d X) y y := by
    rw [bil_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ u]
    simp only [hyu, zero_mul, Finset.sum_const_zero, zero_add, UGFinite.Q]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_add_sum_subtype_ne _ u]
    simp only [hyu, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hyx a, hyx b]; rfl
  rw [key]; exact h y hy0 hyu

end QuiverMutation.SkewP
