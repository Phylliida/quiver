import QuiverMutation.UnitPivotGame
import QuiverMutation.UnitSourceGame
import QuiverMutation.UnitBase

/-!
# Restriction to a vertex set

The intermediate insertions of the one-vertex extension algorithm play source games inside a proper vertex set
`P = I ∪ {u}`. Restricting `B` to `P` (`restrictM`, zero outside `P × P`) commutes with mutations inside `P`
(`restrictM_mutate`), so such a game is a game on the full vertex set for `restrictM B P` and `source_game_count`
applies, given positive definiteness of the Cartan matrix of the acyclic part `I`.

That positive definiteness comes from the companion: the restricted companion `restrictC S I` and the Cartan
matrix of `restrictM B I` are both admissible for `restrictM B I` (`admissible_restrict`,
`cartan_restrict_admissible`), hence sign-conjugate (`admissible_unique`), so `cartan (restrictM B I)` is positive
definite as soon as `S` is positive definite on vectors supported in `I` (`cartan_restrict_pd`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `B` restricted to `I` (zero outside `I × I`). -/
def restrictM (B : Mat n) (I : Finset (Fin n)) : Mat n := fun i j => if i ∈ I ∧ j ∈ I then B i j else 0

/-- `S` restricted to `I`, with `2` on the diagonal outside `I`. -/
def restrictC (S : Mat n) (I : Finset (Fin n)) : Mat n :=
  fun i j => if i ∈ I ∧ j ∈ I then S i j else if i = j then 2 else 0

lemma restrictM_skew {B : Mat n} (hB : IsSkew B) (I : Finset (Fin n)) : IsSkew (restrictM B I) := fun i j => by
  unfold restrictM
  by_cases h : i ∈ I ∧ j ∈ I
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hB]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩), neg_zero]

lemma restrictC_symm {S : Mat n} (hsym : ∀ i j, S i j = S j i) (I : Finset (Fin n)) (i j : Fin n) :
    restrictC S I i j = restrictC S I j i := by
  unfold restrictC
  by_cases h : i ∈ I ∧ j ∈ I
  · rw [if_pos h, if_pos (And.comm.1 h), hsym]
  · have h' : ¬ (j ∈ I ∧ i ∈ I) := fun h' => h (And.comm.1 h')
    rw [if_neg h, if_neg h']
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij.symm]
    · rw [if_neg hij, if_neg (Ne.symm hij)]

/-- Mutation inside `I` commutes with restriction to `I`. -/
lemma restrictM_mutate {B : Mat n} {I : Finset (Fin n)} {k : Fin n} (hk : k ∈ I) :
    restrictM (mutate k B) I = mutate k (restrictM B I) := by
  funext i j
  unfold restrictM mutate
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj, hk, pos]

lemma restrictM_mutateSeq {B : Mat n} {I : Finset (Fin n)} (ks : List (Fin n)) (hks : ∀ k ∈ ks, k ∈ I) :
    restrictM (mutateSeq ks B) I = mutateSeq ks (restrictM B I) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [mutateSeq, List.foldl_cons] at ih ⊢
    rw [ih (fun j hj => hks j (List.mem_cons_of_mem _ hj)), restrictM_mutate (hks k List.mem_cons_self)]

/-- A chordless cycle of the restriction lies in `I` and is a chordless cycle of `B`. -/
lemma restrictM_cycle {B : Mat n} {I : Finset (Fin n)} {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : IsChordlessCycle (restrictM B I) w) :
    (∀ i, w i ∈ I) ∧ (∀ i j, restrictM B I (w i) (w j) = B (w i) (w j)) ∧ IsChordlessCycle B w := by
  have hmem : ∀ i, w i ∈ I := fun i => by
    by_contra h
    exact hw.adj i (by unfold restrictM; rw [if_neg (fun h' => h h'.1)])
  have he : ∀ i j, restrictM B I (w i) (w j) = B (w i) (w j) := fun i j => by
    unfold restrictM; rw [if_pos ⟨hmem i, hmem j⟩]
  refine ⟨hmem, he, hw.three, hw.inj, fun i => ?_, fun i j h1 h2 h3 => ?_⟩
  · rw [← he]; exact hw.adj i
  · rw [← he]; exact hw.chordless i j h1 h2 h3

/-- **The restricted companion is admissible for the restricted quiver.** -/
theorem admissible_restrict {S B : Mat n} (hadm : Admissible S B) (I : Finset (Fin n)) :
    Admissible (restrictC S I) (restrictM B I) := by
  obtain ⟨hd, habs, hcyc⟩ := hadm
  refine ⟨fun i => ?_, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · by_cases h : i ∈ I
    · simp [restrictC, h, hd]
    · simp [restrictC, h]
  · unfold restrictC restrictM
    by_cases h : i ∈ I ∧ j ∈ I
    · rw [if_pos h, if_pos h]; exact habs i j hij
    · rw [if_neg h, if_neg h, if_neg hij]
  · obtain ⟨hmem, he, hwB⟩ := restrictM_cycle hw
    have hS : ∀ i j, restrictC S I (w i) (w j) = S (w i) (w j) := fun i j => by
      unfold restrictC; rw [if_pos ⟨hmem i, hmem j⟩]
    simp only [hS, IsFwd, IsBwd, he]
    exact hcyc ℓ w hwB

/-- **The Cartan matrix of an acyclic restriction is admissible for it.** -/
theorem cartan_restrict_admissible {B : Mat n} (hB : IsSkew B) {I : Finset (Fin n)} (r : Fin n → ℕ)
    (hr : ∀ a b, a ∈ I → b ∈ I → 0 < B a b → r a < r b) :
    Admissible (cartan (restrictM B I)) (restrictM B I) := by
  classical
  have hX := restrictM_skew hB I
  refine ⟨fun i => by simp [cartan], fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · unfold cartan; rw [if_neg hij, abs_neg, abs_abs]
  · obtain ⟨hmem, he, -⟩ := restrictM_cycle hw
    have hno := not_oriented_of_rank (P := fun a => a ∈ I) r
      (fun a b ha hb h => hr a b ha hb (by unfold restrictM at h; rwa [if_pos ⟨ha, hb⟩] at h)) hX hw hmem
    rw [iff_false_intro hno, iff_false]
    have hF : (Finset.univ.filter fun i => 0 < cartan (restrictM B I) (w i) (w (finRotate ℓ i))) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ h => by
        unfold cartan at h; rw [if_neg (cyc_ne hX hw i)] at h
        exact absurd h (not_lt.2 (neg_nonpos.2 (abs_nonneg _)))
    rw [hF, Finset.card_empty]; exact Nat.not_odd_zero

/-- **Positive definiteness of the acyclic part.** If `B` is acyclic on `I` and the admissible companion `S` is
positive definite on vectors supported in `I`, then the Cartan matrix of `restrictM B I` is positive definite. -/
theorem cartan_restrict_pd {S B : Mat n} (hB : IsSkew B) (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i)
    {I : Finset (Fin n)} (r : Fin n → ℕ) (hr : ∀ a b, a ∈ I → b ∈ I → 0 < B a b → r a < r b)
    (hpd : ∀ x : Vec n, x ≠ 0 → (∀ i, i ∉ I → x i = 0) → 0 < bil S x x) :
    ∀ x : Vec n, x ≠ 0 → 0 < bil (cartan (restrictM B I)) x x := by
  classical
  obtain ⟨ε, hε, hE⟩ := admissible_unique (restrictM_skew hB I) (cartan_restrict_admissible hB r hr)
    (admissible_restrict hadm I) (cartan_symm (restrictM_skew hB I)) (restrictC_symm hsym I)
  intro x hx
  set y : Vec n := fun i => ε i * x i with hy
  have hcy : bil (cartan (restrictM B I)) x x = bil (restrictC S I) y y := by
    rw [bil_eq_sum, bil_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hE]; simp only [hy]
    linear_combination (-(x i * cartan (restrictM B I) i j * x j)) * (ε j * ε j * sign_sq hε i + sign_sq hε j)
  have hy0 : y ≠ 0 := fun h => hx <| funext fun i => by
    have := congrFun h i
    simp only [hy, Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases hε i with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
    · exact h1
  set yI : Vec n := fun i => if i ∈ I then y i else 0 with hyI
  have hsplit : bil (restrictC S I) y y = bil S yI yI + ∑ i, (if i ∈ I then 0 else 2 * (y i * y i)) := by
    rw [bil_eq_sum, bil_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [if_pos hi, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ I
      · simp [restrictC, hyI, hi, hj]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [restrictC, hyI, hi, hj, hij]
    · rw [if_neg hi]
      simp only [restrictC, hyI, hi, false_and, if_false, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (Ne.symm hji)]; ring)
        (fun h => absurd (Finset.mem_univ i) h)]
      rw [if_pos rfl]; ring
  rw [hcy, hsplit]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if i ∈ I then 0 else 2 * (y i * y i) : ℤ) := fun i _ => by
    split_ifs
    · exact le_rfl
    · nlinarith [mul_self_nonneg (y i)]
  by_cases hyI0 : yI = 0
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by by_contra h; push Not at h; exact hy0 (funext h)
    have hiI : i ∉ I := fun h => hi (by have := congrFun hyI0 i; simpa [hyI, h] using this)
    rw [hyI0, show bil S 0 0 = 0 by simp [bil], zero_add]
    refine Finset.sum_pos' hnn ⟨i, Finset.mem_univ _, ?_⟩
    rw [if_neg hiI]; have := mul_self_pos.2 hi; linarith
  · have h1 := hpd yI hyI0 fun i hi => by simp [hyI, hi]
    have h2 := Finset.sum_nonneg hnn
    linarith

/-- Positive definiteness off `u` gives `PosDefZ` of the Cartan matrix off `u`. -/
lemma posDefZ_cartanOff_of {X : Mat n} {u : Fin n}
    (h : ∀ y : Vec n, y ≠ 0 → y u = 0 → 0 < bil (cartan X) y y) : UGFinite.PosDefZ (cartanOff X u) := by
  classical
  intro x hx
  set y : Vec n := fun j => if hj : j = u then 0 else x ⟨j, hj⟩ with hy
  have hyu : y u = 0 := by simp [hy]
  have hyx : ∀ a : {j // j ≠ u}, y a.1 = x a := fun a => by simp [hy, a.2]
  have hy0 : y ≠ 0 := fun h0 => hx <| funext fun a => by rw [← hyx a, h0]; rfl
  have key : UGFinite.Q (cartanOff X u) x x = bil (cartan X) y y := by
    rw [bil_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ u]
    simp only [hyu, zero_mul, Finset.sum_const_zero, zero_add, UGFinite.Q]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_add_sum_subtype_ne _ u]
    simp only [hyu, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hyx a, hyx b]; rfl
  rw [key]; exact h y hy0 hyu

end QuiverMutation
