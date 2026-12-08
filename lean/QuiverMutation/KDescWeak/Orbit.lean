import QuiverMutation.KDescWeak.Flat
import QuiverMutation.KDesc.BusyBeaver

/-!
# Weak-source decidability, part 2: finite flat orbits (Theorem 2)

`docs/formalization-survey/weak/NOTE.md` §4; prover log `improved-gadget-3.txt` §"A general finiteness theorem for
nonuniform flat orbits" (Theorem 2 there).

* `block_step`, `block_run`: within a constant-weight block `R` avoiding `i, j`, the potential
  `Φ = 2 A_ij + Σ_{k ∈ G} corr(A_ik, A_kj)` is invariant (`G` = letters of `R` with no parity-graph neighbour among
  the other letters), and so is `|corr(A_ik, A_kj)|` for `k ∈ G`.
* `block_bound`: such a block moves `A_ij` by at most `|letters R| · C²`.
* `sorted_bound`: the same for a weight-sorted word avoiding `i, j`.
* **`flat_entry_bound` (Theorem 2)**: every flat-reachable matrix satisfies
  `|A'_ij| ≤ max(|A_ij|, C) + n C²`, with `C = flatC v = max_{a,b} ⌊2 v_a / v_b⌋`.
* `flat_inBox`: the flat orbit lies in the box `|b_ij| ≤ flatBound A v`.
-/

namespace KDescWeak

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ}

/-- The contribution `X_k(A) = corr(A_ik, A_kj)` of a mutation at `k` to the entry `(i, j)`. -/
def X (i j k : Fin n) (A : Mat n) : ℤ := corr (A i k) (A k j)

/-- The potential `Φ = 2 A_ij + Σ_{k ∈ G} X_k(A)`. -/
def Phi (i j : Fin n) (G : Finset (Fin n)) (A : Mat n) : ℤ := 2 * A i j + ∑ k ∈ G, X i j k A

/-- Letters of `L` with no parity-graph neighbour in `L` (other than themselves). -/
def isoSet (L : Finset (Fin n)) (A : Mat n) : Finset (Fin n) :=
  L.filter fun k => ∀ m ∈ L, m ≠ k → A k m % 4 ≠ 2

lemma mem_isoSet {L : Finset (Fin n)} {A : Mat n} {k : Fin n} :
    k ∈ isoSet L A ↔ k ∈ L ∧ ∀ m ∈ L, m ≠ k → A k m % 4 ≠ 2 := Finset.mem_filter

lemma abs_corr_le (x y : ℤ) : |corr x y| ≤ |x| * |y| := by
  have hy1 : pos y ≤ |y| := max_le (le_abs_self y) (abs_nonneg y)
  have hy2 : pos (-y) ≤ |y| := max_le (neg_le_abs y) (abs_nonneg y)
  rcases le_total 0 x with hx | hx
  · rw [corr, pos_of_nonneg hx, pos_of_nonpos (neg_nonpos.2 hx), zero_mul, sub_zero,
      abs_mul, abs_of_nonneg (pos_nonneg y)]
    exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg x)
  · rw [corr, pos_of_nonpos hx, pos_of_nonneg (neg_nonneg.2 hx), zero_mul, zero_sub, abs_neg,
      abs_mul, abs_neg, abs_of_nonneg (pos_nonneg (-y)), abs_of_nonpos hx]
    exact mul_le_mul_of_nonneg_left hy2 (neg_nonneg.2 hx)

/-! ### One step inside a block -/

section Block

variable {v : Vec n} {A : Mat n}

/-- **Block step.** One flat step at `l ∈ L` (all letters of `L` of the same weight, `i, j ∉ L`) preserves
`Φ` and every `|X_k|` with `k ∈ G`. -/
theorem block_step (h : Kst v A) (hv : ∀ i, 0 < v i) {i j l : Fin n} {L G : Finset (Fin n)}
    (hl : l ∈ L) (hw : ∀ k ∈ L, v k = v l) (hiL : i ∉ L) (hjL : j ∉ L) (hfl : FlatAt v A l)
    (hG : ∀ k, k ∈ G ↔ k ∈ L ∧ ∀ m ∈ L, m ≠ k → A k m % 4 ≠ 2) :
    Phi i j G (mutate l A) = Phi i j G A ∧ ∀ k ∈ G, |X i j k (mutate l A)| = |X i j k A| := by
  have hil : i ≠ l := fun e => hiL (e ▸ hl)
  have hjl : j ≠ l := fun e => hjL (e ▸ hl)
  have eij : mutate l A i j = A i j + X i j l A := gmutate_apply_of_ne hil hjl A
  -- letters of `G` other than `l` are not adjacent to `l`
  have key : ∀ k ∈ G, k ≠ l → A l k = 0 := by
    intro k hk hkl
    by_contra hne
    obtain ⟨hkL, hiso⟩ := (hG k).1 hk
    have h2 := flat_abs_eq_two h hv hfl hne (hw k hkL)
    have h3 : |A k l| = 2 := by rw [h.skew l k, abs_neg]; exact h2
    exact hiso l hl (Ne.symm hkl) (emod_four_of_abs_eq_two h3)
  have hsame : ∀ k ∈ G, k ≠ l → X i j k (mutate l A) = X i j k A := by
    intro k hk hkl
    have h0 := key k hk hkl
    have h0' : A k l = 0 := by rw [h.skew l k, h0, neg_zero]
    unfold X
    rw [mutate_eq_gmutate, gmutate_apply_of_ne hil hkl, gmutate_apply_of_ne hkl hjl, h0, h0',
      corr_zero_right, corr_zero_left, add_zero, add_zero]
  have hflip : X i j l (mutate l A) = -X i j l A := by
    unfold X
    rw [mutate_eq_gmutate, gmutate_apply_right, gmutate_apply_left, corr_neg_neg]
  refine ⟨?_, fun k hk => ?_⟩
  · by_cases hlG : l ∈ G
    · unfold Phi
      rw [← Finset.add_sum_erase G _ hlG, ← Finset.add_sum_erase G _ hlG, hflip, eij,
        Finset.sum_congr rfl fun k hk => hsame k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)]
      ring
    · -- `l` has a parity neighbour `m ∈ L`, so it contributes nothing
      have : ∃ m ∈ L, m ≠ l ∧ A l m % 4 = 2 := by
        by_contra hc
        push Not at hc
        exact hlG ((hG l).2 ⟨hl, fun m hm hml => hc m hm hml⟩)
      obtain ⟨m, hmL, hml, hm4⟩ := this
      have hne : A l m ≠ 0 := by intro h0; rw [h0] at hm4; norm_num at hm4
      have hX : X i j l A = 0 :=
        flat_corr_zero h hv hfl hne (hw m hmL) (fun e => hiL (e ▸ hmL)) (fun e => hjL (e ▸ hmL))
      unfold Phi
      rw [eij, hX, add_zero,
        Finset.sum_congr rfl fun k hk => hsame k hk (fun e => hlG (e ▸ hk))]
  · by_cases hkl : k = l
    · subst hkl; rw [hflip, abs_neg]
    · rw [hsame k hk hkl]

/-- The defining property of `G` is preserved by flat steps (parity-graph invariance). -/
lemma isoProp_mutate (h : Kst v A) {l : Fin n} {L G : Finset (Fin n)}
    (hG : ∀ k, k ∈ G ↔ k ∈ L ∧ ∀ m ∈ L, m ≠ k → A k m % 4 ≠ 2) :
    ∀ k, k ∈ G ↔ k ∈ L ∧ ∀ m ∈ L, m ≠ k → mutate l A k m % 4 ≠ 2 := by
  intro k
  rw [hG k]
  simp only [mutate_emod_four h.even]

/-- **Block run.** Along a flat word with letters in `L`: `Φ` and the `|X_k|` (`k ∈ G`) are invariant. -/
theorem block_run (hv : ∀ i, 0 < v i) {i j : Fin n} {L G : Finset (Fin n)} {c : ℤ}
    (hw : ∀ k ∈ L, v k = c) (hiL : i ∉ L) (hjL : j ∉ L) :
    ∀ (R : List (Fin n)) (A : Mat n), Kst v A → (∀ x ∈ R, x ∈ L) → FlatPath v R A →
      (∀ k, k ∈ G ↔ k ∈ L ∧ ∀ m ∈ L, m ≠ k → A k m % 4 ≠ 2) →
      Phi i j G (mutateSeq R A) = Phi i j G A ∧ ∀ k ∈ G, |X i j k (mutateSeq R A)| = |X i j k A|
  | [], _, _, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | l :: R, A, h, hRL, ⟨hfl, hp⟩, hG => by
    have hl : l ∈ L := hRL l (by simp)
    have hw' : ∀ k ∈ L, v k = v l := fun k hk => by rw [hw k hk, hw l hl]
    obtain ⟨e1, e2⟩ := block_step h hv hl hw' hiL hjL hfl hG
    obtain ⟨f1, f2⟩ := block_run hv hw hiL hjL R (mutate l A) (h.mutate hfl)
      (fun x hx => hRL x (by simp [hx])) hp (isoProp_mutate h hG)
    rw [mutateSeq_cons]
    exact ⟨f1.trans e1, fun k hk => (f2 k hk).trans (e2 k hk)⟩

/-- **Block bound.** A flat word of constant weight avoiding `i, j` moves `A_ij` by at most
`|letters| · C²`. -/
theorem block_bound (hv : ∀ i, 0 < v i) {i j : Fin n} {c : ℤ} (R : List (Fin n)) (h : Kst v A)
    (hw : ∀ x ∈ R, v x = c) (hi : i ∉ R) (hj : j ∉ R) (hR : FlatPath v R A) :
    |mutateSeq R A i j - A i j| ≤ R.toFinset.card * (flatC v : ℤ) ^ 2 := by
  set L := R.toFinset with hLdef
  set G := isoSet L A with hGdef
  have hwL : ∀ k ∈ L, v k = c := fun k hk => hw k (List.mem_toFinset.1 hk)
  have hiL : i ∉ L := fun hh => hi (List.mem_toFinset.1 hh)
  have hjL : j ∉ L := fun hh => hj (List.mem_toFinset.1 hh)
  have hG : ∀ k, k ∈ G ↔ k ∈ L ∧ ∀ m ∈ L, m ≠ k → A k m % 4 ≠ 2 := fun k => mem_isoSet
  have hRL : ∀ x ∈ R, x ∈ L := fun x hx => List.mem_toFinset.2 hx
  obtain ⟨hΦ, -⟩ := block_run hv hwL hiL hjL R A h hRL hR hG
  -- each `k ∈ G` is mutated somewhere in `R`, where `|X_k| ≤ C²`
  have hXb : ∀ k ∈ G, |X i j k A| ≤ (flatC v : ℤ) ^ 2 := by
    intro k hk
    have hkR : k ∈ R := List.mem_toFinset.1 ((hG k).1 hk).1
    obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hkR
    rw [flatPath_append, flatPath_cons] at hR
    obtain ⟨hR₁, hk1, -⟩ := hR
    obtain ⟨-, hX1⟩ := block_run hv hwL hiL hjL R₁ A h (fun x hx => hRL x (by simp [hx])) hR₁ hG
    rw [← hX1 k hk]
    have h1 := h.mutateSeq hR₁
    calc |X i j k (mutateSeq R₁ A)| ≤ |mutateSeq R₁ A i k| * |mutateSeq R₁ A k j| := abs_corr_le _ _
      _ = |mutateSeq R₁ A k i| * |mutateSeq R₁ A k j| := by rw [h1.skew k i, abs_neg]
      _ ≤ (flatC v : ℤ) * (flatC v : ℤ) :=
          mul_le_mul (flat_abs_le_C h1 hv hk1 i) (flat_abs_le_C h1 hv hk1 j) (abs_nonneg _)
            (Nat.cast_nonneg _)
      _ = (flatC v : ℤ) ^ 2 := by ring
  -- `|X_k|` is invariant, so each term of `Σ (X_k(A) − X_k(A'))` is at most `2C²`
  obtain ⟨-, hXinv⟩ := block_run hv hwL hiL hjL R A h hRL hR hG
  have hdiff : 2 * (mutateSeq R A i j - A i j) = ∑ k ∈ G, (X i j k A - X i j k (mutateSeq R A)) := by
    unfold Phi at hΦ; rw [Finset.sum_sub_distrib]; linarith
  have hsum : |∑ k ∈ G, (X i j k A - X i j k (mutateSeq R A))| ≤ ∑ k ∈ G, 2 * (flatC v : ℤ) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have := abs_sub (X i j k A) (X i j k (mutateSeq R A))
    rw [hXinv k hk] at this
    linarith [hXb k hk]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (G.card : ℤ) ≤ L.card := by exact_mod_cast Finset.card_filter_le _ _
  have hC : 0 ≤ (flatC v : ℤ) ^ 2 := by positivity
  rw [← hdiff, abs_mul] at hsum
  norm_num at hsum
  nlinarith

end Block

/-! ### Sorted words and Theorem 2 -/

/-- A weight-sorted word whose weights are `≥ c` splits into a weight-`c` block and a heavier rest. -/
lemma split_block (v : Vec n) (c : ℤ) :
    ∀ (Q : List (Fin n)), Q.Pairwise (fun a b => v a ≤ v b) → (∀ x ∈ Q, c ≤ v x) →
      ∃ R₁ R₂ : List (Fin n), Q = R₁ ++ R₂ ∧ (∀ x ∈ R₁, v x = c) ∧ (∀ x ∈ R₂, c < v x)
  | [], _, _ => ⟨[], [], rfl, by simp, by simp⟩
  | x :: Q, hs, hc => by
    rw [List.pairwise_cons] at hs
    by_cases hx : v x = c
    · obtain ⟨R₁, R₂, he, h1, h2⟩ := split_block v c Q hs.2 (fun y hy => hc y (by simp [hy]))
      refine ⟨x :: R₁, R₂, by simp [he], ?_, h2⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h1 y hy
    · have hlt : c < v x := lt_of_le_of_ne (hc x (by simp)) (Ne.symm hx)
      refine ⟨[], x :: Q, rfl, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hlt
      · exact lt_of_lt_of_le hlt (hs.1 y hy)

/-- **Sorted bound.** A weight-sorted flat word avoiding `i, j` moves `A_ij` by at most `|letters| · C²`. -/
theorem sorted_bound {v : Vec n} (hv : ∀ i, 0 < v i) {i j : Fin n} :
    ∀ (Q : List (Fin n)) (A : Mat n), Kst v A → FlatPath v Q A → i ∉ Q → j ∉ Q →
      Q.Pairwise (fun a b => v a ≤ v b) →
      |mutateSeq Q A i j - A i j| ≤ Q.toFinset.card * (flatC v : ℤ) ^ 2 := by
  intro Q
  induction hlen : Q.length using Nat.strong_induction_on generalizing Q with
  | _ len ih =>
    intro A h hQ hi hj hs
    cases Q with
    | nil => simp
    | cons x Q' =>
      have hs' := hs
      rw [List.pairwise_cons] at hs'
      obtain ⟨R₁', R₂, he, h1, h2⟩ := split_block v (v x) Q' hs'.2 hs'.1
      have hQe : x :: Q' = (x :: R₁') ++ R₂ := by simp [he]
      rw [hQe] at hQ hi hj hs ⊢
      rw [flatPath_append] at hQ
      have hw₁ : ∀ y ∈ x :: R₁', v y = v x := by
        intro y hy; rcases List.mem_cons.1 hy with rfl | hy
        · rfl
        · exact h1 y hy
      have hb₁ := block_bound hv (x :: R₁') h hw₁ (fun hh => hi (List.mem_append_left _ hh))
        (fun hh => hj (List.mem_append_left _ hh)) hQ.1
      have hlt : R₂.length < len := by
        rw [← hlen, he]; simp
      have hb₂ := ih R₂.length hlt R₂ rfl (mutateSeq (x :: R₁') A) (h.mutateSeq hQ.1) hQ.2
        (fun hh => hi (List.mem_append_right _ hh)) (fun hh => hj (List.mem_append_right _ hh))
        (List.pairwise_append.1 hs).2.1
      have hdisj : Disjoint (x :: R₁').toFinset R₂.toFinset := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have e1 := hw₁ y (List.mem_toFinset.1 hy1)
        have e2 := h2 y (List.mem_toFinset.1 hy2)
        omega
      have hcard : ((x :: R₁') ++ R₂).toFinset.card = (x :: R₁').toFinset.card + R₂.toFinset.card := by
        rw [List.toFinset_append, Finset.card_union_of_disjoint hdisj]
      rw [mutateSeq_append, hcard]
      push_cast
      have := abs_sub_le (mutateSeq R₂ (mutateSeq (x :: R₁') A) i j) (mutateSeq (x :: R₁') A i j) (A i j)
      linarith

/-- Split a word at its last occurrence of `i` or `j`. -/
lemma split_last (i j : Fin n) :
    ∀ w : List (Fin n), ∃ P Q : List (Fin n), w = P ++ Q ∧ i ∉ Q ∧ j ∉ Q ∧
      (P = [] ∨ ∃ P₀ x, P = P₀ ++ [x] ∧ (x = i ∨ x = j)) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp, by simp, Or.inl rfl⟩
  | append_singleton w₀ y ih =>
    by_cases hy : y = i ∨ y = j
    · exact ⟨w₀ ++ [y], [], by simp, by simp, by simp, Or.inr ⟨w₀, y, rfl, hy⟩⟩
    · push Not at hy
      obtain ⟨P, Q, he, hi, hj, hP⟩ := ih
      refine ⟨P, Q ++ [y], by simp [he], ?_, ?_, hP⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hi, Ne.symm hy.1⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hj, Ne.symm hy.2⟩

/-- **Theorem 2 (finite flat orbits).** Every matrix reachable by flat steps from `(A, v)`, `v > 0`, satisfies
`|A'_ij| ≤ max(|A_ij|, C) + n C²` with `C = flatC v = max_{a,b} ⌊2 v_a / v_b⌋`
(prover log `improved-gadget-3.txt`, Theorem 2, with `C ≤ ⌈2 v_max / v_min⌉`). -/
theorem flat_entry_bound {v : Vec n} {A : Mat n} (h : Kst v A) (hv : ∀ i, 0 < v i) (w : List (Fin n))
    (hw : FlatPath v w A) (i j : Fin n) :
    |mutateSeq w A i j| ≤ max |A i j| (flatC v : ℤ) + n * (flatC v : ℤ) ^ 2 := by
  have hC : (0 : ℤ) ≤ n * (flatC v : ℤ) ^ 2 := by positivity
  by_cases hij : i = j
  · subst hij
    have hd : mutateSeq w A i i = 0 := by
      have := (h.mutateSeq hw).skew i i; omega
    rw [hd, abs_zero]
    exact le_add_of_le_of_nonneg ((abs_nonneg _).trans (le_max_left _ _)) hC
  obtain ⟨w', hw', he, -, hs⟩ := flat_sort hv w A h hw
  rw [← he]
  obtain ⟨P, Q, rfl, hiQ, hjQ, hP⟩ := split_last i j w'
  rw [flatPath_append] at hw'
  have hsQ : Q.Pairwise (fun a b => v a ≤ v b) := (List.pairwise_append.1 hs).2.1
  have hA2 := h.mutateSeq hw'.1
  -- the value after `P`
  have hstart : |mutateSeq P A i j| ≤ max |A i j| (flatC v : ℤ) := by
    rcases hP with rfl | ⟨P₀, x, rfl, hx⟩
    · exact le_max_left _ _
    · rw [flatPath_append, flatPath_singleton] at hw'
      obtain ⟨⟨hP₀, hxf⟩, -⟩ := hw'
      have hA3 := h.mutateSeq hP₀
      rw [mutateSeq_append, mutateSeq_cons, mutateSeq_nil]
      refine le_trans ?_ (le_max_right _ _)
      rcases hx with rfl | rfl
      · rw [mutate_apply_k_left, abs_neg]; exact flat_abs_le_C hA3 hv hxf j
      · rw [mutate_apply_k_right, abs_neg, hA3.skew x i, abs_neg]; exact flat_abs_le_C hA3 hv hxf i
  have hQb := sorted_bound hv Q (mutateSeq P A) hA2 hw'.2 hiQ hjQ hsQ
  have hcardQ : (Q.toFinset.card : ℤ) ≤ n := by
    have := Finset.card_le_univ Q.toFinset
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have hC2 : 0 ≤ (flatC v : ℤ) ^ 2 := by positivity
  have h3 : (Q.toFinset.card : ℤ) * (flatC v : ℤ) ^ 2 ≤ n * (flatC v : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right hcardQ hC2
  rw [mutateSeq_append]
  have := abs_sub_abs_le_abs_sub (mutateSeq Q (mutateSeq P A) i j) (mutateSeq P A i j)
  linarith

/-- The size of the box containing the flat orbit of `(A, v)`. -/
def flatBound (A : Mat n) (v : Vec n) : ℕ :=
  max (Finset.univ.sup fun p : Fin n × Fin n => (A p.1 p.2).natAbs) (flatC v) + n * flatC v ^ 2

/-- **The flat orbit lies in a computable box.** -/
theorem flat_inBox {v : Vec n} {A : Mat n} (h : Kst v A) (hv : ∀ i, 0 < v i) (w : List (Fin n))
    (hw : FlatPath v w A) : InBox (flatBound A v) (mutateSeq w A) := by
  intro a b
  have h1 := flat_entry_bound h hv w hw a b
  have h2 : (A a b).natAbs ≤ Finset.univ.sup fun p : Fin n × Fin n => (A p.1 p.2).natAbs :=
    Finset.le_sup (f := fun p : Fin n × Fin n => (A p.1 p.2).natAbs) (Finset.mem_univ (a, b))
  have h3 : ((mutateSeq w A a b).natAbs : ℤ) ≤ (flatBound A v : ℤ) := by
    rw [Int.natCast_natAbs]
    unfold flatBound
    push_cast
    have h4 : |A a b| ≤ ((Finset.univ.sup fun p : Fin n × Fin n => (A p.1 p.2).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2
    have h5 : max |A a b| (flatC v : ℤ) ≤
        max ((Finset.univ.sup fun p : Fin n × Fin n => (A p.1 p.2).natAbs : ℕ) : ℤ) (flatC v : ℤ) :=
      max_le_max h4 le_rfl
    linarith
  exact_mod_cast h3

end KDescWeak
