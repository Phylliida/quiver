import QuiverMutation.Boxes
import QuiverMutation.Seeds
import QuiverMutation.Axioms.FiniteType

/-!
# Small seeds in the finite-type and affine case

If every quiver in the mutation class of `Q₀` has weights `≤ K`, a mutation sequence from `Q₀` can be
shortened to length `≤ (2K+1)^{n²}` (a minimal sequence visits distinct matrices of the box), and
along a sequence of length `ℓ` the `c`-vectors have entries `≤ (1+K)^ℓ`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- **Short mutation paths** (pigeonhole). -/
theorem short_path (B0 : Mat n) {K : ℕ} (hbox : ∀ (l : List (Fin n)) i j, |mutateSeq l B0 i j| ≤ K)
    (ks : List (Fin n)) :
    ∃ ks' : List (Fin n), ks'.length ≤ (2 * K + 1) ^ (n * n) ∧ mutateSeq ks' B0 = mutateSeq ks B0 := by
  induction h : ks.length using Nat.strong_induction_on generalizing ks with
  | _ N ih =>
  by_cases hN : N ≤ (2 * K + 1) ^ (n * n)
  · exact ⟨ks, h ▸ hN, rfl⟩
  push Not at hN
  have hmaps : ∀ j ∈ Finset.range (N + 1),
      (fun j => (mutateSeq (ks.take j) B0 : Fin n → Fin n → ℤ)) j ∈ matBox n K :=
    fun j _ => mem_matBox.2 (hbox _)
  have hcard : (matBox n K).card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]; exact lt_of_le_of_lt (card_matBox_le n K) (by omega)
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range] at hi hj
  -- wlog `i < j`
  have key : ∀ i j, i < j → j ≤ N → mutateSeq (ks.take i) B0 = mutateSeq (ks.take j) B0 →
      ∃ ks' : List (Fin n), ks'.length ≤ (2 * K + 1) ^ (n * n) ∧
        mutateSeq ks' B0 = mutateSeq ks B0 := by
    intro i j hij hjN he
    set l := ks.take i ++ ks.drop j
    have hl : l.length < N := by
      simp only [l, List.length_append, List.length_take, List.length_drop, h]; omega
    have hml : mutateSeq l B0 = mutateSeq ks B0 := by
      simp only [l]
      rw [mutateSeq_append, he, ← mutateSeq_append, List.take_append_drop]
    obtain ⟨ks', h1, h2⟩ := ih _ hl l rfl
    exact ⟨ks', h1, h2.trans hml⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hlt (by omega) heq
  · exact key j i hgt (by omega) heq.symm

/-- One mutation multiplies the `c`-vector entries by at most `1 + K`. -/
lemma seed_mutate_C_le (t : Seed n) (k : Fin n) {K X : ℕ} (hB : ∀ i j, |t.B i j| ≤ K)
    (hC : ∀ i j, |t.C i j| ≤ X) (i j : Fin n) : |(t.mutate k).C i j| ≤ (1 + K) * X := by
  simp only [Seed.mutate]
  have hX : (0 : ℤ) ≤ X := Nat.cast_nonneg _
  have hK : (0 : ℤ) ≤ K := Nat.cast_nonneg _
  split_ifs with h
  · rw [abs_neg]; have := hC i j; nlinarith
  · have h1 : |pos (t.C i k) * pos (t.B k j) - pos (-t.C i k) * pos (-t.B k j)| ≤
        |t.C i k| * |t.B k j| := by
      unfold pos
      rcases le_total 0 (t.C i k) with ha | ha <;> rcases le_total 0 (t.B k j) with hb | hb
      · rw [max_eq_left ha, max_eq_left hb, max_eq_right (by linarith), max_eq_right (by linarith),
          abs_of_nonneg ha, abs_of_nonneg hb]; simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      · rw [max_eq_left ha, max_eq_right hb, max_eq_right (by linarith), max_eq_left (by linarith)]
        simp; positivity
      · rw [max_eq_right ha, max_eq_left hb, max_eq_left (by linarith), max_eq_right (by linarith)]
        simp; positivity
      · rw [max_eq_right ha, max_eq_right hb, max_eq_left (by linarith), max_eq_left (by linarith),
          abs_of_nonpos ha, abs_of_nonpos hb]
        rw [show (0 : ℤ) * 0 - -t.C i k * -t.B k j = -(t.C i k * t.B k j) by ring, abs_neg, abs_mul,
          abs_of_nonpos ha, abs_of_nonpos hb]
    calc |t.C i j + pos (t.C i k) * pos (t.B k j) - pos (-t.C i k) * pos (-t.B k j)|
        = |t.C i j + (pos (t.C i k) * pos (t.B k j) - pos (-t.C i k) * pos (-t.B k j))| := by ring_nf
      _ ≤ |t.C i j| + |pos (t.C i k) * pos (t.B k j) - pos (-t.C i k) * pos (-t.B k j)| :=
          abs_add_le _ _
      _ ≤ X + X * K := by
          have := hC i j; have h2 := hC i k; have h3 := hB k j
          nlinarith [abs_nonneg (t.C i k), abs_nonneg (t.B k j)]
      _ = (1 + K) * X := by ring

lemma seedOf_append_single (B0 : Mat n) (l : List (Fin n)) (k : Fin n) :
    seedOf B0 (l ++ [k]) = (seedOf B0 l).mutate k := by
  simp [seedOf, List.foldl_append]

/-- Along a sequence of length `ℓ` the `c`-vectors have entries `≤ (1+K)^ℓ`. -/
theorem seedOf_C_le (B0 : Mat n) {K : ℕ} (hbox : ∀ (l : List (Fin n)) i j, |mutateSeq l B0 i j| ≤ K)
    (ks : List (Fin n)) (i j : Fin n) : |(seedOf B0 ks).C i j| ≤ ((1 + K) ^ ks.length : ℕ) := by
  induction ks using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [seedOf, List.foldl_nil, List.length_nil, pow_zero, Nat.cast_one]
    by_cases h : i = j
    · subst h; simp
    · simp [one_apply_ne h]
  | append_singleton l k ih =>
    rw [seedOf_append_single, List.length_append, List.length_singleton, pow_succ]
    have := seed_mutate_C_le (seedOf B0 l) k (K := K) (X := (1 + K) ^ l.length)
      (fun i j => by rw [seedOf_B]; exact hbox l i j) ih i j
    push_cast at this ⊢
    linarith

/-- **Small seeds in the finite-type and affine case.** -/
theorem smallSeed_finite {B Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hnw : ¬ IsWild Q0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks Q0 = relabel π B) :
    ∃ ks' : List (Fin n), (∀ i j, |Q0 i j| ≤ 2) ∧ mutateSeq ks' Q0 = relabel π B ∧
      ∀ i j, |(seedOf Q0 ks').C i j| ≤ ((3 ^ (5 ^ (n * n)) : ℕ) : ℤ) := by
  have hbox : ∀ (l : List (Fin n)) i j, |mutateSeq l Q0 i j| ≤ ((2 : ℕ) : ℤ) := fun l i j => by
    have := finiteType_weights Q0 hskew hup hconn hnw l i j; exact_mod_cast this
  obtain ⟨ks', hlen, hks'⟩ := short_path Q0 hbox ks
  refine ⟨ks', fun i j => by simpa using hbox [] i j, hks'.trans hks, fun i j => ?_⟩
  refine (seedOf_C_le Q0 hbox ks' i j).trans ?_
  norm_num at hlen ⊢
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlen
