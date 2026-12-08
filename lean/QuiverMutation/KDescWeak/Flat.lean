import QuiverMutation.KDesc.Main

/-!
# Weak-source decidability, part 1: flat steps (agent WEAK)

`docs/formalization-survey/weak/NOTE.md` §§0–3; source: `docs/kernel-descent/FLAT-DECIDABILITY.md` (prover log
`improved-gadget-3.txt`, lines 2192–3147).

Fix a vector `v`. The step at `k` is **flat** for `(A, v)` if `S_k(A, v) = 2 v_k` (`FlatAt`); then the
transported vector is `v` again, so a flat path (`FlatPath`) is a word on matrices with `v` fixed.
`Kst v A`: `A` even skew with `A v = 0`.

* `flat_abs_mul_le`, `flat_abs_le_C` (**Lemma 1**: `|A_km| v_m ≤ 2 v_k`, so `|A_km| ≤ flatC v`),
  `flat_le_of_ne`, `flat_abs_eq_two` (flat vertices cannot point up), `flat_exhaust` (an equal-weight neighbour
  fills its side), `flat_corr_zero`.
* `mutate_emod_four` (**parity graph**: entries are invariant mod 4 for all-even matrices).
* `flat_comm` (**Theorem 1**: flat steps at different weights commute) and `flat_sort` (every flat word can be
  sorted by weight without changing the end matrix).
-/

namespace KDescWeak

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ}

/-! ### Definitions -/

/-- The step at `k` is **flat**: `S_k(A, v) = 2 v_k`. -/
def FlatAt (v : Vec n) (A : Mat n) (k : Fin n) : Prop := budget A v k = 2 * v k

instance (v : Vec n) (A : Mat n) (k : Fin n) : Decidable (FlatAt v A k) := by
  unfold FlatAt; infer_instance

/-- A **flat path**: every step is flat (for the fixed vector `v`). -/
def FlatPath (v : Vec n) : List (Fin n) → Mat n → Prop
  | [], _ => True
  | k :: ks, A => FlatAt v A k ∧ FlatPath v ks (mutate k A)

/-- `A` is even skew-symmetric with kernel vector `v`. -/
structure Kst (v : Vec n) (A : Mat n) : Prop where
  skew : IsSkew A
  even : AllEven A
  ker : A *ᵥ v = 0

@[simp] lemma flatPath_nil (v : Vec n) (A : Mat n) : FlatPath v [] A := trivial

@[simp] lemma flatPath_cons (v : Vec n) (k : Fin n) (ks : List (Fin n)) (A : Mat n) :
    FlatPath v (k :: ks) A ↔ FlatAt v A k ∧ FlatPath v ks (mutate k A) := Iff.rfl

lemma flatPath_append (v : Vec n) (l₁ l₂ : List (Fin n)) (A : Mat n) :
    FlatPath v (l₁ ++ l₂) A ↔ FlatPath v l₁ A ∧ FlatPath v l₂ (mutateSeq l₁ A) := by
  induction l₁ generalizing A with
  | nil => simp
  | cons k l ih => simp [ih, and_assoc]

lemma flatPath_singleton (v : Vec n) (k : Fin n) (A : Mat n) : FlatPath v [k] A ↔ FlatAt v A k := by
  simp

lemma Kst.good {v : Vec n} {A : Mat n} (h : Kst v A) : Good allAct (⟨A, v⟩ : St (Fin n)) :=
  (good_allAct_iff _).2 ⟨h.skew, h.even, h.ker⟩

lemma Kst.ker_at {v : Vec n} {A : Mat n} (h : Kst v A) (k : Fin n) : (A *ᵥ v) k = 0 := by
  rw [h.ker]; rfl

/-- A flat step does not move the vector. -/
lemma transport_of_flat {v : Vec n} {A : Mat n} {k : Fin n} (h : FlatAt v A k) : transport A v k = v := by
  funext j
  by_cases hj : j = k
  · subst hj; rw [transport_apply_self, h]; ring
  · exact transport_apply_of_ne _ _ hj

lemma St.mut_of_flat {v : Vec n} {A : Mat n} {k : Fin n} (h : FlatAt v A k) :
    (⟨A, v⟩ : St (Fin n)).mut k = ⟨mutate k A, v⟩ := by
  ext1
  · rfl
  · exact transport_of_flat h

theorem Kst.mutate {v : Vec n} {A : Mat n} {k : Fin n} (h : Kst v A) (hk : FlatAt v A k) :
    Kst v (mutate k A) := by
  have hg := h.good.mut (k := k) trivial
  rw [St.mut_of_flat hk] at hg
  obtain ⟨h1, h2, h3⟩ := (good_allAct_iff _).1 hg
  exact ⟨h1, h2, h3⟩

theorem Kst.mutateSeq {v : Vec n} :
    ∀ {ks : List (Fin n)} {A : Mat n}, Kst v A → FlatPath v ks A → Kst v (mutateSeq ks A)
  | [], _, h, _ => h
  | _ :: _, _, h, ⟨hk, hp⟩ => (h.mutate hk).mutateSeq hp

/-- A flat path, as a run of states. -/
theorem run_of_flatPath {v : Vec n} :
    ∀ {ks : List (Fin n)} {A : Mat n}, FlatPath v ks A → (⟨A, v⟩ : St (Fin n)).run ks = ⟨mutateSeq ks A, v⟩
  | [], _, _ => rfl
  | _ :: _, _, ⟨hk, hp⟩ => by rw [St.run_cons, St.mut_of_flat hk, run_of_flatPath hp]; rfl

/-! ### Lemma 1: flat rows -/

section Lemma1

variable {v : Vec n} {A : Mat n} {k : Fin n}

/-- **Lemma 1.** In a flat row, `|A_km| v_m ≤ 2 v_k`. -/
theorem flat_abs_mul_le (h : Kst v A) (hv : ∀ i, 0 < v i) (hk : FlatAt v A k) (m : Fin n) :
    |A k m| * v m ≤ 2 * v k := by
  have := abs_mul_le_budget (h.ker_at k) (fun i => (hv i).le) m
  rw [hk] at this; exact this

/-- The constant `C = max_{a,b} ⌊2 v_a / v_b⌋` of Theorem 2. -/
def flatC (v : Vec n) : ℕ := Finset.univ.sup fun p : Fin n × Fin n => (2 * v p.1 / v p.2).toNat

theorem le_flatC (v : Vec n) (a b : Fin n) : 2 * v a / v b ≤ (flatC v : ℤ) := by
  have h1 : (2 * v a / v b).toNat ≤ flatC v :=
    Finset.le_sup (f := fun p : Fin n × Fin n => (2 * v p.1 / v p.2).toNat) (Finset.mem_univ (a, b))
  have h2 := Int.self_le_toNat (2 * v a / v b)
  omega

/-- **Lemma 1, bound form.** In a flat row, `|A_km| ≤ C`. -/
theorem flat_abs_le_C (h : Kst v A) (hv : ∀ i, 0 < v i) (hk : FlatAt v A k) (m : Fin n) :
    |A k m| ≤ flatC v := by
  have h1 := flat_abs_mul_le h hv hk m
  have h2 : |A k m| ≤ 2 * v k / v m := (Int.le_ediv_iff_mul_le (hv m)).2 h1
  exact h2.trans (le_flatC v k m)

/-- **Flat vertices cannot point up.** -/
theorem flat_le_of_ne (h : Kst v A) (hv : ∀ i, 0 < v i) (hk : FlatAt v A k) {m : Fin n}
    (hne : A k m ≠ 0) : v m ≤ v k := by
  have h1 := flat_abs_mul_le h hv hk m
  have h2 := two_le_abs_of_even (h.even k m) hne
  have h3 : 2 * v m ≤ |A k m| * v m := mul_le_mul_of_nonneg_right h2 (hv m).le
  linarith

/-- At equal weight, a nonzero entry of a flat row is `±2`. -/
theorem flat_abs_eq_two (h : Kst v A) (hv : ∀ i, 0 < v i) (hk : FlatAt v A k) {m : Fin n}
    (hne : A k m ≠ 0) (heq : v m = v k) : |A k m| = 2 := by
  have h1 := flat_abs_mul_le h hv hk m
  have h2 := two_le_abs_of_even (h.even k m) hne
  rw [heq] at h1
  have h3 : |A k m| * v k ≤ 2 * v k := h1
  have h4 : |A k m| ≤ 2 := le_of_mul_le_mul_right h3 (hv k)
  omega

/-- **Exhaustion.** An equal-weight neighbour of a flat vertex fills its side of the budget. -/
theorem flat_exhaust (h : Kst v A) (hv : ∀ i, 0 < v i) (hk : FlatAt v A k) {m : Fin n}
    (hne : A k m ≠ 0) (heq : v m = v k) :
    (0 < A k m → ∀ m', m' ≠ m → A k m' ≤ 0) ∧ (A k m < 0 → ∀ m', m' ≠ m → 0 ≤ A k m') := by
  have h2 := flat_abs_eq_two h hv hk hne heq
  -- two distinct terms of a nonnegative sum
  have pair : ∀ f : Fin n → ℤ, (∀ j, 0 ≤ f j) → ∀ m', m' ≠ m → f m + f m' ≤ ∑ j, f j := by
    intro f hf m' hm'
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ {m, m'})
      (fun j _ _ => hf j)
    rwa [Finset.sum_pair (Ne.symm hm')] at this
  refine ⟨fun hpos m' hm' => ?_, fun hneg m' hm' => ?_⟩
  · have hsum := pair (fun j => pos (A k j) * v j) (fun j => mul_nonneg (pos_nonneg _) (hv j).le) m' hm'
    have e1 : pos (A k m) * v m = 2 * v k := by
      rw [pos_of_nonneg hpos.le, heq, ← abs_of_pos hpos, h2]
    change pos (A k m) * v m + pos (A k m') * v m' ≤ budget A v k at hsum
    rw [hk, e1] at hsum
    have h3 : pos (A k m') * v m' ≤ 0 := by linarith
    have h4 : pos (A k m') ≤ 0 := by
      by_contra hc; push Not at hc; have := mul_pos hc (hv m'); linarith
    have h5 : A k m' ≤ pos (A k m') := le_max_left _ _
    linarith
  · have hsum := pair (fun j => pos (-A k j) * v j) (fun j => mul_nonneg (pos_nonneg _) (hv j).le) m' hm'
    have e1 : pos (-A k m) * v m = 2 * v k := by
      rw [pos_of_nonneg (neg_nonneg.2 hneg.le), heq, ← abs_of_neg hneg, h2]
    change pos (-A k m) * v m + pos (-A k m') * v m' ≤ ∑ j, pos (-A k j) * v j at hsum
    rw [← budget_eq_neg (h.ker_at k), hk, e1] at hsum
    have h3 : pos (-A k m') * v m' ≤ 0 := by linarith
    have h4 : pos (-A k m') ≤ 0 := by
      by_contra hc; push Not at hc; have := mul_pos hc (hv m'); linarith
    have h5 : -A k m' ≤ pos (-A k m') := le_max_left _ _
    linarith

/-- **No contribution through an equal-weight neighbour.** If a flat `k` has a nonzero equal-weight
neighbour `m ∉ {i, j}`, then the mutation at `k` does not change `A_ij`. -/
theorem flat_corr_zero (h : Kst v A) (hv : ∀ i, 0 < v i) (hk : FlatAt v A k) {m : Fin n}
    (hne : A k m ≠ 0) (heq : v m = v k) {i j : Fin n} (hi : i ≠ m) (hj : j ≠ m) :
    corr (A i k) (A k j) = 0 := by
  obtain ⟨hp, hn⟩ := flat_exhaust h hv hk hne heq
  have hik : A i k = -A k i := h.skew k i
  rw [hik, corr]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hn hlt i hi
    have h2 := hn hlt j hj
    rw [pos_of_nonpos (neg_nonpos.2 h1), pos_of_nonpos (neg_nonpos.2 h2)]; ring
  · have h1 := hp hgt i hi
    have h2 := hp hgt j hj
    rw [neg_neg, pos_of_nonpos h1, pos_of_nonpos h2]; ring

end Lemma1

/-! ### Lemma 2: the parity graph -/

lemma four_dvd_mul_of_even {x y : ℤ} (hx : Even x) (hy : Even y) : 4 ∣ x * y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by ring⟩

/-- **Parity graph invariance.** Mutation of an all-even matrix preserves every entry mod 4. -/
theorem mutate_emod_four {A : Mat n} (hA : AllEven A) (k i j : Fin n) :
    mutate k A i j % 4 = A i j % 4 := by
  rw [mutate_eq_gmutate, gmutate_apply]
  split_ifs
  · obtain ⟨r, hr⟩ := hA i j; rw [hr]; omega
  · rw [corr]
    obtain ⟨t₁, ht₁⟩ := four_dvd_mul_of_even (even_pos (hA i k)) (even_pos (hA k j))
    obtain ⟨t₂, ht₂⟩ := four_dvd_mul_of_even (even_pos (hA i k).neg) (even_pos (hA k j).neg)
    rw [ht₁, ht₂]; omega

theorem mutateSeq_emod_four {v : Vec n} :
    ∀ {ks : List (Fin n)} {A : Mat n}, Kst v A → FlatPath v ks A →
      ∀ i j, mutateSeq ks A i j % 4 = A i j % 4
  | [], _, _, _, _, _ => rfl
  | k :: ks, A, h, ⟨hk, hp⟩, i, j => by
    rw [mutateSeq_cons, mutateSeq_emod_four (h.mutate hk) hp, mutate_emod_four h.even]

/-- An entry `±2` is `2` mod 4. -/
lemma emod_four_of_abs_eq_two {x : ℤ} (h : |x| = 2) : x % 4 = 2 := by
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-! ### Theorem 1: flat steps at different weights commute; sorting -/

/-- If `B j k = 0` then the budget at `j` is unchanged by mutation at `k`. -/
lemma budget_mutate_of_zero {A : Mat n} {v : Vec n} {k j : Fin n} (hkj : k ≠ j) (h : A j k = 0) :
    budget (mutate k A) v j = budget A v j := by
  unfold budget
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mutate_eq_gmutate, gmutate_row_of_zero hkj h l]

/-- **Theorem 1 (step).** Consecutive flat steps at vertices of different weights have zero mutual entry,
commute, and stay flat in the other order. -/
theorem flat_comm {v : Vec n} {A : Mat n} {i j : Fin n} (h : Kst v A) (hv : ∀ i, 0 < v i)
    (hi : FlatAt v A i) (hj : FlatAt v (mutate i A) j) (hne : v i ≠ v j) :
    A i j = 0 ∧ FlatAt v A j ∧ FlatAt v (mutate j A) i ∧
      mutate j (mutate i A) = mutate i (mutate j A) := by
  have hij : i ≠ j := fun e => hne (e ▸ rfl)
  have h0 : A i j = 0 := by
    by_contra hc
    have h1 := flat_le_of_ne h hv hi hc
    have hc' : mutate i A j i ≠ 0 := by
      rw [mutate_apply_k_right, h.skew i j, neg_neg]; exact hc
    have h2 := flat_le_of_ne (h.mutate hi) hv hj hc'
    exact hne (le_antisymm h2 h1)
  have h0' : A j i = 0 := by rw [h.skew i j, h0, neg_zero]
  refine ⟨h0, ?_, ?_, ?_⟩
  · unfold FlatAt at hj ⊢; rw [← budget_mutate_of_zero hij h0']; exact hj
  · unfold FlatAt at hi ⊢; rw [budget_mutate_of_zero (Ne.symm hij) h0]; exact hi
  · exact gmutate_comm hij h0 h0'

/-- Insertion step of the weight sort. -/
theorem flat_insert {v : Vec n} (hv : ∀ i, 0 < v i) :
    ∀ (u : List (Fin n)) (A : Mat n) (k : Fin n), Kst v A → u.Pairwise (fun a b => v a ≤ v b) →
      FlatPath v u A → FlatAt v (mutateSeq u A) k →
      ∃ u' : List (Fin n), FlatPath v u' A ∧ mutateSeq u' A = mutate k (mutateSeq u A) ∧
        (∀ x ∈ u', x ∈ u ∨ x = k) ∧ u'.Pairwise (fun a b => v a ≤ v b) := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro A k _ _ _ hk
    exact ⟨[k], by simpa using hk, rfl, by simp, by simp⟩
  | append_singleton u₀ l ih =>
    intro A k hA hsort hpath hk
    rw [flatPath_append, flatPath_singleton] at hpath
    obtain ⟨hp₀, hl⟩ := hpath
    rw [mutateSeq_append, mutateSeq_cons, mutateSeq_nil] at hk
    have hsort₀ : u₀.Pairwise (fun a b => v a ≤ v b) := (List.pairwise_append.1 hsort).1
    have hle : ∀ x ∈ u₀, v x ≤ v l := fun x hx =>
      (List.pairwise_append.1 hsort).2.2 x hx l (by simp)
    by_cases hlk : v l ≤ v k
    · refine ⟨u₀ ++ [l] ++ [k], ?_, ?_, ?_, ?_⟩
      · rw [flatPath_append, flatPath_append, flatPath_singleton, flatPath_singleton, mutateSeq_append,
          mutateSeq_cons, mutateSeq_nil]
        exact ⟨⟨hp₀, hl⟩, hk⟩
      · rw [mutateSeq_append, mutateSeq_cons, mutateSeq_nil]
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl hx
        · simp at hx; exact Or.inr hx
      · rw [List.pairwise_append]
        refine ⟨hsort, by simp, fun x hx y hy => ?_⟩
        simp at hy; subst hy
        rcases List.mem_append.1 hx with hx | hx
        · exact (hle x hx).trans hlk
        · simp at hx; subst hx; exact hlk
    · push Not at hlk
      have hA₀ : Kst v (mutateSeq u₀ A) := hA.mutateSeq hp₀
      obtain ⟨-, hk₀, hl', hcomm⟩ := flat_comm hA₀ hv hl hk (ne_of_gt hlk)
      obtain ⟨u₀', hp', he', hmem', hsort'⟩ := ih A k hA hsort₀ hp₀ hk₀
      refine ⟨u₀' ++ [l], ?_, ?_, ?_, ?_⟩
      · rw [flatPath_append, flatPath_singleton, he']
        exact ⟨hp', hl'⟩
      · rw [mutateSeq_append, mutateSeq_cons, mutateSeq_nil, he', mutateSeq_append, mutateSeq_cons,
          mutateSeq_nil, hcomm]
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · rcases hmem' x hx with hx | hx
          · exact Or.inl (List.mem_append_left _ hx)
          · exact Or.inr hx
        · simp at hx; subst hx; exact Or.inl (by simp)
      · rw [List.pairwise_append]
        refine ⟨hsort', by simp, fun x hx y hy => ?_⟩
        simp at hy; subst hy
        rcases hmem' x hx with hx | hx
        · exact hle x hx
        · subst hx; exact hlk.le

/-- **Theorem 1 (sorting).** Every flat word can be replaced by a flat word sorted by weight, with the same end
matrix and letters among the original ones. -/
theorem flat_sort {v : Vec n} (hv : ∀ i, 0 < v i) :
    ∀ (w : List (Fin n)) (A : Mat n), Kst v A → FlatPath v w A →
      ∃ w' : List (Fin n), FlatPath v w' A ∧ mutateSeq w' A = mutateSeq w A ∧ (∀ x ∈ w', x ∈ w) ∧
        w'.Pairwise (fun a b => v a ≤ v b) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro A _ _; exact ⟨[], trivial, rfl, by simp, by simp⟩
  | append_singleton w₀ k ih =>
    intro A hA hpath
    rw [flatPath_append, flatPath_singleton] at hpath
    obtain ⟨hp₀, hk⟩ := hpath
    obtain ⟨w₀', hp', he, hmem, hsort⟩ := ih A hA hp₀
    rw [← he] at hk
    obtain ⟨u', hpu, heu, hmemu, hsortu⟩ := flat_insert hv w₀' A k hA hsort hp' hk
    refine ⟨u', hpu, ?_, ?_, hsortu⟩
    · rw [heu, he, mutateSeq_append, mutateSeq_cons, mutateSeq_nil]
    · intro x hx
      rcases hmemu x hx with hx | hx
      · exact List.mem_append_left _ (hmem x hx)
      · subst hx; simp

end KDescWeak
