import Mathlib

/-!
# The persistence argument of Lemma 9 (P6 proof, §5.1)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §5.1, first paragraph of the proof of Lemma 9.

Sites carry blocks `blk : S → κ`; the magnitudes `A` vanish within a block and are `≥ 2` between
blocks. Firing a set `U` inside one block negates `x` on `U` and adds `Σ_{a ∈ U} A_{ab} x_a` elsewhere
((9)). `Persist x k`: every entry outside block `k` is positive and at least the total negative mass
of block `k`. `persist_step`: firing a nonempty set in another block `k'` gives `Persist · k'`.
-/

namespace CounterSim

variable {S κ : Type*} [Fintype S] [DecidableEq S] [DecidableEq κ]

/-- Firing a set of sites on one average row ((9)). -/
def fireA (A : S → S → ℤ) (U : Finset S) (x : S → ℤ) : S → ℤ := fun b =>
  if b ∈ U then -x b else x b + ∑ a ∈ U, A a b * x a

/-- Total magnitude of the negative entries of block `k`. -/
def negMass (blk : S → κ) (x : S → ℤ) (k : κ) : ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a => blk a = k), max 0 (-x a)

/-- The persistent condition after a syllable over block `k`. -/
def Persist (blk : S → κ) (x : S → ℤ) (k : κ) : Prop :=
  ∀ b, blk b ≠ k → 0 < x b ∧ negMass blk x k ≤ x b

lemma negMass_nonneg (blk : S → κ) (x : S → ℤ) (k : κ) : 0 ≤ negMass blk x k :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

lemma neg_le_negMass (blk : S → κ) (x : S → ℤ) (b : S) : -x b ≤ negMass blk x (blk b) := by
  have h := Finset.single_le_sum (f := fun a => max 0 (-x a)) (fun _ _ => le_max_left _ _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩ : b ∈ Finset.univ.filter (fun a => blk a = blk b))
  exact (le_max_right _ _).trans h

/-- **Persistence (Lemma 9).** -/
theorem persist_step (blk : S → κ) (A : S → S → ℤ) (hA0 : ∀ a b, blk a = blk b → A a b = 0)
    (hA2 : ∀ a b, blk a ≠ blk b → 2 ≤ A a b) {x : S → ℤ} {k k' : κ} (hP : Persist blk x k)
    (hk : k' ≠ k) {U : Finset S} (hU : U.Nonempty) (hUk : ∀ a ∈ U, blk a = k') :
    Persist blk (fireA A U x) k' := by
  set T0 := ∑ a ∈ U, x a with hT0
  have hpos : ∀ a ∈ U, 0 < x a ∧ negMass blk x k ≤ x a := fun a ha =>
    hP a (by rw [hUk a ha]; exact hk)
  obtain ⟨a0, ha0⟩ := hU
  have hT0ge : x a0 ≤ T0 := Finset.single_le_sum (fun a ha => (hpos a ha).1.le) ha0
  -- the new negative mass of block `k'` is `T0`
  have hneg : negMass blk (fireA A U x) k' = T0 := by
    unfold negMass
    rw [hT0, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun a => blk a = k'))
      (fun a => a ∈ U)]
    have h1 : (Finset.univ.filter (fun a => blk a = k')).filter (fun a => a ∈ U) = U := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hUk a h, h⟩⟩
    rw [h1]
    have h2 : ∑ a ∈ (Finset.univ.filter (fun a => blk a = k')).filter (fun a => a ∉ U),
        max 0 (-fireA A U x a) = 0 := by
      refine Finset.sum_eq_zero (fun a ha => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hx : fireA A U x a = x a := by
        unfold fireA
        rw [if_neg ha.2, Finset.sum_eq_zero (fun c hc => by rw [hA0 c a (by rw [hUk c hc, ha.1]),
          zero_mul]), add_zero]
      rw [hx]
      have := (hP a (by rw [ha.1]; exact hk)).1
      exact max_eq_left (by linarith)
    rw [h2, add_zero]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    unfold fireA; rw [if_pos ha, neg_neg]
    exact max_eq_right (hpos a ha).1.le
  intro b hb
  rw [hneg]
  have hbU : b ∉ U := fun h => hb (hUk b h)
  have hsum : 2 * T0 ≤ ∑ a ∈ U, A a b * x a := by
    rw [hT0, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_right
      (hA2 a b (by rw [hUk a ha]; exact Ne.symm hb)) (hpos a ha).1.le)
  have hxb : -negMass blk x k ≤ x b := by
    by_cases hbk : blk b = k
    · have := neg_le_negMass blk x b; rw [hbk] at this; linarith
    · have := hP b hbk; linarith [negMass_nonneg blk x k]
  have hD : negMass blk x k ≤ T0 := (hpos a0 ha0).2.trans hT0ge
  have hT0pos : 0 < T0 := lt_of_lt_of_le (hpos a0 ha0).1 hT0ge
  unfold fireA
  rw [if_neg hbU]
  constructor <;> linarith

/-- Fire a list of syllables `(block, set)`, left to right. -/
def fireAs (A : S → S → ℤ) : List (κ × Finset S) → (S → ℤ) → (S → ℤ)
  | [], x => x
  | (_, U) :: R, x => fireAs A R (fireA A U x)

/-- A syllable list continuing after a syllable over `k`: nonempty sets inside their blocks,
consecutive blocks distinct. -/
def SylOK (blk : S → κ) : κ → List (κ × Finset S) → Prop
  | _, [] => True
  | k, (k', U) :: R => k' ≠ k ∧ U.Nonempty ∧ (∀ a ∈ U, blk a = k') ∧ SylOK blk k' R

/-- Persistence along a syllable list. -/
theorem persist_list (blk : S → κ) (A : S → S → ℤ) (hA0 : ∀ a b, blk a = blk b → A a b = 0)
    (hA2 : ∀ a b, blk a ≠ blk b → 2 ≤ A a b) :
    ∀ (R : List (κ × Finset S)) (k : κ) (x : S → ℤ), SylOK blk k R → Persist blk x k →
      ∃ k', Persist blk (fireAs A R x) k'
  | [], k, x, _, hP => ⟨k, hP⟩
  | (k', U) :: R, k, x, ⟨hk, hU, hUk, hR⟩, hP =>
    persist_list blk A hA0 hA2 R k' _ hR (persist_step blk A hA0 hA2 hP hk hU hUk)

lemma fireA_neg (A : S → S → ℤ) (U : Finset S) (x : S → ℤ) :
    fireA A U (fun b => -x b) = fun b => -fireA A U x b := by
  funext b; unfold fireA; split_ifs
  · rfl
  · rw [neg_add, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl (fun a _ => by ring)

lemma fireAs_neg (A : S → S → ℤ) : ∀ (R : List (κ × Finset S)) (x : S → ℤ),
    fireAs A R (fun b => -x b) = fun b => -fireAs A R x b
  | [], _ => rfl
  | (_, U) :: R, x => by simp only [fireAs]; rw [fireA_neg, fireAs_neg A R]

/-- The endpoint contradiction: after persistence, a whole other block is strictly positive. -/
lemma persist_block_pos {blk : S → κ} {x : S → ℤ} {k : κ} (hP : Persist blk x k) {k0 : κ}
    (hk0 : k0 ≠ k) (b : S) (hb : blk b = k0) : 0 < x b :=
  (hP b (by rw [hb]; exact hk0)).1

end CounterSim
