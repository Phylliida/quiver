import QuiverMutation.SimpleDesc.EvictBitsOrcBTot

/-!
# LEVICT bit costs: the solver `gsolveB` on a system whose levels are bounded

Copies of `pivX_le`, `redX_le`, `backX_le` (`PhaseBitCostFold.lean`, whose import closure clashes with the eviction
files) and **`gsolveB_mx`**: if at every level of the recursion of `gsolve` on `(M₀, r₀)` the pivot exists and the
level is `StepB … B`, then `gsolveB` records at most `14 (k₀+1)² B`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

lemma sum_fin_le {m : ℕ} {f : Fin m → ℕ} {B : ℤ} (h : ∀ i, (f i : ℤ) ≤ B) : ((∑ i, f i : ℕ) : ℤ) ≤ m * B := by
  push_cast
  calc ∑ i, (f i : ℤ) ≤ ∑ _i : Fin m, B := sum_le_sum fun i _ => h i
    _ = m * B := by simp

lemma hq_le {q : ℚ} {B : ℤ} (h : RatB q B) : (hq q : ℤ) ≤ 2 * B := by
  unfold hq; push_cast
  linarith [h.1, h.2]

lemma val_gsolveBO (k : ℕ) (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ) : (gsolveB k M r).val = Affine.gsolve k M r := by
  rw [← BC.toC_val, toC_gsolveBO, val_gsolveC]

lemma pivX_le {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {B : ℤ} (h : ∀ j, RatB (M j 0) B) :
    ((∑ j, hq (M j 0) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 * B) :=
  sum_fin_le fun j => hq_le (h j)

lemma redX_le {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {r : Fin (k + 1) → ℚ} {i : Fin (k + 1)} {B : ℤ}
    (hB : 0 ≤ B) (hS : StepB M r i B) :
    (redX M r i : ℤ) ≤ 14 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * B)) := by
  obtain ⟨S1, S2, S3, -, -, -, -⟩ := hS
  have t1 : ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * (2 * B)) :=
    sum_fin_le fun j => sum_fin_le fun l => hq_le (S1 j l)
  have t2 : ((∑ j, hq (r j) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 * B) := sum_fin_le fun j => hq_le (S2 j)
  have t3 : ((∑ j : Fin k, (hq (M (i.succAbove j) 0 / M i 0) + hq (M (i.succAbove j) 0 / M i 0 * r i) +
      hq (r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i) +
      ∑ l : Fin k, (hq (M (i.succAbove j) 0 / M i 0 * M i l.succ) +
        hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ))) : ℕ) : ℤ) ≤
      (k : ℤ) * (6 * B + (k : ℤ) * (4 * B)) := by
    refine sum_fin_le fun j => ?_
    obtain ⟨a1, a2, a3, a4⟩ := S3 j
    have t4 : ((∑ l : Fin k, (hq (M (i.succAbove j) 0 / M i 0 * M i l.succ) +
        hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ)) : ℕ) : ℤ) ≤ (k : ℤ) * (4 * B) :=
      sum_fin_le fun l => by
        have b2 : (hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ) : ℤ) ≤ 2 * B :=
          hq_le (a4 l).2
        simp only [Nat.cast_add]; linarith [hq_le (a4 l).1]
    have b3 : (hq (r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i) : ℤ) ≤ 2 * B := hq_le a3
    simp only [Nat.cast_add]
    linarith [hq_le a1, hq_le a2]
  have e : (redX M r i : ℤ) = ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) + ((∑ j, hq (r j) : ℕ) : ℤ) +
      ((∑ j : Fin k, (hq (M (i.succAbove j) 0 / M i 0) + hq (M (i.succAbove j) 0 / M i 0 * r i) +
      hq (r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i) +
      ∑ l : Fin k, (hq (M (i.succAbove j) 0 / M i 0 * M i l.succ) +
        hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ))) : ℕ) : ℤ) := by
    simp only [redX, Nat.cast_add]
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  rw [e]
  rw [hk1] at t1 t2 ⊢
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hKB : (0 : ℤ) ≤ ((k : ℤ) + 1) * B := by positivity
  nlinarith

lemma backX_le {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {r : Fin (k + 1) → ℚ} {i : Fin (k + 1)} {B : ℤ}
    (hB : 0 ≤ B) (hS : StepB M r i B) :
    (backX M r i (Affine.gsolve k (redM M i) (redR M r i)) : ℤ) ≤
      14 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * B)) := by
  obtain ⟨S1, S2, -, S4, S5, S6, -⟩ := hS
  set x' := Affine.gsolve k (redM M i) (redR M r i)
  have t1 : ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * (2 * B)) :=
    sum_fin_le fun j => sum_fin_le fun l => hq_le (S1 j l)
  have t2 : ((∑ j, hq (r j) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 * B) := sum_fin_le fun j => hq_le (S2 j)
  have t3 : ((∑ l, (hq (x' l) + hq (M i l.succ * x' l)) : ℕ) : ℤ) ≤ (k : ℤ) * (4 * B) :=
    sum_fin_le fun l => by simp only [Nat.cast_add]; linarith [hq_le (S4 l).1, hq_le (S4 l).2]
  have t4 : ((∑ t : Fin (k + 1),
      (hq (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l) +
        hq (r i - ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l)) : ℕ) : ℤ) ≤
      ((k + 1 : ℕ) : ℤ) * (4 * B) :=
    sum_fin_le fun t => by
      simp only [Nat.cast_add]
      linarith [hq_le (S5 (Finset.univ.filter (fun l : Fin k => l.val < t.val))).1,
        hq_le (S5 (Finset.univ.filter (fun l : Fin k => l.val < t.val))).2]
  have t5 := hq_le S6
  have e : (backX M r i x' : ℤ) = ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) + ((∑ j, hq (r j) : ℕ) : ℤ) +
      ((∑ l, (hq (x' l) + hq (M i l.succ * x' l)) : ℕ) : ℤ) +
      ((∑ t : Fin (k + 1),
      (hq (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l) +
        hq (r i - ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l)) : ℕ) : ℤ) +
      (hq ((r i - ∑ l, M i l.succ * x' l) / M i 0) : ℤ) := by
    simp only [backX, Nat.cast_add]
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  rw [e]
  rw [hk1] at t1 t2 t4 ⊢
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hKB : (0 : ℤ) ≤ ((k : ℤ) + 1) * B := by positivity
  nlinarith

/-- **The solver records at most `14 (k₀+1)² B`** if every level of the recursion has a pivot and is `StepB … B`. -/
lemma gsolveB_mx {k₀ : ℕ} {M₀ : Fin k₀ → Fin k₀ → ℚ} {r₀ : Fin k₀ → ℚ} {B : ℤ} (hB : 0 ≤ B)
    (hS : ∀ (k' : ℕ) (M : Fin (k' + 1) → Fin (k' + 1) → ℚ) (r : Fin (k' + 1) → ℚ), GLevel M₀ r₀ (k' + 1) M r →
      (∃ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i) ∧
      ∀ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i → StepB M r i B) :
    ∀ (k' : ℕ) (M : Fin k' → Fin k' → ℚ) (r : Fin k' → ℚ), GLevel M₀ r₀ k' M r → k' ≤ k₀ →
      ((gsolveB k' M r).mx : ℤ) ≤ 14 * (((k₀ + 1 : ℕ) : ℤ) * (((k₀ + 1 : ℕ) : ℤ) * B))
  | 0, _, _, _, _ => by simp only [gsolveB, BC.mx_pure, Nat.cast_zero]; positivity
  | k' + 1, M, r, hl, hk => by
    obtain ⟨⟨i0, hi0⟩, hSB⟩ := hS k' M r hl
    have hS0 := hSB i0 hi0
    have hk1 : (((k' + 1 : ℕ) : ℤ)) ≤ ((k₀ + 1 : ℕ) : ℤ) := by push_cast; omega
    have hk0 : (0 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) := by positivity
    have hmono : 14 * (((k' + 1 : ℕ) : ℤ) * (((k' + 1 : ℕ) : ℤ) * B)) ≤
        14 * (((k₀ + 1 : ℕ) : ℤ) * (((k₀ + 1 : ℕ) : ℤ) * B)) := by
      have : ((k' + 1 : ℕ) : ℤ) * B ≤ ((k₀ + 1 : ℕ) : ℤ) * B := mul_le_mul_of_nonneg_right hk1 hB
      have h2 : ((k' + 1 : ℕ) : ℤ) * (((k' + 1 : ℕ) : ℤ) * B) ≤ ((k₀ + 1 : ℕ) : ℤ) * (((k₀ + 1 : ℕ) : ℤ) * B) :=
        mul_le_mul hk1 this (by positivity) (by positivity)
      linarith
    have hpiv : ((∑ j, hq (M j 0) : ℕ) : ℤ) ≤ 14 * (((k' + 1 : ℕ) : ℤ) * (((k' + 1 : ℕ) : ℤ) * B)) := by
      have h1 := pivX_le (k := k') (fun j => hS0.1 j 0)
      have h1' : (1 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) := by push_cast; linarith [(Nat.cast_nonneg k' : (0 : ℤ) ≤ k')]
      have : (0 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) * B := by positivity
      nlinarith
    simp only [gsolveB, BC.mx_bind, mx_btick]
    push_cast
    refine max_le (by exact_mod_cast le_trans hpiv hmono) ?_
    rw [hi0]
    simp only [BC.mx_bind, mx_btick, BC.mx_pure]
    push_cast
    refine max_le (le_trans (redX_le hB hS0) hmono) (max_le ?_ (max_le ?_ (by positivity)))
    · exact gsolveB_mx hB hS k' _ _ (GLevel.step hl hi0) (by omega)
    · rw [val_gsolveBO]
      exact le_trans (backX_le hB hS0) hmono

end QuiverMutation.SimpleDesc.EvictSort5
