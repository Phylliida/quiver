import QuiverMutation.SimpleDesc.EvictCostBound

/-!
# LEVICT costs: headline (`LEVICT-PROOF.md` §8.3, Corollary 8.2 with the coordinator's formulation)

At the standard fuels (`evFuel n Z`, `outerFuel n Z`) and budgets (`2²⁵n³Z` events, `2²⁸n³Z` admissions):
* `descendEvKC_val_std`: on **every** input the costed run computes `descendEvK` (value equality);
* `descendEvKC_cost_le`: on **every** input it costs at most `2⁴⁹·(⌊log₂ n⌋ + 1)·n⁴·Z` unit steps (`1 ≤ n`, `1 ≤ Z`);
* `descendEvK_valid` (`EvictCostRule.lean`): on valid inputs `descendEvK = descendEv`.

The logarithmic factor comes only from `descendEv`'s fixed least-positive-label order in the PD replay (a tournament
tree, `O(log m)` per firing) and from comparison-sorting the affine folds (no incidence limit); an exact `O(n⁴Z)` for a
rule equal to `descendEv` would need an `O(1)`-amortized least-first structure (coordinator decision 2026-12-23).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

lemma admGood_evFuel (n Z : ℕ) : AdmGood (evFuel n Z) n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [evFuel]

/-- **Value equality on every input** at the standard fuels. -/
theorem descendEvKC_val_std (U : Mat n) (h₀ : Vec n) (Z : ℕ) :
    (descendEvKC (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)).val =
      descendEvK (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) :=
  descendEvKC_val (admGood_evFuel n Z) rfl U h₀ _ _ _

/-- **Every-input cost bound** at the standard fuels: `≤ 2⁴⁹ (⌊log₂ n⌋ + 1) n⁴ Z`. -/
theorem descendEvKC_cost_le (hn : 1 ≤ n) {Z : ℕ} (hZ : 1 ≤ Z) (U : Mat n) (h₀ : Vec n) :
    (descendEvKC (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)).cost ≤
      2 ^ 49 * (Nat.log 2 n + 1) * n ^ 4 * Z := by
  have hc := descendEvKC_cost hn (admGood_evFuel n Z) rfl U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z)
    (2 ^ 28 * n ^ 3 * Z)
  set b := Nat.log 2 n + 1 with hb
  have hb1 : 1 ≤ b := by omega
  have hcl : Nat.clog 2 n ≤ b := EvictSort5.clog_le_log_succ n
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hnb : n ≤ n * b := by nlinarith
  have hn2b : n ^ 2 ≤ n ^ 2 * b := by nlinarith
  have hK : Kor n ≤ 800000 * (n * b) := by
    unfold Kor EvictSort5.sort5K; nlinarith
  have hX : Xend n (evFuel n Z) ≤ 48400 * (n ^ 2 * b) := by
    unfold Xend; simp only [evFuel]
    have h1 : 5 * Nat.clog 2 n + 23 ≤ 28 * b := by omega
    have h2 : (4 * n ^ 2 + 1) * (5 * Nat.clog 2 n + 23) ≤ (5 * n ^ 2) * (28 * b) :=
      Nat.mul_le_mul (by nlinarith) h1
    nlinarith
  have hQ : Qit n (evFuel n Z) ≤ 2 ^ 20 * (n ^ 2 * b) := by
    unfold Qit; nlinarith
  have hF : outerFuel n Z ≤ 64 * (n ^ 2 * Z) := by
    unfold outerFuel; nlinarith
  have hA : Aa n ≤ 2 ^ 20 * (n * b) := by unfold Aa; nlinarith
  have hE : Ae n ≤ 2 ^ 15 * n := by unfold Ae; nlinarith
  have t1 : outerFuel n Z * Qit n (evFuel n Z) ≤ 2 ^ 26 * (n ^ 4 * Z * b) := by
    calc outerFuel n Z * Qit n (evFuel n Z) ≤ (64 * (n ^ 2 * Z)) * (2 ^ 20 * (n ^ 2 * b)) := Nat.mul_le_mul hF hQ
      _ = 2 ^ 26 * (n ^ 4 * Z * b) := by ring
  have t2 : Aa n * (2 ^ 28 * n ^ 3 * Z) ≤ 2 ^ 48 * (n ^ 4 * Z * b) := by
    calc Aa n * (2 ^ 28 * n ^ 3 * Z) ≤ (2 ^ 20 * (n * b)) * (2 ^ 28 * n ^ 3 * Z) := Nat.mul_le_mul_right _ hA
      _ = 2 ^ 48 * (n ^ 4 * Z * b) := by ring
  have t3 : Ae n * (2 ^ 25 * n ^ 3 * Z) ≤ 2 ^ 40 * (n ^ 4 * Z * b) := by
    calc Ae n * (2 ^ 25 * n ^ 3 * Z) ≤ (2 ^ 15 * n) * (2 ^ 25 * n ^ 3 * Z) := Nat.mul_le_mul_right _ hE
      _ = 2 ^ 40 * (n ^ 4 * Z) := by ring
      _ ≤ 2 ^ 40 * (n ^ 4 * Z * b) := Nat.mul_le_mul_left _ (by nlinarith)
  have t4 : 2 * n + 2 + (4 * n ^ 3 + 2 * n ^ 2) ≤ 16 * (n ^ 4 * Z * b) := by
    have hp : 0 < n := by omega
    have a1 : n ^ 1 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have a2 : n ^ 0 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have a3 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have a4 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
    have h4 : n ^ 4 ≤ n ^ 4 * Z * b := by
      have : 1 ≤ Z * b := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc n ^ 4 = n ^ 4 * 1 := by ring
        _ ≤ n ^ 4 * (Z * b) := Nat.mul_le_mul_left _ this
        _ = n ^ 4 * Z * b := by ring
    simp only [pow_one, pow_zero] at a1 a2
    omega
  have e : 2 ^ 49 * b * n ^ 4 * Z = 2 ^ 49 * (n ^ 4 * Z * b) := by ring
  rw [e]
  omega

end QuiverMutation.SimpleDesc.Evict
