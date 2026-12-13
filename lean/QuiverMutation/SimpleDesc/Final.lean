import QuiverMutation.SimpleDesc.Bridge2
import QuiverMutation.SimpleDesc.Sound

/-!
# SDESC: termination and the update bound (Theorem 0.3, item 1)

`SDESC-PROOF.md` §9. For a rule `κ` whose constants dominate the null vectors of affine blocks (`AffBound n κ μ`:
`‖d‖₁ ≤ K`, `‖d‖₁ ≤ CAP + 1`, entries `≤ μ`) and heights `|h₀ j| < 2^Z`:

* `Run.length_bound`: every run has at most `Nbound n Z K μ` steps;
* `descend_terminates`: `descend κ U h₀ N ≠ outOfFuel` for `N > Nbound n Z K μ`;
* `descend_terminates_free`: the classification-free instance `K = μ = 2(n+1)³ + 1` (`affBound_free`).

`Nbound n Z K μ = 4nZ + (1 + 4nZ + (4nZ + 1)(n + 1)) · (4n² + 1)(3nZ·Mk n K μ + 1)` with
`Mk n K μ = 2 + 4(2310n + n²)(K + 1) + 278nK² + 81μnK²`; for `K = μ = 2(n+1)³ + 1` this is `O(n¹⁵ Z²)`, and for
`K = O(n)`, `μ = O(1)` (affine classification) it is `O(n⁸ Z²)`.
-/

namespace QuiverMutation.SimpleDesc

open Finset Matrix

variable {n : ℕ} {κ : Cfg}

/-- The stretch bound. -/
def Bst (n Z : ℕ) (K μ : ℤ) : ℤ := (4 * n ^ 2 + 1) * (3 * n * Z * Mk n K μ + 1)

/-- **The update bound** `N(n, Z, K, μ)`. -/
def Nbound (n Z : ℕ) (K μ : ℤ) : ℤ :=
  4 * n * Z + (1 + 4 * n * Z + (4 * n * Z + 1) * (n + 1)) * Bst n Z K μ

lemma bin_lt_four {v : ℤ} {Z : ℕ} (hv : 1 ≤ v) (hZ : v < 2 ^ Z) : bin v < 4 * Z := by
  unfold bin
  have h0 : v.toNat ^ 4 ≠ 0 := pow_ne_zero _ (by omega)
  refine Nat.log_lt_of_lt_pow h0 ?_
  have h1 : v.toNat < 2 ^ Z := by
    have : ((v.toNat : ℕ) : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; exact hZ
    exact_mod_cast this
  calc v.toNat ^ 4 < (2 ^ Z) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
    _ = 2 ^ (4 * Z) := by rw [← pow_mul, mul_comm]

namespace Run

variable {E : ℕ → Mat n} {h : ℕ → Vec n} {M : ℕ → Mat n} {L : ℕ} (R : Run κ E h M L)
include R

lemma heights_anti {τ τ' : ℕ} (h1 : τ ≤ τ') (h2 : τ' ≤ L) (c : Fin n) : h τ' c ≤ h τ c := by
  induction τ', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ τ' hτ ih =>
    obtain ⟨x, y, hc⟩ := R.pair τ' (by omega)
    exact ((R.heights (by omega) hc).1 c).trans (ih (by omega))

/-- **Theorem 0.3, item 1 (runs).** Every run has at most `Nbound n Z K μ` steps. -/
theorem length_bound {μ : ℤ} (hAB : AffBound n κ μ) (hK : 1 ≤ κ.K) (hμ : 1 ≤ μ) {Z : ℕ}
    (hZ : ∀ j, h 0 j < 2 ^ Z) : (L : ℤ) ≤ Nbound n Z κ.K μ := by
  have hB0 : 0 ≤ Bst n Z κ.K μ := by
    unfold Bst Mk
    have : (0 : ℤ) ≤ μ := by omega
    positivity
  set B := (Bst n Z κ.K μ).toNat
  have hBc : (B : ℤ) = Bst n Z κ.K μ := Int.toNat_of_nonneg hB0
  have hstr : ∀ α β, β ≤ L → α < β → IsStretch E h α β → β - α ≤ B := by
    intro α β hβ hαβ hst
    obtain ⟨x₀, y, hc⟩ := R.pair α (by omega)
    have hSF := R.stretch_SF hAB hβ hαβ hst hc
    have hZ' : (stretchSD κ E h α y).H 0 < 2 ^ Z := by
      show h (α + 0) y < 2 ^ Z
      exact lt_of_le_of_lt (R.heights_anti (Nat.zero_le _) (by omega) y) (hZ y)
    have := hSF.stretch_bound hZ' hμ hK
    simp only [Fintype.card_fin] at this
    have hle : (((β - α : ℕ)) : ℤ) ≤ B := by
      rw [hBc]; unfold Bst; convert this using 2
    exact_mod_cast hle
  have hlen := R.length_le hstr
  -- `Φ ≤ 4nZ`
  have hΦ : Phi (h 0) ≤ 4 * n * Z := by
    unfold Phi
    calc ∑ s, bin (h 0 s) ≤ ∑ _s : Fin n, 4 * Z :=
          Finset.sum_le_sum fun s _ => (bin_lt_four (R.pos0 s) (hZ s)).le
      _ = 4 * n * Z := by simp; ring
  have hlenZ : (L : ℤ) ≤ Phi (h 0) + (1 + Phi (h 0) + (Phi (h 0) + 1) * (n + 1)) * (B : ℤ) := by
    exact_mod_cast hlen
  have hΦZ : (Phi (h 0) : ℤ) ≤ 4 * n * Z := by exact_mod_cast hΦ
  have hΦ0 : (0 : ℤ) ≤ Phi (h 0) := Nat.cast_nonneg _
  unfold Nbound
  rw [← hBc]
  have hB' : (0 : ℤ) ≤ B := Nat.cast_nonneg _
  have : (1 + (Phi (h 0) : ℤ) + ((Phi (h 0) : ℤ) + 1) * (n + 1)) * B ≤
      (1 + 4 * n * Z + (4 * n * Z + 1) * (n + 1)) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB'
    have : ((Phi (h 0) : ℤ) + 1) * (n + 1) ≤ (4 * n * Z + 1) * (n + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  linarith

end Run

/-- **SDESC terminates (Theorem 0.3, item 1).** If `AffBound n κ μ` holds and all initial heights satisfy
`|h₀ j| < 2^Z`, the loop needs at most `Nbound n Z K μ` updates: with more fuel it never runs out. -/
theorem descend_terminates {μ : ℤ} (hAB : AffBound n κ μ) (hK : 1 ≤ κ.K) (hμ : 1 ≤ μ) {U : Mat n}
    (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {N : ℕ}
    (hN : Nbound n Z κ.K μ < N) : descend κ U h₀ N ≠ .outOfFuel := by
  unfold descend
  split_ifs with hz
  · simp
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj; apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  intro hl
  have hF := finv_init hU h0
  obtain ⟨E, h, M, R, hE0, hh0⟩ := run_of_loop N _ _ (hF.unitDiag hU) hF.pos hl
  have hZ' : ∀ j, h 0 j < 2 ^ Z := by
    intro j
    rw [hh0]
    simp only [signMat, vecMul_diagonal]
    have := hZ j
    split_ifs with hj
    · rw [abs_of_neg hj] at this; linarith
    · rw [abs_of_nonneg (by omega)] at this; linarith
  have := R.length_bound hAB hK hμ hZ'
  omega

/-- **The classification-free instance**: `K = μ = 2(n+1)³ + 1`, `CAP = 2(n+1)³`. -/
theorem descend_terminates_free {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Z : ℕ}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) {N : ℕ} (hN : Nbound n Z (Kc n) (Kc n) < N) :
    descend (Cfg.free n) U h₀ N ≠ .outOfFuel := by
  have hK : 1 ≤ Kc n := by
    unfold Kc; have : (0 : ℤ) ≤ 2 * ((n : ℤ) + 1) ^ 3 := by positivity
    linarith
  exact descend_terminates (affBound_free n) hK hK hU hZ hN

end QuiverMutation.SimpleDesc
