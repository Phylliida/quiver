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

/-- **Theorem 0.3, item 4 (heights).** Along a run all heights stay in `[1, max h₀]`. -/
lemma heights_range {τ : ℕ} (hτ : τ ≤ L) (j : Fin n) : 1 ≤ h τ j ∧ h τ j ≤ h 0 j :=
  ⟨(R.inv τ hτ).2 j, R.heights_anti (Nat.zero_le τ) hτ j⟩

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

lemma Mk_free_le (n : ℕ) : Mk n (Kc n) (Kc n) ≤ 41667 * ((n : ℤ) + 1) ^ 10 := by
  have hm : (1 : ℤ) ≤ (n : ℤ) + 1 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; linarith
  have hn : (n : ℤ) ≤ (n : ℤ) + 1 := by linarith
  have hp : ∀ a b : ℕ, a ≤ b → ((n : ℤ) + 1) ^ a ≤ ((n : ℤ) + 1) ^ b := fun a b h => pow_le_pow_right₀ hm h
  have hm3 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 3 := one_le_pow₀ hm
  have hK3 : Kc n ≤ 3 * ((n : ℤ) + 1) ^ 3 := by unfold Kc; linarith
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hK0 : (0 : ℤ) ≤ Kc n := by unfold Kc; positivity
  have hK1 : Kc n + 1 ≤ 4 * ((n : ℤ) + 1) ^ 3 := by unfold Kc; linarith
  have hm0 : (0 : ℤ) ≤ (n : ℤ) + 1 := by linarith
  set m : ℤ := (n : ℤ) + 1 with hmdef
  unfold Mk
  have e1 : 4 * (2310 * (n : ℤ) + (n : ℤ) ^ 2) * (Kc n + 1) ≤ 36976 * m ^ 10 := by
    have hA : 2310 * (n : ℤ) + (n : ℤ) ^ 2 ≤ 2311 * m ^ 2 := by nlinarith
    have hA0 : 0 ≤ 2310 * (n : ℤ) + (n : ℤ) ^ 2 := by positivity
    have := mul_le_mul hA hK1 (by linarith) (by positivity)
    have h5 := hp 5 10 (by norm_num)
    have e : 2311 * m ^ 2 * (4 * m ^ 3) = 9244 * m ^ 5 := by ring
    nlinarith
  have hK2 : Kc n ^ 2 ≤ (3 * m ^ 3) ^ 2 := pow_le_pow_left₀ hK0 hK3 2
  have e2 : 278 * (n : ℤ) * Kc n ^ 2 ≤ 2502 * m ^ 10 := by
    have := mul_le_mul (show 278 * (n : ℤ) ≤ 278 * m by linarith) hK2 (by positivity) (by positivity)
    have h7 := hp 7 10 (by norm_num)
    have e : 278 * m * (3 * m ^ 3) ^ 2 = 2502 * m ^ 7 := by ring
    nlinarith
  have e3 : 81 * Kc n * (n : ℤ) * Kc n ^ 2 ≤ 2187 * m ^ 10 := by
    have h1 : 81 * Kc n * (n : ℤ) ≤ 81 * (3 * m ^ 3) * m :=
      mul_le_mul (by linarith) hn hn0 (by positivity)
    have := mul_le_mul h1 hK2 (by positivity) (by positivity)
    have e : 81 * (3 * m ^ 3) * m * (3 * m ^ 3) ^ 2 = 2187 * m ^ 10 := by ring
    linarith
  have e4 : (2 : ℤ) ≤ 2 * m ^ 10 := by have := one_le_pow₀ (n := 10) hm; linarith
  linarith

lemma Bst_free_le (n Z : ℕ) (hZ : 1 ≤ Z) :
    Bst n Z (Kc n) (Kc n) ≤ 625010 * ((n : ℤ) + 1) ^ 13 * Z := by
  have hm : (1 : ℤ) ≤ (n : ℤ) + 1 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; linarith
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hz : (1 : ℤ) ≤ Z := by exact_mod_cast hZ
  have hMk := Mk_free_le n
  have hMk0 : 0 ≤ Mk n (Kc n) (Kc n) := by
    unfold Mk Kc; positivity
  unfold Bst
  have h1 : 4 * (n : ℤ) ^ 2 + 1 ≤ 5 * ((n : ℤ) + 1) ^ 2 := by nlinarith
  have hA : 3 * (n : ℤ) * Z ≤ 3 * ((n : ℤ) + 1) * Z := by nlinarith
  have hA0 : 0 ≤ 3 * (n : ℤ) * Z := by positivity
  have h2' : 3 * (n : ℤ) * Z * Mk n (Kc n) (Kc n) ≤ 3 * ((n : ℤ) + 1) * Z * (41667 * ((n : ℤ) + 1) ^ 10) :=
    mul_le_mul hA hMk hMk0 (by positivity)
  have h11 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 11 * Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hz
  have e : 3 * ((n : ℤ) + 1) * Z * (41667 * ((n : ℤ) + 1) ^ 10) = 125001 * (((n : ℤ) + 1) ^ 11 * Z) := by ring
  have h2 : 3 * (n : ℤ) * Z * Mk n (Kc n) (Kc n) + 1 ≤ 125002 * (((n : ℤ) + 1) ^ 11 * Z) := by linarith
  have h20 : 0 ≤ 3 * (n : ℤ) * Z * Mk n (Kc n) (Kc n) + 1 := by positivity
  have := mul_le_mul h1 h2 h20 (by positivity)
  have e2 : 5 * ((n : ℤ) + 1) ^ 2 * (125002 * (((n : ℤ) + 1) ^ 11 * Z)) = 625010 * ((n : ℤ) + 1) ^ 13 * Z := by
    ring
  linarith

set_option maxHeartbeats 2000000 in
/-- **`O(n¹⁵ Z²)`.** The classification-free bound is at most `10⁷ (n+1)¹⁵ Z²` (for `Z ≥ 1`). -/
theorem Nbound_free_le (n Z : ℕ) (hZ : 1 ≤ Z) :
    Nbound n Z (Kc n) (Kc n) ≤ 10000000 * ((n : ℤ) + 1) ^ 15 * (Z : ℤ) ^ 2 := by
  have hm : (1 : ℤ) ≤ (n : ℤ) + 1 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; linarith
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hz : (1 : ℤ) ≤ Z := by exact_mod_cast hZ
  have hB := Bst_free_le n Z hZ
  have hMk0 : 0 ≤ Mk n (Kc n) (Kc n) := by unfold Mk Kc; positivity
  have hB0 : 0 ≤ Bst n Z (Kc n) (Kc n) := by
    unfold Bst
    have h3 : (0 : ℤ) ≤ 3 * (n : ℤ) * (Z : ℤ) := by positivity
    have := mul_nonneg h3 hMk0
    have h4 : (0 : ℤ) ≤ 4 * (n : ℤ) ^ 2 + 1 := by positivity
    exact mul_nonneg h4 (by linarith)
  unfold Nbound
  have h3 : 1 + 4 * (n : ℤ) * Z + (4 * (n : ℤ) * Z + 1) * (n + 1) ≤ 10 * (((n : ℤ) + 1) ^ 2 * Z) := by
    nlinarith
  have h4 := mul_le_mul h3 hB hB0 (by positivity)
  have e : 10 * (((n : ℤ) + 1) ^ 2 * Z) * (625010 * ((n : ℤ) + 1) ^ 13 * Z) =
      6250100 * (((n : ℤ) + 1) ^ 15 * Z ^ 2) := by ring
  have a1 : (n : ℤ) ≤ ((n : ℤ) + 1) ^ 15 := by
    have := pow_le_pow_right₀ hm (show 1 ≤ 15 by norm_num); simp at this; linarith
  have a2 : (Z : ℤ) ≤ (Z : ℤ) ^ 2 := by nlinarith
  have h5 : (n : ℤ) * Z ≤ ((n : ℤ) + 1) ^ 15 * Z ^ 2 := mul_le_mul a1 a2 (by positivity) (by positivity)
  have h6 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 15 * Z ^ 2 := by positivity
  have e2 : (10000000 : ℤ) * ((n : ℤ) + 1) ^ 15 * Z ^ 2 = 10000000 * (((n : ℤ) + 1) ^ 15 * Z ^ 2) := by ring
  rw [e2]
  linarith

/-- **SDESC terminates within `10⁷ (n+1)¹⁵ Z² + 1` updates** (classification-free, `|h₀ j| < 2^Z`, `Z ≥ 1`). -/
theorem descend_terminates_free_poly {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Z : ℕ}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) :
    descend (Cfg.free n) U h₀ (10000000 * (n + 1) ^ 15 * Z ^ 2 + 1) ≠ .outOfFuel := by
  refine descend_terminates_free hU hZ ?_
  have := Nbound_free_le n Z hZ1
  push_cast
  linarith

end QuiverMutation.SimpleDesc
