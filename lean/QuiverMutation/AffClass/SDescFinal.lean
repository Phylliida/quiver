import QuiverMutation.AffClass.SDesc
import QuiverMutation.SimpleDesc.Final

/-!
# AFFCLASS → SDESC: the `O(n⁸ Z²)` update bound

`descend_terminates_cls`: the SDESC loop with the classification constants `K = CAP = 2n + 12`, `μ = 6`
(`affBound_cls`) needs at most `Nbound n Z (2n+12) 6` updates (`SimpleDesc.descend_terminates`), and
`Nbound_cls_le`: `Nbound n Z (2n+12) 6 ≤ 4·10⁷ (n+1)⁸ Z²` for `Z ≥ 1` — the `O(n⁸ Z²)` bound of
`SDESC-PROOF.md` §11.
-/

namespace QuiverMutation.AffClass

open Finset Matrix UGFinite SimpleDesc

/-- **SDESC terminates with the classification constants** `K = CAP = 2n + 12`, `μ = 6`. -/
theorem descend_terminates_cls {n : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Z : ℕ}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) {N : ℕ} (hN : Nbound n Z (2 * n + 12) 6 < N) :
    descend (cfgCls n) U h₀ N ≠ .outOfFuel :=
  descend_terminates (affBound_cls n) (by show (1 : ℤ) ≤ 2 * (n : ℤ) + 12; have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; linarith) (by norm_num) hU hZ hN

/-- **`O(n⁸ Z²)`.** With the classification constants the update bound is at most `4·10⁷ (n+1)⁸ Z²`. -/
theorem Nbound_cls_le (n Z : ℕ) (hZ : 1 ≤ Z) :
    Nbound n Z (2 * n + 12) 6 ≤ 4 * 10 ^ 7 * ((n : ℤ) + 1) ^ 8 * (Z : ℤ) ^ 2 := by
  have hm : (1 : ℤ) ≤ (n : ℤ) + 1 := by have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; linarith
  have hn : (n : ℤ) ≤ (n : ℤ) + 1 := by linarith
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hz : (1 : ℤ) ≤ Z := by exact_mod_cast hZ
  have hp : ∀ a b : ℕ, a ≤ b → ((n : ℤ) + 1) ^ a ≤ ((n : ℤ) + 1) ^ b := fun a b h => pow_le_pow_right₀ hm h
  have hK : 2 * (n : ℤ) + 12 ≤ 12 * ((n : ℤ) + 1) := by linarith
  have hK0 : (0 : ℤ) ≤ 2 * (n : ℤ) + 12 := by linarith
  have hMk : Mk n (2 * n + 12) 6 ≤ 230190 * ((n : ℤ) + 1) ^ 3 := by
    unfold Mk
    have e1 : 4 * (2310 * (n : ℤ) + (n : ℤ) ^ 2) * (2 * (n : ℤ) + 12 + 1) ≤ 120172 * ((n : ℤ) + 1) ^ 3 := by
      calc 4 * (2310 * (n : ℤ) + (n : ℤ) ^ 2) * (2 * (n : ℤ) + 12 + 1)
          ≤ 4 * (2310 * ((n : ℤ) + 1) ^ 2 + ((n : ℤ) + 1) ^ 2) * (13 * ((n : ℤ) + 1)) := by
            gcongr
            · nlinarith
            · nlinarith
        _ = 120172 * ((n : ℤ) + 1) ^ 3 := by ring
    have e2 : 278 * (n : ℤ) * (2 * (n : ℤ) + 12) ^ 2 ≤ 40032 * ((n : ℤ) + 1) ^ 3 := by
      calc 278 * (n : ℤ) * (2 * (n : ℤ) + 12) ^ 2 ≤ 278 * ((n : ℤ) + 1) * (12 * ((n : ℤ) + 1)) ^ 2 := by
            gcongr
        _ = 40032 * ((n : ℤ) + 1) ^ 3 := by ring
    have e3 : 81 * 6 * (n : ℤ) * (2 * (n : ℤ) + 12) ^ 2 ≤ 69984 * ((n : ℤ) + 1) ^ 3 := by
      calc 81 * 6 * (n : ℤ) * (2 * (n : ℤ) + 12) ^ 2 ≤ 81 * 6 * ((n : ℤ) + 1) * (12 * ((n : ℤ) + 1)) ^ 2 := by
            gcongr
        _ = 69984 * ((n : ℤ) + 1) ^ 3 := by ring
    have e4 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) ^ 3 := by have := one_le_pow₀ (n := 3) hm; linarith
    push_cast
    linarith
  have hMk0 : 0 ≤ Mk n (2 * n + 12) 6 := by unfold Mk; positivity
  have hB : Bst n Z (2 * n + 12) 6 ≤ 3452855 * ((n : ℤ) + 1) ^ 6 * Z := by
    unfold Bst
    have h1 : 4 * (n : ℤ) ^ 2 + 1 ≤ 5 * ((n : ℤ) + 1) ^ 2 := by nlinarith
    have h2 : 3 * (n : ℤ) * Z * Mk n (2 * n + 12) 6 + 1 ≤ 690571 * ((n : ℤ) + 1) ^ 4 * Z := by
      have : 3 * (n : ℤ) * Z * Mk n (2 * n + 12) 6 ≤ 3 * ((n : ℤ) + 1) * Z * (230190 * ((n : ℤ) + 1) ^ 3) := by
        gcongr
      have h11 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 * Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hz
      have e : 3 * ((n : ℤ) + 1) * Z * (230190 * ((n : ℤ) + 1) ^ 3) = 690570 * (((n : ℤ) + 1) ^ 4 * Z) := by
        ring
      linarith
    calc (4 * (n : ℤ) ^ 2 + 1) * (3 * (n : ℤ) * Z * Mk n (2 * n + 12) 6 + 1)
        ≤ (5 * ((n : ℤ) + 1) ^ 2) * (690571 * ((n : ℤ) + 1) ^ 4 * Z) := by
          gcongr
      _ = 3452855 * ((n : ℤ) + 1) ^ 6 * Z := by ring
  have hB0 : 0 ≤ Bst n Z (2 * n + 12) 6 := by unfold Bst; positivity
  unfold Nbound
  have h3 : 1 + 4 * (n : ℤ) * Z + (4 * (n : ℤ) * Z + 1) * (n + 1) ≤ 10 * ((n : ℤ) + 1) ^ 2 * Z := by
    nlinarith
  have h4 : (1 + 4 * (n : ℤ) * Z + (4 * (n : ℤ) * Z + 1) * (n + 1)) * Bst n Z (2 * n + 12) 6 ≤
      10 * ((n : ℤ) + 1) ^ 2 * Z * (3452855 * ((n : ℤ) + 1) ^ 6 * Z) :=
    mul_le_mul h3 hB hB0 (by positivity)
  have h5 : 4 * (n : ℤ) * Z ≤ 4 * ((n : ℤ) + 1) ^ 8 * Z ^ 2 := by
    have : (n : ℤ) * Z ≤ ((n : ℤ) + 1) ^ 8 * Z ^ 2 := by
      have a1 : (n : ℤ) ≤ ((n : ℤ) + 1) ^ 8 := le_trans hn (by simpa using hp 1 8 (by norm_num))
      have a2 : (Z : ℤ) ≤ (Z : ℤ) ^ 2 := by nlinarith
      exact mul_le_mul a1 a2 (by positivity) (by positivity)
    linarith
  have e : 10 * ((n : ℤ) + 1) ^ 2 * Z * (3452855 * ((n : ℤ) + 1) ^ 6 * Z) =
      34528550 * (((n : ℤ) + 1) ^ 8 * Z ^ 2) := by ring
  have h6 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 8 * Z ^ 2 := by positivity
  nlinarith

end QuiverMutation.AffClass
