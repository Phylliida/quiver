import QuiverMutation.KBound
import QuiverMutation.NuBound

/-!
# The constants of the Lean cap chain (CAP-LEAN-BLUEPRINT §2)

`A = 1 + β`, `Θ = nAⁿ`. The chain is the "LR" chain checked numerically by
`docs/adjacent-descent/cap/lean_cap_gate.py`:
* `capB0`: weights of `B0` and of its section quivers (`⌊√(n + Θ)⌋`);
* `capCB = 2nAⁿ + 1`, `capX1 = n!·capCBⁿ` (adjugate entries), `capXv = capX1ⁿ` (entries of Sage's rows);
* `capDelta`: δ-goodness of the auxiliary parameter;
* `capHt`: coordinates at the auxiliary parameter; `capRfr`: after at most `n` wall crossings;
* `capG`: entries of the frame vectors `g_v`; `capRbar`: `H₀/h_min`; `capEL = capRbar·capG`.
-/

namespace QuiverMutation

/-- `Θ = n(1+β)ⁿ`. -/
noncomputable def capTheta (n β : ℕ) : ℝ := n * (1 + β) ^ n

/-- The weight bound of `B0` and of its section quivers: `⌊√(n + n(1+β)ⁿ)⌋`. -/
def capB0 (n β : ℕ) : ℕ := Nat.sqrt (n + n * (1 + β) ^ n)

/-- `cB* = 2n(1+β)ⁿ + 1 ≥ |ρ'| + max|c_ij|, |ρ'| + max|(c⁻¹)_ij| + 1`. -/
noncomputable def capCB (n β : ℕ) : ℝ := 2 * n * (1 + β) ^ n + 1

/-- Adjugate entries: `n!·cB*ⁿ`. -/
noncomputable def capX1 (n β : ℕ) : ℝ := n.factorial * capCB n β ^ n

/-- Entries of Sage's rows `v₊`, `v₋`: `capX1ⁿ`. -/
noncomputable def capXv (n β : ℕ) : ℝ := capX1 n β ^ n

/-- δ-goodness of the auxiliary parameter. -/
noncomputable def capDelta (n β : ℕ) : ℝ :=
  1 / ((capTheta n β + 1) ^ (n - 1) * (4 * (2 * n + 1)))

/-- Coordinates at the auxiliary parameter (M6). -/
noncomputable def capHt (n β : ℕ) : ℝ :=
  (2 ^ ((1 : ℝ) / 6) * capTheta n β + 1) * Real.sqrt (capXv n β * Kc n β) /
    (min (capDelta n β) 2 * Real.sqrt (nuLow n (capB0 n β)))

/-- Coordinates in the user's chamber, after at most `n` wall crossings (M7). -/
noncomputable def capRfr (n β : ℕ) : ℝ := (1 + capB0 n β) ^ n * capHt n β

/-- Entries of the frame vectors `g_v` (M3.2). -/
noncomputable def capG (n β : ℕ) : ℝ := (1 + β) ^ (n - 1) * capRfr n β * capB0 n β

/-- `H₀/h_min` (M8). -/
noncomputable def capRbar (n β : ℕ) : ℝ :=
  3 * capX1 n β ^ 2 * (3 * n * capG n β * capX1 n β ^ 2) ^ (n * (n + 1) - 1)

/-- The entry bound of the Lean chain. -/
noncomputable def capEL (n β : ℕ) : ℝ := capRbar n β * capG n β

/-- `⌈c(n)⌉`, where `c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4`. -/
def capExp (n : ℕ) : ℕ := (2 * n ^ 6 + 6 * n ^ 5 + 30 * n ^ 4 + 15 * n ^ 3 + 3) / 4

/-- CAP's closed-form cap `Ē = (n(1+β))^⌈c(n)⌉` (CAP §8). -/
def capE (n β : ℕ) : ℕ := (n * (1 + β)) ^ capExp n

lemma capTheta_nonneg (n β : ℕ) : 0 ≤ capTheta n β := by unfold capTheta; positivity

lemma one_le_capCB (n β : ℕ) : 1 ≤ capCB n β := by
  unfold capCB; have : (0 : ℝ) ≤ 2 * n * (1 + β) ^ n := by positivity
  linarith

lemma one_le_capX1 (n β : ℕ) : 1 ≤ capX1 n β := by
  unfold capX1
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : (1 : ℝ) ≤ capCB n β ^ n := one_le_pow₀ (one_le_capCB n β)
  nlinarith

lemma one_le_capXv (n β : ℕ) : 1 ≤ capXv n β := one_le_pow₀ (one_le_capX1 n β)

lemma capDelta_pos (n β : ℕ) : 0 < capDelta n β := by
  unfold capDelta
  have := capTheta_nonneg n β
  positivity

end QuiverMutation
