import QuiverMutation.E2E.A_RowsCost

/-!
# Mutation-acyclicity is in P, with the rows of the grid computed once: `Z⁵⁵`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A4). `decidePolyN3` is `decidePolyN2` (`A_TwoFinal.lean`) with one change in
the wild branch: at each candidate order the rows `(r₊, r₋)` of the grid are computed once, by exact zero tests of the
entries of `adj(ρI − Φ)` and `adj(ρ⁻¹I − Φ)` (`rowsC`, `2n²` sign queries at `t = ρ`, `≤ 262156 Z²¹`), and the runs
go over the `4(2n+1)` choices `(σ, ε, j)` only (`choicesR`), instead of all `4n²(2n+1)` choices `(r₊, r₋, σ, ε, j)`.
Completeness holds at any rows with nonzero adjugate rows (`wild_frame_rows`, `A_RowsFrame.lean`).

**`mutationAcyclic_in_P_N3_sharp`**: `decidePolyN3` decides mutation-acyclicity of every skew-symmetric integer
matrix in at most `9407·10¹⁶ (n + s + 3)^55` steps (`s` the bit size of the largest entry); as a single power,
`≤ (n + s + 3)^81` (`mutationAcyclic_in_P_N3`). Breakdown of `55`: one macro-step `Z⁴²` (`A_SharpC.PH.cJumpC`) times
the counted budget `NN + 2 ≤ 140197561 Z¹¹` (one run `Z⁵³`, `A_SharpC.PH.cRunDC`), times the `4(2n+1) ≤ 8Z` choices
(`Z⁵⁴` per wild branch, `cost_decidePWN3_sharp`), times the components (`Z⁵⁵`). The constant `9407·10¹⁶ ≤ 6²⁶`
gives `81` as a single power.
-/

namespace QuiverMutation

open Matrix Costed

/-- **The polynomial-time decision procedure with the rows of the grid computed once.** -/
def decidePolyN3 {n : ℕ} (B : Mat n) : Costed Bool := E2E.A.decideCompN3 n B

/-- **Correctness.** -/
theorem decidePolyN3_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decidePolyN3 B).val = true ↔ MutationAcyclic B :=
  E2E.A.decideCompN3_iff n B hB

/-- **Polynomial cost with an explicit constant**: `≤ 9407·10¹⁶ (n + s + 3)^55`. -/
theorem cost_decidePolyN3_sharp {n : ℕ} (B : Mat n) :
    (decidePolyN3 B).cost ≤ 9407 * 10 ^ 16 * (n + Nat.size (maxAbs B) + 3) ^ 55 := by
  have h := E2E.A.cost_decideCompN3_le (fun m s => 9406 * 10 ^ 16 * (m + s + 3) ^ 54)
    (fun B hm => E2E.A.cost_decidePWN3_sharp B hm)
    (fun hm hs => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN3 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN3 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : 2 * Z ^ 15 ≤ Z ^ 55 := by
    have : 2 ≤ Z ^ 40 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Z)
    calc 2 * Z ^ 15 ≤ Z ^ 40 * Z ^ 15 := Nat.mul_le_mul_right _ this
      _ = Z ^ 55 := by ring
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + 9406 * 10 ^ 16 * Z ^ 54) := h
    _ = n * ((n + 1) ^ 4 + P) + 9406 * 10 ^ 16 * (n * Z ^ 54) := by ring
    _ ≤ Z * (2 * Z ^ 14) + 9406 * 10 ^ 16 * (Z * Z ^ 54) := by gcongr <;> omega
    _ = 2 * Z ^ 15 + 9406 * 10 ^ 16 * Z ^ 55 := by ring
    _ ≤ 9407 * 10 ^ 16 * Z ^ 55 := by omega

/-- **Polynomial cost as a single power**: `≤ (n + s + 3)^81`. -/
theorem cost_decidePolyN3_le {n : ℕ} (B : Mat n) :
    (decidePolyN3 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 81 := by
  have hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m →
      (E2E.A.decidePWN3 B).cost ≤ (m + Nat.size (maxAbs B) + 3) ^ 80 := by
    intro m B hm
    have h1 := E2E.A.cost_decidePWN3_sharp B hm
    have hZ6 : 6 ≤ m + Nat.size (maxAbs B) + 3 := by omega
    have h2 : 9406 * 10 ^ 16 * (m + Nat.size (maxAbs B) + 3) ^ 54 ≤ (m + Nat.size (maxAbs B) + 3) ^ 80 := by
      calc 9406 * 10 ^ 16 * (m + Nat.size (maxAbs B) + 3) ^ 54 ≤ 6 ^ 26 * (m + Nat.size (maxAbs B) + 3) ^ 54 :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ _ := E2E.A.pw6 hZ6 (i := 54) (k := 80) (by norm_num)
    omega
  have h := E2E.A.cost_decideCompN3_le (fun m s => (m + s + 3) ^ 80) hPW
    (fun hm hs => Nat.pow_le_pow_left (by omega) _) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN3 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN3 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 15 ≤ Z ^ 80 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + Z ^ 80) := h
    _ = n * ((n + 1) ^ 4 + P) + n * Z ^ 80 := by ring
    _ ≤ Z * (2 * Z ^ 14) + n * Z ^ 80 := by gcongr; omega
    _ ≤ 3 * Z ^ 80 + n * Z ^ 80 := by
        have e : Z * (2 * Z ^ 14) = 2 * Z ^ 15 := by ring
        omega
    _ = (n + 3) * Z ^ 80 := by ring
    _ ≤ Z * Z ^ 80 := Nat.mul_le_mul_right _ (by omega)
    _ = Z ^ 81 := by ring

/-- **Mutation-acyclicity is decidable in polynomial time, with the rows of the grid computed once**:
`cost ≤ 9407·10¹⁶ (n + s + 3)^55` (vs `10585·10¹⁶ (n + s + 3)^57` for `decidePolyN2`). -/
theorem mutationAcyclic_in_P_N3_sharp {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN3 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN3 B).cost ≤ 9407 * 10 ^ 16 * (n + Nat.size (maxAbs B) + 3) ^ 55 :=
  ⟨decidePolyN3_iff hB, cost_decidePolyN3_sharp B⟩

/-- **`mutationAcyclic_in_P_N3_sharp` as a single power**: `k₃ = 81` (vs `83` for `decidePolyN2`). -/
theorem mutationAcyclic_in_P_N3 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN3 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN3 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 81 :=
  ⟨decidePolyN3_iff hB, cost_decidePolyN3_le B⟩

end QuiverMutation
