import QuiverMutation.E2E.A_ClosedRunCost

/-!
# Mutation-acyclicity is in P, with the cheap cached oracle: `Z⁴⁴`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A6). `decidePolyN5` is `decidePolyN4` (`A_CacheFinal.lean`) with the runs'
exact oracle answered from `n` rounded basis values per run (`A_ClosedOracle`, `A_ClosedRun`): every query costs
`CoAN ≤ 9·10⁶ Z¹⁹` instead of `CoEN ≤ 331822656 Z²⁶`, and stays exact (the rounding and the evaluation error are each
below a quarter of the dead zone). Both searches of a macro-step are unchanged.

**`mutationAcyclic_in_P_N5_sharp`**: `decidePolyN5` decides mutation-acyclicity of every skew-symmetric integer matrix in
at most `165387·10¹³ (n + s + 3)^44` steps (`s` the bit size of the largest entry); as a single power,
`≤ (n + s + 3)^68` (`mutationAcyclic_in_P_N5`). Breakdown of `44`: one macro-step `Z³¹` (`PH.cJumpA`: the PSD test of
the view, `2 (n+1)¹² 231¹⁰ ≤ 1419959761 Z³¹`, dominates; `1310 Z⁹` queries × `9·10⁶ Z¹⁹` and `CFPS₀ ≤ Z³⁰` are lower
order), times the counted budget `NN + 2 ≤ 140197561 Z¹¹` (one run `Z⁴²`, `PH.runAC`), times the `4(2n+1) ≤ 8Z`
choices (`Z⁴³` per wild branch, `cost_decidePWN5_sharp`), times the components (`Z⁴⁴`). The constant
`165386·10¹³ ≤ 6²⁴` gives `68`.
-/

namespace QuiverMutation

open Matrix Costed

/-- **The polynomial-time decision procedure with the cheap cached oracle.** -/
def decidePolyN5 {n : ℕ} (B : Mat n) : Costed Bool := E2E.A.decideCompN5 n B

/-- **Correctness.** -/
theorem decidePolyN5_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decidePolyN5 B).val = true ↔ MutationAcyclic B :=
  E2E.A.decideCompN5_iff n B hB

/-- **Polynomial cost with an explicit constant**: `≤ 165387·10¹³ (n + s + 3)^44`. -/
theorem cost_decidePolyN5_sharp {n : ℕ} (B : Mat n) :
    (decidePolyN5 B).cost ≤ 165387 * 10 ^ 13 * (n + Nat.size (maxAbs B) + 3) ^ 44 := by
  have h := E2E.A.cost_decideCompN5_le (fun m s => 165386 * 10 ^ 13 * (m + s + 3) ^ 43)
    (fun B hm => E2E.A.cost_decidePWN5_sharp B hm)
    (fun hm hs => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN5 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN5 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : 2 * Z ^ 15 ≤ Z ^ 44 := by
    have : 2 ≤ Z ^ 29 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Z)
    calc 2 * Z ^ 15 ≤ Z ^ 29 * Z ^ 15 := Nat.mul_le_mul_right _ this
      _ = Z ^ 44 := by ring
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + 165386 * 10 ^ 13 * Z ^ 43) := h
    _ = n * ((n + 1) ^ 4 + P) + 165386 * 10 ^ 13 * (n * Z ^ 43) := by ring
    _ ≤ Z * (2 * Z ^ 14) + 165386 * 10 ^ 13 * (Z * Z ^ 43) := by gcongr <;> omega
    _ = 2 * Z ^ 15 + 165386 * 10 ^ 13 * Z ^ 44 := by ring
    _ ≤ 165387 * 10 ^ 13 * Z ^ 44 := by omega

/-- **Polynomial cost as a single power**: `≤ (n + s + 3)^68`. -/
theorem cost_decidePolyN5_le {n : ℕ} (B : Mat n) :
    (decidePolyN5 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 68 := by
  have hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m →
      (E2E.A.decidePWN5 B).cost ≤ (m + Nat.size (maxAbs B) + 3) ^ 67 := by
    intro m B hm
    have h1 := E2E.A.cost_decidePWN5_sharp B hm
    have hZ6 : 6 ≤ m + Nat.size (maxAbs B) + 3 := by omega
    have h2 : 165386 * 10 ^ 13 * (m + Nat.size (maxAbs B) + 3) ^ 43 ≤ (m + Nat.size (maxAbs B) + 3) ^ 67 := by
      calc 165386 * 10 ^ 13 * (m + Nat.size (maxAbs B) + 3) ^ 43 ≤ 6 ^ 24 * (m + Nat.size (maxAbs B) + 3) ^ 43 :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ _ := E2E.A.pw6 hZ6 (i := 43) (k := 67) (by norm_num)
    omega
  have h := E2E.A.cost_decideCompN5_le (fun m s => (m + s + 3) ^ 67) hPW
    (fun hm hs => Nat.pow_le_pow_left (by omega) _) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN5 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN5 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 15 ≤ Z ^ 67 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + Z ^ 67) := h
    _ = n * ((n + 1) ^ 4 + P) + n * Z ^ 67 := by ring
    _ ≤ Z * (2 * Z ^ 14) + n * Z ^ 67 := by gcongr; omega
    _ ≤ 3 * Z ^ 67 + n * Z ^ 67 := by
        have e : Z * (2 * Z ^ 14) = 2 * Z ^ 15 := by ring
        omega
    _ = (n + 3) * Z ^ 67 := by ring
    _ ≤ Z * Z ^ 67 := Nat.mul_le_mul_right _ (by omega)
    _ = Z ^ 68 := by ring

/-- **Mutation-acyclicity is decidable in polynomial time, with the cheap cached oracle**:
`cost ≤ 165387·10¹³ (n + s + 3)^44` (vs `487547·10¹⁵ (n + s + 3)^48` for `decidePolyN4`). -/
theorem mutationAcyclic_in_P_N5_sharp {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN5 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN5 B).cost ≤ 165387 * 10 ^ 13 * (n + Nat.size (maxAbs B) + 3) ^ 44 :=
  ⟨decidePolyN5_iff hB, cost_decidePolyN5_sharp B⟩

/-- **`mutationAcyclic_in_P_N5_sharp` as a single power**: `k₅ = 68` (vs `75` for `decidePolyN4`). -/
theorem mutationAcyclic_in_P_N5 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN5 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN5 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 68 :=
  ⟨decidePolyN5_iff hB, cost_decidePolyN5_le B⟩

end QuiverMutation
