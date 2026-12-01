import QuiverMutation.E2E.A_CacheRunCost

/-!
# Mutation-acyclicity is in P, with the root approximation cached: `Z⁴⁸`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A5) phase 2. `decidePolyN4` is `decidePolyN3` (`A_RowsFinal.lean`) with the
cached exact oracle: at each candidate order `t = ρ^{1/(2n+1)}` is bisected once, to the precision of every query of
the runs (`rootN`, `≤ 64011000 Z³³`), and each query is then decided by one evaluation at the cached point
(`rawON`, `≤ 331822656 Z²⁶` instead of `64011000 Z³³`); queries outside that range fall back to the full sign
procedure, so the oracle is exact on every query (`A_Cache.lean`).

**`mutationAcyclic_in_P_N4_sharp`**: `decidePolyN4` decides mutation-acyclicity of every skew-symmetric integer
matrix in at most `487547·10¹⁵ (n + s + 3)^48` steps (`s` the bit size of the largest entry); as a single power,
`≤ (n + s + 3)^75` (`mutationAcyclic_in_P_N4`). Breakdown of `48`: one macro-step `Z³⁵` (`PH.cJumpCache`:
`1310 Z⁹` queries × `331822656 Z²⁶`, plus the oracle-free part `≤ 1095649 Z³⁵`, `PH.constJ35`), times the counted
budget `NN + 2 ≤ 140197561 Z¹¹` (one run `Z⁴⁶`, `PH.runCC`), times the `4(2n+1) ≤ 8Z` choices (`Z⁴⁷` per wild branch,
`cost_decidePWN4_sharp`), times the components (`Z⁴⁸`). The constant `487547·10¹⁵ ≤ 6²⁷` gives `75`.
-/

namespace QuiverMutation

open Matrix Costed

/-- **The polynomial-time decision procedure with the cached root approximation.** -/
def decidePolyN4 {n : ℕ} (B : Mat n) : Costed Bool := E2E.A.decideCompN4 n B

/-- **Correctness.** -/
theorem decidePolyN4_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decidePolyN4 B).val = true ↔ MutationAcyclic B :=
  E2E.A.decideCompN4_iff n B hB

/-- **Polynomial cost with an explicit constant**: `≤ 487547·10¹⁵ (n + s + 3)^48`. -/
theorem cost_decidePolyN4_sharp {n : ℕ} (B : Mat n) :
    (decidePolyN4 B).cost ≤ 487547 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 48 := by
  have h := E2E.A.cost_decideCompN4_le (fun m s => 487546 * 10 ^ 15 * (m + s + 3) ^ 47)
    (fun B hm => E2E.A.cost_decidePWN4_sharp B hm)
    (fun hm hs => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN4 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN4 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : 2 * Z ^ 15 ≤ Z ^ 48 := by
    have : 2 ≤ Z ^ 33 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Z)
    calc 2 * Z ^ 15 ≤ Z ^ 33 * Z ^ 15 := Nat.mul_le_mul_right _ this
      _ = Z ^ 48 := by ring
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + 487546 * 10 ^ 15 * Z ^ 47) := h
    _ = n * ((n + 1) ^ 4 + P) + 487546 * 10 ^ 15 * (n * Z ^ 47) := by ring
    _ ≤ Z * (2 * Z ^ 14) + 487546 * 10 ^ 15 * (Z * Z ^ 47) := by gcongr <;> omega
    _ = 2 * Z ^ 15 + 487546 * 10 ^ 15 * Z ^ 48 := by ring
    _ ≤ 487547 * 10 ^ 15 * Z ^ 48 := by omega

/-- **Polynomial cost as a single power**: `≤ (n + s + 3)^75`. -/
theorem cost_decidePolyN4_le {n : ℕ} (B : Mat n) :
    (decidePolyN4 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 75 := by
  have hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m →
      (E2E.A.decidePWN4 B).cost ≤ (m + Nat.size (maxAbs B) + 3) ^ 74 := by
    intro m B hm
    have h1 := E2E.A.cost_decidePWN4_sharp B hm
    have hZ6 : 6 ≤ m + Nat.size (maxAbs B) + 3 := by omega
    have h2 : 487546 * 10 ^ 15 * (m + Nat.size (maxAbs B) + 3) ^ 47 ≤ (m + Nat.size (maxAbs B) + 3) ^ 74 := by
      calc 487546 * 10 ^ 15 * (m + Nat.size (maxAbs B) + 3) ^ 47 ≤ 6 ^ 27 * (m + Nat.size (maxAbs B) + 3) ^ 47 :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ _ := E2E.A.pw6 hZ6 (i := 47) (k := 74) (by norm_num)
    omega
  have h := E2E.A.cost_decideCompN4_le (fun m s => (m + s + 3) ^ 74) hPW
    (fun hm hs => Nat.pow_le_pow_left (by omega) _) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN4 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN4 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 15 ≤ Z ^ 74 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + Z ^ 74) := h
    _ = n * ((n + 1) ^ 4 + P) + n * Z ^ 74 := by ring
    _ ≤ Z * (2 * Z ^ 14) + n * Z ^ 74 := by gcongr; omega
    _ ≤ 3 * Z ^ 74 + n * Z ^ 74 := by
        have e : Z * (2 * Z ^ 14) = 2 * Z ^ 15 := by ring
        omega
    _ = (n + 3) * Z ^ 74 := by ring
    _ ≤ Z * Z ^ 74 := Nat.mul_le_mul_right _ (by omega)
    _ = Z ^ 75 := by ring

/-- **Mutation-acyclicity is decidable in polynomial time, with the root approximation cached**:
`cost ≤ 487547·10¹⁵ (n + s + 3)^48` (vs `9407·10¹⁶ (n + s + 3)^55` for `decidePolyN3`). -/
theorem mutationAcyclic_in_P_N4_sharp {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN4 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN4 B).cost ≤ 487547 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 48 :=
  ⟨decidePolyN4_iff hB, cost_decidePolyN4_sharp B⟩

/-- **`mutationAcyclic_in_P_N4_sharp` as a single power**: `k₄ = 75` (vs `81` for `decidePolyN3`). -/
theorem mutationAcyclic_in_P_N4 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN4 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN4 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 75 :=
  ⟨decidePolyN4_iff hB, cost_decidePolyN4_le B⟩

end QuiverMutation
