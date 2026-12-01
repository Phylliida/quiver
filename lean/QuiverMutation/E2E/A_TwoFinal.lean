import QuiverMutation.E2E.A_TwoCost

/-!
# Mutation-acyclicity is in P, with the n⁵ descent and the two-test certificate

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A2). `decidePolyN2` is `decidePolyN` (`A_DecideFinal.lean`) with

* the certificate stage `certStageC'` (doubling search over Coxeter powers, root tests, `≤ 37 Z¹¹⁰`) replaced by the
  two-test certificate `certTwoC` (`A_TwoCert.lean`: triangular obtuse Gram order, connected non-PSD quiver,
  `λ₊` sign test; `≤ 131308960 Z³⁴`);
* the runner `runWildC` replaced by the checked runner `runWildC2` (`A_TwoRun.lean`: `Inv` and `GDivOK` checked
  before every macro-step, which makes the generated roots provably grow along the run for EVERY input, the
  ingredient of the frame in the soundness proof), and one start check `ψ(w) > 0`.

**`mutationAcyclic_in_P_N2`**: `decidePolyN2` decides mutation-acyclicity of every skew-symmetric integer matrix
in at most `(n + s + 3)^83` steps (`s` the bit size of the largest entry); with an explicit constant,
`≤ 10585·10¹⁶ (n + s + 3)^57` (`cost_decidePolyN2_sharp`). Breakdown of `57`: one macro-step `Z⁴²`
(`A_SharpC.PH.cJumpC`) times the counted budget `NN + 2 ≤ Z¹¹` (one run `Z⁵³`), times the grid `4n²(2n+1) ≤ 9 Z³`
(`Z⁵⁶`), times the components (`Z⁵⁷`); the validity checks (`Z⁴⁶` per run) and the certificate (`Z³⁴`) are lower
order. The constant `10585·10¹⁶ ≤ 6²⁶` gives `83` as a single power for `Z ≥ 6`.
-/

namespace QuiverMutation

open Matrix Costed

/-- **The polynomial-time decision procedure with the n⁵ descent and the two-test certificate.** -/
def decidePolyN2 {n : ℕ} (B : Mat n) : Costed Bool := E2E.A.decideCompN2 n B

/-- **Correctness.** -/
theorem decidePolyN2_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decidePolyN2 B).val = true ↔ MutationAcyclic B :=
  E2E.A.decideCompN2_iff n B hB

/-- **Polynomial cost with an explicit constant**: `≤ 10585·10¹⁶ (n + s + 3)^57`. -/
theorem cost_decidePolyN2_sharp {n : ℕ} (B : Mat n) :
    (decidePolyN2 B).cost ≤ 10585 * 10 ^ 16 * (n + Nat.size (maxAbs B) + 3) ^ 57 := by
  have h := E2E.A.cost_decideCompN2_le (fun m s => 10584 * 10 ^ 16 * (m + s + 3) ^ 56)
    (fun B hm => E2E.A.cost_decidePWN2_sharp B hm)
    (fun hm hs => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN2 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN2 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : 2 * Z ^ 15 ≤ Z ^ 57 := by
    have : 2 ≤ Z ^ 42 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Z)
    calc 2 * Z ^ 15 ≤ Z ^ 42 * Z ^ 15 := Nat.mul_le_mul_right _ this
      _ = Z ^ 57 := by ring
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + 10584 * 10 ^ 16 * Z ^ 56) := h
    _ = n * ((n + 1) ^ 4 + P) + 10584 * 10 ^ 16 * (n * Z ^ 56) := by ring
    _ ≤ Z * (2 * Z ^ 14) + 10584 * 10 ^ 16 * (Z * Z ^ 56) := by gcongr <;> omega
    _ = 2 * Z ^ 15 + 10584 * 10 ^ 16 * Z ^ 57 := by ring
    _ ≤ 10585 * 10 ^ 16 * Z ^ 57 := by omega

/-- **Polynomial cost as a single power**: `≤ (n + s + 3)^83`. -/
theorem cost_decidePolyN2_le {n : ℕ} (B : Mat n) :
    (decidePolyN2 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 83 := by
  have hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m →
      (E2E.A.decidePWN2 B).cost ≤ (m + Nat.size (maxAbs B) + 3) ^ 82 := by
    intro m B hm
    have h1 := E2E.A.cost_decidePWN2_sharp B hm
    have hZ6 : 6 ≤ m + Nat.size (maxAbs B) + 3 := by omega
    have h2 : 10584 * 10 ^ 16 * (m + Nat.size (maxAbs B) + 3) ^ 56 ≤ (m + Nat.size (maxAbs B) + 3) ^ 82 := by
      calc 10584 * 10 ^ 16 * (m + Nat.size (maxAbs B) + 3) ^ 56 ≤ 6 ^ 26 * (m + Nat.size (maxAbs B) + 3) ^ 56 :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ _ := E2E.A.pw6 hZ6 (i := 56) (k := 82) (by norm_num)
    omega
  have h := E2E.A.cost_decideCompN2_le (fun m s => (m + s + 3) ^ 82) hPW
    (fun hm hs => Nat.pow_le_pow_left (by omega) _) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN2 n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN2 n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 15 ≤ Z ^ 82 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + Z ^ 82) := h
    _ = n * ((n + 1) ^ 4 + P) + n * Z ^ 82 := by ring
    _ ≤ Z * (2 * Z ^ 14) + n * Z ^ 82 := by gcongr; omega
    _ ≤ 3 * Z ^ 82 + n * Z ^ 82 := by
        have e : Z * (2 * Z ^ 14) = 2 * Z ^ 15 := by ring
        omega
    _ = (n + 3) * Z ^ 82 := by ring
    _ ≤ Z * Z ^ 82 := Nat.mul_le_mul_right _ (by omega)
    _ = Z ^ 83 := by ring

/-- **Mutation-acyclicity is decidable in polynomial time, with the n⁵ descent and the two-test certificate**:
`k₂ = 83` (`57` with the constant `10585·10¹⁶`, `mutationAcyclic_in_P_N2_sharp`), vs `118` for `decidePolyN`. -/
theorem mutationAcyclic_in_P_N2 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN2 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN2 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 83 :=
  ⟨decidePolyN2_iff hB, cost_decidePolyN2_le B⟩

/-- **`mutationAcyclic_in_P_N2` with the explicit constant**: `cost ≤ 10585·10¹⁶ (n + s + 3)^57`. -/
theorem mutationAcyclic_in_P_N2_sharp {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN2 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN2 B).cost ≤ 10585 * 10 ^ 16 * (n + Nat.size (maxAbs B) + 3) ^ 57 :=
  ⟨decidePolyN2_iff hB, cost_decidePolyN2_sharp B⟩

end QuiverMutation
