import QuiverMutation.E2E.A_DecideYes
import QuiverMutation.E2E.A_DecidePoly

/-!
# Mutation-acyclicity is in P, with the n⁵ descent

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, target (A). `decidePolyN` is `decidePoly` (`DecideFinal.lean`) with the
wild branch ACCEL-R replaced by the computable batched witnessed descent (`E2E.A.runWildC`: the macro-step `jumpC`
iterated at most `NN n s + 2` times from the normalized start, with an entry-cap check before each step, and the
certificate stage on the final basis):

* components: the component of vertex `0`, the rest recursively (`E2E.A.decideCompN`);
* connected: at most two vertices (always acyclic), the finite/affine decider `decideUnitC`, or the wild branch
  `E2E.A.decidePWN'` (SELECT order × grid point × `runOneN`).

**`mutationAcyclic_in_P_N`**: `decidePolyN` decides mutation-acyclicity of every skew-symmetric integer matrix,
in at most `(n + s + 3)^118` steps (`s` the bit size of the largest entry). Compare `mutationAcyclic_in_P`
(ACCEL-R, `k = 272`). The wild branch costs `≤ (n + s + 3)^117` (`E2E.A.cost_decidePWN'_poly`); its dominant
term is now the certificate stage (root tests `≤ Z¹⁰⁵`), not the descent (`≤ Z⁸⁸` per run).
-/

namespace QuiverMutation

open Matrix Costed

/-- **The polynomial-time decision procedure with the n⁵ descent.** -/
def decidePolyN {n : ℕ} (B : Mat n) : Costed Bool := E2E.A.decideCompN n B

/-- **Correctness.** -/
theorem decidePolyN_iff {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decidePolyN B).val = true ↔ MutationAcyclic B :=
  E2E.A.decideCompN_iff n B hB

/-- **Polynomial cost.** -/
theorem cost_decidePolyN_le {n : ℕ} (B : Mat n) :
    (decidePolyN B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 118 := by
  have h := E2E.A.cost_decideCompN_le (fun m s => (m + s + 3) ^ 117)
    (fun B hm => E2E.A.cost_decidePWN'_poly B hm)
    (fun hm hs => Nat.pow_le_pow_left (by omega) _) n B
  simp only at h
  have hPU : PU n (Nat.size (maxAbs B)) ≤ (n + Nat.size (maxAbs B) + 3) ^ 14 := PU_le n _
  have h4 : (n + 1) ^ 4 ≤ (n + Nat.size (maxAbs B) + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  show (E2E.A.decideCompN n B).cost ≤ _
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hPU h4 hnZ ⊢
  generalize PU n (Nat.size (maxAbs B)) = P at h hPU
  generalize (E2E.A.decideCompN n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have g1 : Z ^ 4 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 15 ≤ Z ^ 117 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have hB : (n + 1) ^ 4 + P ≤ 2 * Z ^ 14 := by omega
  calc c ≤ n * ((n + 1) ^ 4 + P + Z ^ 117) := h
    _ = n * ((n + 1) ^ 4 + P) + n * Z ^ 117 := by ring
    _ ≤ Z * (2 * Z ^ 14) + n * Z ^ 117 := by gcongr; omega
    _ ≤ 3 * Z ^ 117 + n * Z ^ 117 := by
        have e : Z * (2 * Z ^ 14) = 2 * Z ^ 15 := by ring
        omega
    _ = (n + 3) * Z ^ 117 := by ring
    _ ≤ Z * Z ^ 117 := Nat.mul_le_mul_right _ (by omega)
    _ = Z ^ 118 := by ring

/-- **Mutation-acyclicity is decidable in polynomial time, with the n⁵ descent in place of ACCEL-R.** -/
theorem mutationAcyclic_in_P_N {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 118 :=
  ⟨decidePolyN_iff hB, cost_decidePolyN_le B⟩

end QuiverMutation
