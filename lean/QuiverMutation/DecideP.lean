import QuiverMutation.DecideTop

/-!
# Mutation-acyclicity is decidable in polynomial time

`FADecider` bundles what the top level needs from the finite/affine branch: a costed decider, sound, complete
on inputs with a companion system (`CompSys`), with a monotone cost bound. Given one, `decideP` decides
mutation-acyclicity of every skew-symmetric integer matrix (`decideP_iff`) at cost at most
`(n + s + 3)^(K + 3)` where `s` is the bit size of the largest entry and `(m + s + 3)^K` bounds the branch
(`cost_decideP_le`, `K ≥ 269`). `mutationAcyclic_poly` states both together.
-/

namespace QuiverMutation

open Matrix Costed

/-- A decider for the finite/affine branch, with its guarantees. -/
structure FADecider where
  D : ∀ {m : ℕ}, Mat m → Costed Bool
  sound : ∀ {m : ℕ} (B : Mat m), IsSkew B → (D B).val = true → MutationAcyclic B
  complete : ∀ {m : ℕ} (B : Mat m), IsSkew B → CompSys B → (D B).val = true
  P : ℕ → ℕ → ℕ
  cost_le : ∀ {m : ℕ} (B : Mat m), (D B).cost ≤ P m (Nat.size (maxAbs B))
  mono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → P m s ≤ P m' s'

/-- **The decision procedure.** -/
def decideP (U : FADecider) {n : ℕ} (B : Mat n) : Costed Bool := Comp.decideCompC U.D n B

/-- **Correctness.** -/
theorem decideP_iff (U : FADecider) {n : ℕ} {B : Mat n} (hB : IsSkew B) :
    (decideP U B).val = true ↔ MutationAcyclic B :=
  Comp.decideCompC_iff U.D U.sound U.complete n B hB

set_option exponentiation.threshold 300 in
lemma PolW'_le (n s : ℕ) : PolW' n s ≤ 3 * (n + s + 3) ^ 269 := by
  unfold PolW'
  have h3 : 3 ≤ n + s + 3 := by omega
  have h1 : 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ (n + s + 3) ^ 19 * (n + s + 3) ^ 18 * (n + s + 3) ^ 3 := by
    gcongr <;> omega
  have h2 : (n + s + 3) ^ 19 * (n + s + 3) ^ 18 * (n + s + 3) ^ 3 ≤ (n + s + 3) ^ 269 := by
    rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : (n + s + 3) ^ 122 ≤ (n + s + 3) ^ 269 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

set_option exponentiation.threshold 300 in
/-- **Polynomial cost.** -/
theorem cost_decideP_le (U : FADecider) {K : ℕ} (hK : 269 ≤ K) (hP : ∀ m s, U.P m s ≤ (m + s + 3) ^ K)
    {n : ℕ} (B : Mat n) : (decideP U B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ (K + 3) := by
  have h := Comp.cost_decideCompC_le U.D U.P U.cost_le U.mono n B
  set s := Nat.size (maxAbs B)
  set N := n + s + 3
  have hN : 3 ≤ N := by omega
  have h1 : (n + 1) ^ 4 ≤ N ^ K := (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : U.P n s ≤ N ^ K := hP n s
  have h3 : PolW' n s ≤ 3 * N ^ K :=
    (PolW'_le n s).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) hK))
  have h4 : n * ((n + 1) ^ 4 + U.P n s + PolW' n s) ≤ N * (5 * N ^ K) := by
    have : (n + 1) ^ 4 + U.P n s + PolW' n s ≤ 5 * N ^ K := by omega
    exact Nat.mul_le_mul (by omega) this
  have h5 : N * (5 * N ^ K) ≤ N ^ (K + 3) := by
    have : 5 ≤ N ^ 2 := by nlinarith
    calc N * (5 * N ^ K) = 5 * N ^ (K + 1) := by ring
      _ ≤ N ^ 2 * N ^ (K + 1) := Nat.mul_le_mul_right _ this
      _ = N ^ (K + 3) := by ring
  exact h.trans (h4.trans h5)

/-- **Mutation-acyclicity is in P**, given a finite/affine decider with a polynomial bound. -/
theorem mutationAcyclic_poly (U : FADecider) {K : ℕ} (hK : 269 ≤ K) (hP : ∀ m s, U.P m s ≤ (m + s + 3) ^ K)
    {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decideP U B).val = true ↔ MutationAcyclic B) ∧
      (decideP U B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ (K + 3) :=
  ⟨decideP_iff U hB, cost_decideP_le U hK hP B⟩

end QuiverMutation
