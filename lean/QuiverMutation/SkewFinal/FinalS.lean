import QuiverMutation.SkewFinal.CompS

/-!
# Mutation-acyclicity of skew-symmetrizable matrices is in P (M5)

`decidePolyS d B` (computable) decides mutation-acyclicity of a skew-symmetrizable integer matrix `B` with a
symmetrizer `d` (`IsSymz d B`: `d > 0`, `d_i b_ij = −d_j b_ji`):
* the connected components (`decideCompCS`, `Comp.closure`);
* on a connected block: the one-vertex extension algorithm `SkewP.decideUnitCS` (finite/affine classes), then the
  wild-branch decider `decidePWS` (SELECT, exact oracle, input-frame ACCEL-R, certificate stage).

Main results (standard axioms only), with `s = size (maxAbs B)`, `t = size (maxD d)`:
* `decidePolyS_iff`: `IsSymz d B → ((decidePolyS d B).val = true ↔ MutationAcyclic B)`;
* `cost_decidePolyS_le`: `(decidePolyS d B).cost ≤ 2·10⁶⁷ · (n + s + t + 3)¹¹⁴` (for `IsSymz d B`);
* **`mutationAcyclic_in_P_S`**: both, with the single power `(n + s + t + 3)²⁵⁶`.
-/

namespace QuiverMutation.SkewFinal

open Matrix Costed QuiverMutation.SignCohSym

variable {n : ℕ}

/-- **The polynomial-time decision procedure for mutation-acyclicity of skew-symmetrizable matrices.** -/
def decidePolyS (d : Fin n → ℤ) (B : Mat n) : Costed Bool := decideCompCS n d B

/-- **Correctness.** -/
theorem decidePolyS_iff {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    (decidePolyS d B).val = true ↔ MutationAcyclic B :=
  decideCompCS_iff n d B hB

/-- The bound of the connected case. -/
def PDS (m s t : ℕ) : ℕ := SkewP.PU m s + 10 ^ 67 * (m + s + t + 3) ^ 113

lemma cost_decideConnCS_le' {m : ℕ} (d : Fin m → ℤ) (B : Mat m) (hB : IsSymz d B) :
    (decideConnCS d B).cost ≤ PDS m (Nat.size (maxAbs B)) (Nat.size (maxD d)) :=
  (cost_decideConnCS_le d B).trans (Nat.add_le_add (SkewP.cost_decideUnitCS_le B)
    (cost_decidePWS_le hB le_rfl))

lemma PDS_mono {m m' s s' t t' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (ht : t ≤ t') : PDS m s t ≤ PDS m' s' t' := by
  unfold PDS
  exact Nat.add_le_add (SkewP.PU_mono hm hs) (by gcongr)

lemma final_arith (n s t P : ℕ) (hP : P ≤ (n + s + 3) ^ 19) :
    n * ((n + 1) ^ 4 + (P + 10 ^ 67 * (n + s + t + 3) ^ 113)) ≤ 2 * 10 ^ 67 * (n + s + t + 3) ^ 114 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = n + s + t + 3 := ⟨_, rfl⟩
  rw [← hZdef]
  have hZ1 : 1 ≤ Z := by omega
  have hnZ : n ≤ Z := by omega
  have hPU : P ≤ Z ^ 113 :=
    hP.trans ((Nat.pow_le_pow_left (by omega) 19).trans (Nat.pow_le_pow_right hZ1 (by norm_num)))
  have h4 : (n + 1) ^ 4 ≤ Z ^ 113 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right hZ1 (by norm_num))
  have hK2 : 2 ≤ 10 ^ 67 := by norm_num
  generalize 10 ^ 67 = K at hK2 ⊢
  calc n * ((n + 1) ^ 4 + (P + K * Z ^ 113))
      ≤ Z * (Z ^ 113 + (Z ^ 113 + K * Z ^ 113)) := by gcongr
    _ = (K + 2) * Z ^ 114 := by ring
    _ ≤ 2 * K * Z ^ 114 := Nat.mul_le_mul_right _ (by omega)

/-- **Polynomial cost, decimal constant.** -/
theorem cost_decidePolyS_le {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    (decidePolyS d B).cost ≤ 2 * 10 ^ 67 * (n + Nat.size (maxAbs B) + Nat.size (maxD d) + 3) ^ 114 := by
  have h := cost_decideCompCS_le PDS (fun d B hB => cost_decideConnCS_le' d B hB)
    (fun hm hs ht => PDS_mono hm hs ht) n d B hB
  unfold PDS at h
  exact h.trans (final_arith n _ _ _ (SkewP.PU_le n _))

/-- **Polynomial cost, single power.** -/
theorem cost_decidePolyS_le_pow {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    (decidePolyS d B).cost ≤ (n + Nat.size (maxAbs B) + Nat.size (maxD d) + 3) ^ 256 := by
  refine (cost_decidePolyS_le hB).trans ?_
  set Z := n + Nat.size (maxAbs B) + Nat.size (maxD d) + 3
  have hZ : 3 ≤ Z := by omega
  have hc : 2 * 10 ^ 67 ≤ 3 ^ 142 := by norm_num
  calc 2 * 10 ^ 67 * Z ^ 114 ≤ 3 ^ 142 * Z ^ 114 := Nat.mul_le_mul_right _ hc
    _ ≤ Z ^ 142 * Z ^ 114 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hZ 142)
    _ = Z ^ 256 := by rw [← pow_add]

/-- **Mutation-acyclicity of skew-symmetrizable integer matrices is decidable in polynomial time.** For every
`B` with a symmetrizer `d` (`IsSymz d B`), `decidePolyS d B` answers `true` exactly when `B` is mutation-acyclic,
within `(n + size (maxAbs B) + size (maxD d) + 3)²⁵⁶` steps. -/
theorem mutationAcyclic_in_P_S {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    ((decidePolyS d B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyS d B).cost ≤ (n + Nat.size (maxAbs B) + Nat.size (maxD d) + 3) ^ 256 :=
  ⟨decidePolyS_iff hB, cost_decidePolyS_le_pow hB⟩

/-- **Decimal-constant form**: `cost ≤ 2·10⁶⁷ · (n + size (maxAbs B) + size (maxD d) + 3)¹¹⁴`. -/
theorem mutationAcyclic_in_P_S_sharp {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    ((decidePolyS d B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyS d B).cost ≤ 2 * 10 ^ 67 * (n + Nat.size (maxAbs B) + Nat.size (maxD d) + 3) ^ 114 :=
  ⟨decidePolyS_iff hB, cost_decidePolyS_le hB⟩

end QuiverMutation.SkewFinal
