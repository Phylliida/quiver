import QuiverMutation.SkewFinal.SymzOfS

/-!
# Mutation-acyclicity of skew-symmetrizable matrices is in P, from `B` alone

`decidePolySB B` reads only `B`. On each connected component it computes a symmetrizer itself
(`symzAt`, from the breadth-first walks of the component, `SymzOfS.lean`) and runs the connected-case decider
`decideConnCS`. For every skew-symmetrizable `B` (`IsSymz d B` for some `d`, which the algorithm does not see):
* `decidePolySB_iff`: `(decidePolySB B).val = true ↔ MutationAcyclic B`;
* `cost_decidePolySB_le`: cost `≤ 2·10⁶⁷ · (n + s + 3)³⁴⁰`, `s = size (maxAbs B)`;
* **`mutationAcyclic_in_P_SB`**: both, with the single power `(n + s + 3)⁴⁸²`.
The exponent is larger than in `mutationAcyclic_in_P_S` (`d` given) because the computed symmetrizer has
`O(n² s)` bits.
-/

namespace QuiverMutation.SkewFinal

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Comp

variable {n : ℕ}

/-- The steps of `symzAt`: the breadth-first search (`n + n · bfsRoundC n`) and, per vertex, the two walk weights
and the product over the other vertices (`3n + 3`). -/
def cSymz (n : ℕ) : ℕ := n + n * SelC.bfsRoundC n + n * (3 * n + 3)

/-- The connected-case decider with the computed symmetrizer. -/
def decideConnB {n : ℕ} (B : Mat n) : Costed Bool :=
  if h : n = 0 then pure true else
    tick (cSymz n) >>= fun _ => decideConnCS (symzAt B ⟨0, Nat.pos_of_ne_zero h⟩) B

theorem decideConnB_iff {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) (hconn : IsConnected B) :
    (decideConnB B).val = true ↔ MutationAcyclic B := by
  unfold decideConnB
  split_ifs with h
  · subst h; rw [val_pure]; exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  · rw [val_bind]; exact decideConnCS_iff (symzAt_isSymz hB hconn _) hconn

/-- The bound of the connected case. -/
def PDB (m s : ℕ) : ℕ := cSymz m + PDS m s ((m + 1) ^ 2 * (s + 1) + 1)

lemma PDB_mono {m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') : PDB m s ≤ PDB m' s' := by
  unfold PDB cSymz SelC.bfsRoundC
  refine Nat.add_le_add (by gcongr) (PDS_mono hm hs (by gcongr))

theorem cost_decideConnB_le {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) (hconn : IsConnected B) :
    (decideConnB B).cost ≤ PDB n (Nat.size (maxAbs B)) := by
  unfold decideConnB
  split_ifs with h
  · simp
  · rw [cost_bind, cost_tick]
    have h1 := cost_decideConnCS_le' _ B (symzAt_isSymz hB hconn ⟨0, Nat.pos_of_ne_zero h⟩)
    have h2 := PDS_mono (m := n) (le_refl n) (le_refl (Nat.size (maxAbs B)))
      (size_maxD_symzAt B ⟨0, Nat.pos_of_ne_zero h⟩)
    unfold PDB; omega

/-- **The decision procedure from `B` alone**: the component of vertex `0` by `decideConnB`, the rest
recursively. -/
def decideCompB : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    decideConnB (subM B (closure B 0)) >>= fun a =>
    decideCompB _ (subM B (closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact length_compl_lt B

theorem decideCompB_iff : ∀ (n : ℕ) (d : Fin n → ℤ) (B : Mat n), IsSymz d B →
    ((decideCompB n B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d B hB
  cases n with
  | zero =>
    rw [decideCompB, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompB]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [decideConnB_iff (subM_symz hB _) (isConnected_subM_closureS hB 0),
      ih _ (length_compl_lt B) _ _ (subM_symz hB _), mutationAcyclic_iff_splitS hB (closed_closureS hB 0)]

theorem cost_decideCompB_le : ∀ (n : ℕ) (d : Fin n → ℤ) (B : Mat n), IsSymz d B →
    (decideCompB n B).cost ≤ n * ((n + 1) ^ 4 + PDB n (Nat.size (maxAbs B))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d B hB
  cases n with
  | zero => rw [decideCompB, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompB]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (maxAbs_subM_le B (closure B 0))
    have hsD := Nat.size_le_size (maxAbs_subM_le B (closure B 0)ᶜ)
    have hmC : (vlist (closure B 0)).length ≤ n + 1 := by
      rw [length_vlist]; simpa using Finset.card_le_univ (closure B 0)
    have hmD := length_compl_lt B
    have hconn : (decideConnB (subM B (closure B 0))).cost ≤ PDB (n + 1) (Nat.size (maxAbs B)) :=
      (cost_decideConnB_le (subM_symz hB _) (isConnected_subM_closureS hB 0)).trans (PDB_mono hmC hsC)
    have hrec : (decideCompB _ (subM B (closure B 0)ᶜ)).cost ≤
        n * ((n + 1 + 1) ^ 4 + PDB (n + 1) (Nat.size (maxAbs B))) := by
      refine (ih _ hmD _ _ (subM_symz hB _)).trans ?_
      have : (vlist (closure B 0)ᶜ).length ≤ n := by omega
      gcongr
      exact PDB_mono (by omega) hsD
    have hK : (n + 1) * ((n + 1 + 1) ^ 4 + PDB (n + 1) (Nat.size (maxAbs B))) =
        (n + 2) ^ 4 + PDB (n + 1) (Nat.size (maxAbs B)) +
          n * ((n + 1 + 1) ^ 4 + PDB (n + 1) (Nat.size (maxAbs B))) := by
      ring
    rw [hK]
    omega

/-- **The decision procedure** (reads `B` only). -/
def decidePolySB (B : Mat n) : Costed Bool := decideCompB n B

theorem decidePolySB_iff {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    (decidePolySB B).val = true ↔ MutationAcyclic B :=
  decideCompB_iff n d B hB

lemma cube_bound (n s : ℕ) : n + s + ((n + 1) ^ 2 * (s + 1) + 1) + 3 ≤ (n + s + 3) ^ 3 := by
  obtain ⟨a, rfl⟩ : ∃ a, a = n := ⟨n, rfl⟩
  have e : (a + s + 3) ^ 3 = (a + 1) ^ 2 * (s + 1) + ((a + 1) ^ 3 + (s + 1) ^ 3 + 1 + 3 * (a + 1) ^ 2 +
      3 * (a + 1) * (s + 1) ^ 2 + 3 * (s + 1) ^ 2 + 3 * (a + 1) + 3 * (s + 1) + 6 * (a + 1) * (s + 1) +
      2 * (a + 1) ^ 2 * (s + 1)) := by ring
  rw [e]
  have : a + s + 4 ≤ 3 * (a + 1) + 3 * (s + 1) := by omega
  omega

set_option exponentiation.threshold 500 in
lemma final_arithB (n s P : ℕ) (hP : P ≤ (n + s + 3) ^ 19) (hC : cSymz n ≤ 9 * (n + s + 3) ^ 3)
    (hQ : n + s + ((n + 1) ^ 2 * (s + 1) + 1) + 3 ≤ (n + s + 3) ^ 3) :
    n * ((n + 1) ^ 4 + (cSymz n + (P + 10 ^ 67 * (n + s + ((n + 1) ^ 2 * (s + 1) + 1) + 3) ^ 113))) ≤
      2 * 10 ^ 67 * (n + s + 3) ^ 340 := by
  generalize n + s + ((n + 1) ^ 2 * (s + 1) + 1) + 3 = Q at hQ ⊢
  generalize cSymz n = c at hC ⊢
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = n + s + 3 := ⟨_, rfl⟩
  rw [← hYdef] at hP hC hQ ⊢
  have hY1 : 1 ≤ Y := by omega
  have hnY : n ≤ Y := by omega
  have hw : ∀ k ≤ 339, Y ^ k ≤ Y ^ 339 := fun k hk => Nat.pow_le_pow_right hY1 hk
  have hPU : P ≤ Y ^ 339 := hP.trans (hw 19 (by norm_num))
  have h4 : (n + 1) ^ 4 ≤ Y ^ 339 := (Nat.pow_le_pow_left (by omega) 4).trans (hw 4 (by norm_num))
  have hc : c ≤ 9 * Y ^ 339 := hC.trans (Nat.mul_le_mul_left _ (hw 3 (by norm_num)))
  have hQ' : Q ^ 113 ≤ Y ^ 339 := by
    calc Q ^ 113 ≤ (Y ^ 3) ^ 113 := Nat.pow_le_pow_left hQ 113
      _ = Y ^ 339 := by rw [← pow_mul]
  have hK2 : 20 ≤ 10 ^ 67 := by norm_num
  generalize 10 ^ 67 = K at hK2 ⊢
  calc n * ((n + 1) ^ 4 + (c + (P + K * Q ^ 113)))
      ≤ Y * (Y ^ 339 + (9 * Y ^ 339 + (Y ^ 339 + K * Y ^ 339))) := by gcongr
    _ = (K + 11) * Y ^ 340 := by ring
    _ ≤ 2 * K * Y ^ 340 := Nat.mul_le_mul_right _ (by omega)

lemma cSymz_le (n s : ℕ) : cSymz n ≤ 9 * (n + s + 3) ^ 3 := by
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = n + s + 3 := ⟨_, rfl⟩
  rw [← hYdef]
  have hY3 : 3 ≤ Y := by omega
  have hnY : n ≤ Y := by omega
  unfold cSymz SelC.bfsRoundC
  have h1 : n * (n * (3 * n + 2)) ≤ 5 * Y ^ 3 := by
    calc n * (n * (3 * n + 2)) ≤ Y * (Y * (3 * Y + 2 * Y)) := by gcongr; omega
      _ = 5 * Y ^ 3 := by ring
  have h2 : n * (3 * n + 3) ≤ 2 * Y ^ 3 := by
    calc n * (3 * n + 3) ≤ Y * (3 * Y + Y * Y) := by gcongr; nlinarith
      _ ≤ Y * (Y * Y + Y * Y) := by gcongr
      _ = 2 * Y ^ 3 := by ring
  have h3 : n ≤ Y ^ 3 := by
    calc n ≤ Y := hnY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- **Polynomial cost, decimal constant.** -/
theorem cost_decidePolySB_le {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    (decidePolySB B).cost ≤ 2 * 10 ^ 67 * (n + Nat.size (maxAbs B) + 3) ^ 340 := by
  have h := cost_decideCompB_le n d B hB
  unfold PDB PDS at h
  refine h.trans (final_arithB n _ _ (SkewP.PU_le n _) ?_ (cube_bound n _))
  exact cSymz_le n _

/-- **Mutation-acyclicity of skew-symmetrizable integer matrices is decidable in polynomial time, from `B`
alone.** For every skew-symmetrizable `B` (`IsSymz d B` for some symmetrizer `d`, not an input of the algorithm),
`decidePolySB B` answers `true` exactly when `B` is mutation-acyclic, within `(n + size (maxAbs B) + 3)⁴⁸²` steps. -/
theorem mutationAcyclic_in_P_SB {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    ((decidePolySB B).val = true ↔ MutationAcyclic B) ∧
      (decidePolySB B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 482 := by
  refine ⟨decidePolySB_iff hB, (cost_decidePolySB_le hB).trans ?_⟩
  have hZ : 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  generalize n + Nat.size (maxAbs B) + 3 = Y at hZ ⊢
  have hc : 2 * 10 ^ 67 ≤ 3 ^ 142 := by norm_num
  calc 2 * 10 ^ 67 * Y ^ 340 ≤ 3 ^ 142 * Y ^ 340 := Nat.mul_le_mul_right _ hc
    _ ≤ Y ^ 142 * Y ^ 340 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hZ 142)
    _ = Y ^ 482 := by rw [← pow_add]

/-- **Decimal-constant form** (from `B` alone). -/
theorem mutationAcyclic_in_P_SB_sharp {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) :
    ((decidePolySB B).val = true ↔ MutationAcyclic B) ∧
      (decidePolySB B).cost ≤ 2 * 10 ^ 67 * (n + Nat.size (maxAbs B) + 3) ^ 340 :=
  ⟨decidePolySB_iff hB, cost_decidePolySB_le hB⟩

end QuiverMutation.SkewFinal
