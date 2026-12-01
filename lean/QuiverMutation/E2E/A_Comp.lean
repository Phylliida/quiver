import QuiverMutation.E2E.A_TwoDecide

/-!
# E2E (A7): the component recursion, generically

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A7). `decideCompN2/N3/N4` all split off the component of vertex `0`
(`Comp.closure B 0`, `Comp.subM`), decide it with a per-component decider, and recurse on the complement, charging
`(n+2)⁴` steps per split. `compRec D` is that recursion for an arbitrary per-component decider `D`.

* **`compRec_iff`**: if `D` is correct on connected skew inputs, `compRec D` decides mutation-acyclicity.
* **`cost_compRec_le`**: if `D` costs at most `(2m+1)·F + G` on every input of size `m ≤ N` with entries `≤ M`
  (`F`, `G` arbitrary constants, e.g. functions of the global `n` and `β`), then `compRec D` costs at most
  `3n·F + n·G + n(n+1)⁴` on every input of size `n ≤ N` with entries `≤ M`. The point: `Σᵢ (2nᵢ + 1) ≤ 3n` over the
  components (each has `nᵢ ≥ 1`), so a per-component factor linear in the component size costs one factor `3n` in
  total, not `n` times the factor of the largest component.

A procedure with this recursion either is defined as `compRec D` or is shown equal to one by strong induction (as
`decideCompN4_eq_compRec`, `A_CompN4.lean`).
-/

namespace QuiverMutation.E2E.A

open Matrix Costed

set_option linter.unusedSectionVars false

/-- **The component recursion** with the per-component decider `D`: decide the component of vertex `0` with `D`,
recurse on the complement, `(n+2)⁴` steps per split (as `decideCompN2/N3/N4`). -/
def compRec (D : (m : ℕ) → Mat m → Costed Bool) : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    D _ (Comp.subM B (Comp.closure B 0)) >>= fun a =>
    compRec D _ (Comp.subM B (Comp.closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact Comp.length_compl_lt B

/-- **Correctness of the component recursion**: if `D` decides mutation-acyclicity of connected skew inputs, then
`compRec D` decides it for every skew input. -/
theorem compRec_iff (D : (m : ℕ) → Mat m → Costed Bool)
    (hD : ∀ {m : ℕ} (B : Mat m), IsSkew B → IsConnected B → ((D m B).val = true ↔ MutationAcyclic B)) :
    ∀ (n : ℕ) (B : Mat n), IsSkew B → ((compRec D n B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [compRec, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [compRec]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [hD _ (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _),
      Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

/-- **The cost of the component recursion.** If the per-component decider costs `≤ (2m+1)·F + G` on every input of
size `m ≤ N` with entries `≤ M`, then `compRec D` costs `≤ 3n·F + n·G + n(n+1)⁴` on every input of size `n ≤ N`
with entries `≤ M` (`Σᵢ (2nᵢ + 1) ≤ 3n`, one `G` per component, `(n+2)⁴` per split). -/
theorem cost_compRec_le (D : (m : ℕ) → Mat m → Costed Bool) {N M F G : ℕ}
    (hD : ∀ {m : ℕ} (B : Mat m), m ≤ N → maxAbs B ≤ M → (D m B).cost ≤ (2 * m + 1) * F + G) :
    ∀ (n : ℕ) (B : Mat n), n ≤ N → maxAbs B ≤ M →
      (compRec D n B).cost ≤ 3 * n * F + n * G + n * (n + 1) ^ 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hN hM
  cases n with
  | zero => rw [compRec, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [compRec]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hlt : (Comp.vlist (Comp.closure B 0)ᶜ).length < n + 1 := Comp.length_compl_lt B
    have hsum : (Comp.vlist (Comp.closure B 0)).length + (Comp.vlist (Comp.closure B 0)ᶜ).length = n + 1 := by
      rw [Comp.length_vlist, Comp.length_vlist, Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ (Comp.closure B 0)
      rw [Fintype.card_fin] at this
      omega
    have hC := hD (Comp.subM B (Comp.closure B 0)) (by omega) ((Comp.maxAbs_subM_le B _).trans hM)
    have hR := ih _ hlt (Comp.subM B (Comp.closure B 0)ᶜ) (by omega) ((Comp.maxAbs_subM_le B _).trans hM)
    generalize (D _ (Comp.subM B (Comp.closure B 0))).cost = x at hC ⊢
    generalize (compRec D _ (Comp.subM B (Comp.closure B 0)ᶜ)).cost = y at hR ⊢
    generalize (Comp.vlist (Comp.closure B 0)).length = c at hC hsum
    generalize (Comp.vlist (Comp.closure B 0)ᶜ).length = c' at hR hsum hlt
    have hA : (2 * c + 1) * F + 3 * c' * F ≤ 3 * (n + 1) * F := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hB : G + c' * G ≤ (n + 1) * G := by
      calc G + c' * G = (1 + c') * G := by ring
        _ ≤ (n + 1) * G := Nat.mul_le_mul_right _ (by omega)
    have hP : c' * (c' + 1) ^ 4 ≤ n * (n + 2) ^ 4 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
    have hK : (n + 1) * (n + 1 + 1) ^ 4 = (n + 2) ^ 4 + n * (n + 2) ^ 4 := by ring
    rw [hK]
    omega

end QuiverMutation.E2E.A
