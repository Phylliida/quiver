import QuiverMutation.DecideWildRoot
import QuiverMutation.UnitCompSys
import QuiverMutation.Axioms.FiniteType
import QuiverMutation.SpectralExists
import QuiverMutation.ConnMut
import QuiverMutation.SmallSeed

/-!
# The connected case

For a connected input, run a decider `D` for the finite/affine branch and the wild decider `decidePW'`, and
accept if either accepts (`decideConnC`). If `D` is sound and complete on inputs with a companion system
(`CompSys`), then `decideConnC` decides mutation-acyclicity of connected skew inputs (`decideConnC_iff`):
an acyclic seed `Q₀` of a mutation-acyclic input is connected, and either its Cartan form is positive
semidefinite (then `compSys_of` gives a companion system) or it is wild (`isWild_of_not_psd`, and `decidePW'`
is complete).
-/

namespace QuiverMutation

open Matrix Costed

/-- The connected-case decider: the finite/affine branch `D`, then the wild branch. -/
def decideConnC (D : ∀ {m : ℕ}, Mat m → Costed Bool) {n : ℕ} (B : Mat n) : Costed Bool :=
  if n = 0 then pure true else
    D B >>= fun a => if a then pure true else decidePW' B

/-- **Correctness of the connected-case decider.** -/
theorem decideConnC_iff (D : ∀ {m : ℕ}, Mat m → Costed Bool)
    (hDs : ∀ {m : ℕ} (B : Mat m), IsSkew B → (D B).val = true → MutationAcyclic B)
    (hDc : ∀ {m : ℕ} (B : Mat m), IsSkew B → CompSys B → (D B).val = true)
    {n : ℕ} {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    (decideConnC D B).val = true ↔ MutationAcyclic B := by
  unfold decideConnC
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  rw [if_neg hn, val_bind]
  constructor
  · intro h
    by_cases ha : (D B).val = true
    · exact hDs B hB ha
    · rw [if_neg ha] at h; exact decidePW'_sound hB h
  · intro h
    obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB h
    obtain ⟨ks', π', heq⟩ := hmut
    have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn heq
    by_cases hpsd : IsPSD (cartan Q0)
    · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
      rw [if_pos (hDc B hB C), val_pure]
    · have hwild := isWild_of_not_psd Q0 hQs hQup hQconn hpsd
      obtain ⟨sd⟩ := spectralData_nonempty hQs hQup hQconn hwild
      have hw := decidePW'_complete hB hconn hQs hQup hQconn hwild sd hks
      by_cases ha : (D B).val = true
      · rw [if_pos ha, val_pure]
      · rw [if_neg ha]; exact hw

/-- The cost of the connected-case decider. -/
theorem cost_decideConnC_le (D : ∀ {m : ℕ}, Mat m → Costed Bool) {n : ℕ} (B : Mat n) :
    (decideConnC D B).cost ≤ (D B).cost + (decidePW' B).cost := by
  unfold decideConnC
  split_ifs with hn
  · simp
  · rw [cost_bind]
    split_ifs <;> simp

end QuiverMutation
