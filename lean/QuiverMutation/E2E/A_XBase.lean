import QuiverMutation.E2E.A_XDefs
import QuiverMutation.E2E.A_RowsFrame

/-!
# E2E (A9): the definitions of Theorem X′

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9). Theorem X′ (`wild_frame_X`, `A_XFrame.lean`) replaces the cap
`Caps.BnC n β` of the descent (denominator `DW n β = n · BnC n β`, `Nat.size (BnC n β) ≈ 103 (n+1)⁵ (s+1)`) by
`2 ^ XN n β` with `XN n β = 16 n (n+1) (size β + size n + 2)`, at the balanced grid functional `Exact.psiB` with
maximizing rows.

* `XN n β`: the bit budget; `XN_le`: `XN n β ≤ 64 n (n+1) (size β + size n + 2)`;
* `DX n β = n · 2 ^ XN n β`: the denominator of the height floor (in place of `DW n β`);
* `hminX n β ψ = (Σ_a |ψ(e_a)|) / (n · 2 ^ XN n β)`: the height floor (in place of `hminU n β ψ`);
* `psiX U r₊ r₋ σ ε j t = σ · psiB (adjC n c) r₊ r₋ ε (2n+1) j t`, `c = reflProd (U + Uᵀ) simple`: the beacon.
-/

namespace QuiverMutation.E2E.A

open Matrix

/-- **The bit budget of Theorem X′.** -/
def XN (n β : ℕ) : ℕ := 16 * n * (n + 1) * (Nat.size β + Nat.size n + 2)

lemma XN_le (n β : ℕ) : XN n β ≤ 64 * n * (n + 1) * (Nat.size β + Nat.size n + 2) := by
  unfold XN
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))

/-- **The denominator of the height floor**: `DX n β = n · 2 ^ XN n β` (replaces `DW n β = n · BnC n β`). -/
def DX (n β : ℕ) : ℕ := n * 2 ^ XN n β

/-- **The height floor of Theorem X′** (replaces `hminU n β ψ`). -/
noncomputable def hminX {n : ℕ} (β : ℕ) (ψ : Fin n → ℝ) : ℝ :=
  (∑ a, |ev ψ (simple a)|) / ((n : ℝ) * 2 ^ XN n β)

lemma hminX_eq {n : ℕ} (β : ℕ) (ψ : Fin n → ℝ) :
    hminX β ψ = (∑ a, |ev ψ (simple a)|) / (DX n β : ℝ) := by
  simp [hminX, DX]

/-- **The beacon of Theorem X′**: `σ · psiB` at the rows `r₊, r₋`, the sign `ε` and the grid index `j`, with
`q = 2n + 1` (`t^{2n+1} = ρ`). -/
noncomputable def psiX {n : ℕ} (U : Mat n) (rp rm : Fin n) (σ ε : ℤ) (j : ℕ) (t : ℝ) : Fin n → ℝ :=
  (σ : ℝ) • Exact.psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t

end QuiverMutation.E2E.A
