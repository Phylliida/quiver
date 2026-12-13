import QuiverMutation.AffClass.Bound
import QuiverMutation.SimpleDesc.FreeBound

/-!
# AFFCLASS → SDESC: the classification instance and the `O(n⁸ Z²)` update bound

`affBound_cls`: with the affine classification (`affB_bound`: `‖d‖₁ ≤ 2|J| + 12`, marks `≤ 6`), the rule constants
`K = CAP = 2n + 12` and the mark bound `μ = 6` satisfy SDESC's hypothesis `SimpleDesc.AffBound`
(`SDESC-PROOF.md` §11, there with the cruder `2n + 30`).

The termination corollary (`O(n⁸ Z²)` updates) is in `AffClass/SDescFinal.lean`.
-/

namespace QuiverMutation.AffClass

open Finset Matrix UGFinite SimpleDesc

/-- The rule constants from the affine classification: `K = CAP = 2n + 12`. -/
def cfgCls (n : ℕ) : Cfg := ⟨2 * (n : ℤ) + 12, 2 * n + 12⟩

/-- **The classification instance of SDESC's affine bound**: `K = CAP = 2n + 12`, `μ = 6`. -/
theorem affBound_cls (n : ℕ) : AffBound n (cfgCls n) 6 := by
  intro G J d hG hA hJ
  obtain ⟨h1, h2⟩ := affB_bound hG hA hJ
  have hJn : (J.card : ℤ) ≤ n := by
    have := Finset.card_le_univ J; rw [Fintype.card_fin] at this; exact_mod_cast this
  refine ⟨?_, ?_, h2⟩
  · show ∑ c, d c ≤ 2 * (n : ℤ) + 12
    linarith
  · show ∑ c, d c ≤ ((2 * n + 12 : ℕ) : ℤ) + 1
    push_cast
    linarith

end QuiverMutation.AffClass
