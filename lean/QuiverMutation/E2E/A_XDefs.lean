import QuiverMutation.ExactOracle

/-!
# The balanced grid functional (shared definition for Theorem X′ and `decidePolyN6`)

`psiF` (ExactOracle.lean) is `s·λ₊ + ε·s⁻¹·λ₋` with `λ₋` a row of `adj(ρ⁻¹I − Φ)` (unbalanced).
`psiB` uses the balanced row `ρ^{n−1}·adj(ρ⁻¹I − Φ)`, i.e. the same integer coefficients in reversed order:
`ψ(e_a) = Σ_k ((B_k)_{r₊a} t^{qk+j} + ε (B_k)_{r₋a} t^{q(n−1−k)} t^{-j})`, with `ρ = t^q`, `s = t^j`, and
`adj(xI − Φ) = Σ_k B_k x^k`.
-/

namespace QuiverMutation

namespace Exact

/-- **The balanced grid functional**: `s·λ₊ + ε·s⁻¹·ρ^{n−1}·λ₋` with `s = t^j`, `ρ = t^q`. -/
noncomputable def psiB {n : ℕ} (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (t : ℝ) :
    Fin n → ℝ :=
  fun a => ∑ k ∈ Finset.range Bs.length,
    (((Bs.getD k 0) rp a : ℝ) * t ^ (q * k + j) +
      (ε : ℝ) * ((Bs.getD k 0) rm a : ℝ) * t ^ (q * (n - 1 - k)) * (t ^ j)⁻¹)

end Exact

end QuiverMutation
