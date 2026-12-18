import QuiverMutation.Paper.Spectral.Thm34
import QuiverMutation.Paper.Cert.Defs
import QuiverMutation.Plane.Kernel

/-!
# Paper §6 ("Computing heights"): definitions

"Recognizing mutation-acyclic quivers in polynomial time" (draft 4), §6.

* `Paper.KU U ρ = -Uᵀ adj(U + ρUᵀ) U` (display (6.1)); `xRow` (first column of `K(U)` as a row) and `yRow`
  (first row of `K(U)` times `-sgn K(U)₁₁`).
* `Paper.Dn n β = n!(β+2)ⁿ + 1`, `Paper.Hn n β = (nD)^{2n²}` (§6.2), `Paper.Mn n β = 𝓗^{4n+4}` (§6.3).
* `Paper.IsSmallExpr f H ρ γ`: the hypothesis of Lemma 6.2(b) (`γ = P(ρ)`, `P ∈ ℤ[X]`, `|P(ρ')| ≤ H` at every
  complex root `ρ'` of `f`).
* `Paper.dhat n ρ̂ = (ρ̂² - 1)/(2n + 2)`, `Paper.tj n ρ̂ j = 1 + (2j - 1)δ̂` (§6.3).
* Hypothesis (H) of §5 is PAPA's `Paper.HypH` (`Paper/Descent/Complete.lean`).
* `Paper.Setting6 U Q L`: the standing situation of §6 (`U` a companion with a frame `(E, L)`, `E = companion Q`
  the Euler matrix of a connected acyclic quiver with `G_E` indefinite).

The sign `sgn` is `SignType.sign` (cast to `ℝ`); the first index is `0 : Fin n` (`[NeZero n]`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-- **Paper (6.1)**: `K(U) = -Uᵀ adj(U + ρUᵀ) U`. -/
noncomputable def KU (U : Mat n) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(toReal U)ᵀ * adjugate (pen U ρ) * toReal U

/-- Paper §6.1: `x` is the first column of `K(U)`, written as a row. -/
noncomputable def xRow [NeZero n] (U : Mat n) (ρ : ℝ) : Fin n → ℝ := fun i => KU U ρ i 0

/-- Paper §6.1: `y` is the first row of `K(U)` multiplied by `-sgn K(U)₁₁`. -/
noncomputable def yRow [NeZero n] (U : Mat n) (ρ : ℝ) : Fin n → ℝ :=
  fun j => -(SignType.sign (KU U ρ 0 0) : ℝ) * KU U ρ 0 j

/-- Paper §6.2: `D = n!(β + 2)ⁿ + 1`. -/
def Dn (n β : ℕ) : ℕ := n.factorial * (β + 2) ^ n + 1

/-- Paper §6.2: `𝓗 = (nD)^{2n²}`. -/
def Hn (n β : ℕ) : ℕ := (n * Dn n β) ^ (2 * n ^ 2)

/-- Paper §6.3: `𝓜 = 𝓗^{4n+4}`. -/
def Mn (n β : ℕ) : ℕ := Hn n β ^ (4 * n + 4)

/-- The hypothesis of Paper Lemma 6.2(b): `γ` is given by an integer polynomial expression `P(ρ)` with
`|P(ρ')| ≤ H` for every complex root `ρ'` of `f`. -/
def IsSmallExpr (f : ℤ[X]) (H : ℝ) (ρ γ : ℝ) : Prop :=
  ∃ P : ℤ[X], aeval ρ P = γ ∧ ∀ z : ℂ, (f.map (algebraMap ℤ ℂ)).IsRoot z → ‖aeval z P‖ ≤ H

/-- Paper §6.3: `δ̂ = (ρ̂² - 1)/(2n + 2)`. -/
def dhat (n : ℕ) (ρh : ℚ) : ℚ := (ρh ^ 2 - 1) / (2 * n + 2)

/-- Paper §6.3: `t_j = 1 + (2j - 1)δ̂` (used for `j = 1, …, n + 1`). -/
def tj (n : ℕ) (ρh : ℚ) (j : ℕ) : ℚ := 1 + (2 * j - 1) * dhat n ρh

/-- A real row of an integer row. -/
def rowR (w : Vec n) : Fin n → ℝ := fun i => (w i : ℝ)

/-- The standing situation of Paper §6: `U` is the companion (upper unitriangular) and has a frame `(E, L)`
(`U = LᵀEL`, columns of `L` real roots of `E`) with `E = companion Q` the Euler matrix of a connected acyclic quiver
whose `G_E` is indefinite (`Standing Q`), so that the results of §3 apply to `E`. By Theorem 4.8(c) (`thm_4_8`) this
holds for the companion in the order supplied by Theorem 4.8 (see `setting6_of_thm48`). -/
structure Setting6 (U Q L : Mat n) : Prop where
  unitri : IsUnitri U
  stand : Standing Q
  frame : Frames.IsFrame U Q L

end QuiverMutation.Paper
