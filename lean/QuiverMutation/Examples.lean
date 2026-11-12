import QuiverMutation.Checker

/-!
# Kernel-checked examples

Writeup §3.3. The quiver `B` below is obtained from the acyclic quiver
`(b₁₂, b₁₃, b₁₄, b₂₃, b₂₄, b₃₄) = (2, 1, 0, 3, 1, 2)` by `μ₂, μ₄, μ₁, μ₃, μ₂`. The algorithm
(`mutation_acyclic.py`) does not know this sequence. It finds the order `σ = (1, 3, 2, 4)`, a basis
`Γ` and the certificate `C` (`m = 0`), with acyclic quiver `Q_Γ`: arrows `2 → 1`, `1 ⇉ 3` (2),
`2 → 3` (3), `2 → 4` (2), `4 → 3`. Relabelled topologically by `π = (2, 1, 4, 3)`, `Q_Γ` is
`cert33.B0`. The vectors `cert33.r` are the rows of `C` in that labelling, with the global sign
`g = -1`, so that the positive vectors come first.
-/

namespace QuiverMutation

/-- The quiver of writeup §3.3. -/
def B33 : Mat 4 := !![0, 0, 7, -110; 0, 0, -5, 79; -7, 5, 0, -379; 110, -79, 379, 0]

/-- The certificate of writeup §3.3, in direct form. -/
def cert33 : Certificate 4 where
  B0 := !![0, 1, 2, 3; -1, 0, 0, 2; -2, 0, 0, 1; -3, -2, -1, 0]
  r := ![![7, 1, 0, 2], ![24, 0, 5, 5], ![-5, 0, -1, -1], ![0, -2, -1, -4]]
  σ := Equiv.swap 1 2

theorem cert33_check : cert33.check B33 = true := by decide +kernel

/-- `B33` is mutation-acyclic, by the certificate (uses `speyerThomas` and
`exchange_eq_cT_mul_mul_c`). -/
theorem B33_mutationAcyclic : MutationAcyclic B33 :=
  Certificate.mutationAcyclic_of_check cert33_check

/-- The same conclusion, axiom-free, from the known mutation sequence. -/
theorem B33_mutationAcyclic' : MutationAcyclic B33 :=
  ⟨[1, 2, 0, 3, 1], 1, by decide +kernel⟩

end QuiverMutation
