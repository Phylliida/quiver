import QuiverMutation.Spectral
import QuiverMutation.WildPSD

/-!
# Quivers with indefinite Cartan form are wild (formerly an axiom)

Let `Q` be an acyclic quiver whose symmetric generalized Cartan matrix `cartan Q` (`2` on the
diagonal, `-|b_ij|` off it) is not positive semidefinite. Then the Coxeter transformation has a real
eigenvalue `> 1` (`isWild_of_bil_neg`, `WildPSD.lean`; the literature statement is Ringel, *The
spectral radius of the Coxeter transformations for a generalized Cartan matrix*, Math. Ann. 300
(1994), and Howlett, *Coxeter groups and M-matrices*, Bull. LMS 14 (1982)). The proof is
elementary: it sweeps `t ↦ tU + Uᵀ` between a non-positive point just above `1` (from a minimizer of
the Cartan form on the simplex) and a positive point at large `t`, and finds a singular matrix in
between. Connectivity is not needed.

Used only in `smallSeed_connected`, to send the non-positive-semidefinite case to the wild branch.
The positive semidefinite case (Dynkin and affine) needs no axiom: weights stay `≤ 2`
(`weights_le_two_of_psd`).

This file was the axiom `isWild_of_not_psd`, which replaced the earlier axiom `finiteType_weights`
(now the theorem `weights_le_two_of_psd`). The name is kept for compatibility.
-/

namespace QuiverMutation

/-- Positive semidefiniteness of an integer symmetric form on `ℤⁿ`. -/
def IsPSD {n : ℕ} (S : Mat n) : Prop := ∀ v : Vec n, 0 ≤ bil S v v

/-- **Indefinite Cartan form implies wild** (a theorem; `hconn` is not used). -/
theorem isWild_of_not_psd {n : ℕ} (Q : Mat n) (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (_hconn : IsConnected Q) (hnot : ¬ IsPSD (cartan Q)) : IsWild Q := by
  refine isWild_of_bil_neg hskew hup ?_
  unfold IsPSD at hnot
  push Not at hnot
  exact hnot

end QuiverMutation
