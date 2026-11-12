import QuiverMutation.Spectral

/-!
# Axiom: quivers with indefinite Cartan form are wild

**Literature.** Let `Q` be a connected acyclic quiver whose symmetric generalized Cartan matrix
`cartan Q` (`2` on the diagonal, `-|b_ij|` off it) is not positive semidefinite. By Kac's
trichotomy (*Infinite dimensional Lie algebras*, 3rd ed., Thm 4.3: an indecomposable symmetric
generalized Cartan matrix of finite type is positive definite, of affine type positive semidefinite),
`cartan Q` is of indefinite type. For such matrices every Coxeter transformation has spectral
radius `> 1`: Ringel, *The spectral radius of the Coxeter transformations for a generalized Cartan
matrix*, Math. Ann. 300 (1994); Howlett, *Coxeter groups and M-matrices*, Bull. LMS 14 (1982);
A'Campo, Invent. Math. 33 (1976) for bipartite orientations. Equivalently: a connected wild path
algebra has `ρ(Φ) > 1` (Lenzing–de la Peña, arXiv:0805.1018, §1 (ii)).

Used only in `smallSeed_connected`, to send the non-positive-semidefinite case to the wild branch.
The positive semidefinite case (Dynkin and affine) needs no axiom: weights stay `≤ 2`
(`weights_le_two_of_psd`).

This replaces the former axiom `finiteType_weights` (weights `≤ 2` in finite-type and affine
mutation classes), which is now the theorem `weights_le_two_of_psd`.
-/

namespace QuiverMutation

/-- Positive semidefiniteness of an integer symmetric form on `ℤⁿ`. -/
def IsPSD {n : ℕ} (S : Mat n) : Prop := ∀ v : Vec n, 0 ≤ bil S v v

/-- **Indefinite Cartan form implies wild** (Kac's trichotomy and Ringel / Howlett). -/
axiom isWild_of_not_psd {n : ℕ} (Q : Mat n) (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hconn : IsConnected Q) (hnot : ¬ IsPSD (cartan Q)) : IsWild Q

end QuiverMutation
