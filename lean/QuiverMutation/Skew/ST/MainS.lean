import QuiverMutation.Skew.ST.DescentP4S

/-! # The Speyer–Thomas characterization for skew-symmetrizable exchange matrices -/

namespace QuiverMutation.Skew

open QuiverMutation.SignCohSym

/-- **Speyer–Thomas, Theorem 1.4**, for an upper-labelled skew-symmetrizable exchange matrix
(D. Speyer and H. Thomas, *Acyclic cluster algebras revisited*, arXiv:1203.0277).
A family is the `c`-vector family of a seed up to permutation if and only if its vectors are real roots,
distinct same-sign vectors have nonpositive pairing, and the reflections multiply to the Coxeter element
in an order with positive vectors first. -/
theorem speyerThomasS {n : ℕ} (d : Fin n → ℤ) (B : Mat n) (h : IsSymz d B)
    (hup : UpperLabelled B) : SpeyerThomasS d B := by
  obtain ⟨S, hS⟩ := exists_realizing h
  have hR : RealS S d B := ⟨h, hup, hS⟩
  intro v
  exact ⟨speyerThomasS_onlyIf h hup v, reachable_of_conditions hR (ncConnectedS hR) v⟩

end QuiverMutation.Skew
