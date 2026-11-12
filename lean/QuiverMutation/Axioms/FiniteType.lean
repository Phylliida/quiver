import QuiverMutation.Spectral

/-!
# Axiom: weights in the mutation classes of Dynkin and affine quivers

**Literature.** Let `Q` be a connected acyclic quiver whose Coxeter transformation has no eigenvalue
of modulus `> 1` (`¬ IsWild Q`).

* By A'Campo (*Sur les valeurs propres de la transformation de Coxeter*, Invent. Math. 33 (1976))
  and Howlett (*Coxeter groups and M-matrices*, Bull. LMS 14 (1982)), `Q` is then of Dynkin or
  affine type: for a connected wild quiver the spectral radius of `Φ_Q` exceeds `1`.
* Dynkin quivers are of finite cluster type (Fomin–Zelevinsky, *Cluster algebras II*, Invent. Math.
  154 (2003)) and affine quivers are of finite mutation type (Buan–Reiten, *Acyclic quivers of
  finite mutation type*, IMRN 2006; Felikson–Shapiro–Tumarkin, *Skew-symmetric cluster algebras of
  finite mutation type*, JEMS 14 (2012)).
* In a finite mutation class of a connected quiver with at least `3` vertices every weight is at
  most `2` (FST, *loc. cit.*, §2; a weight `≥ 3` on a connected rank-3 subquiver generates
  infinitely many weights). In rank `≤ 2`, mutation only changes signs, and a connected non-wild
  rank-2 quiver has weight `≤ 2` (the Kronecker quiver is affine).

Used only for the finite-type case of the small-seed bound (`SmallFinite.lean`).
-/

namespace QuiverMutation

/-- **Weights in finite-type and affine mutation classes are at most `2`.** -/
axiom finiteType_weights {n : ℕ} (Q : Mat n) (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hconn : IsConnected Q) (hnw : ¬ IsWild Q) (ks : List (Fin n)) (i j : Fin n) :
    |mutateSeq ks Q i j| ≤ 2

end QuiverMutation
