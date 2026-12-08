import QuiverMutation.FiniteType.Main

/-!
# Theorem 1: 2-finite ⇔ Dynkin, uniqueness of the type (FZFT)

[FZII] S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math. 154 (2003),
arXiv:math/0208229 (`docs/papers/fomin-zelevinsky-II-math0208229/caII.tex`). For skew-symmetric matrices
(quivers) the 2-finiteness condition `|b'_ij b'_ji| ≤ 3` of [FZII, §8] reads `|b'_ij| ≤ 1`, and only the
simply-laced Dynkin diagrams `A_n`, `D_n`, `E_6`, `E_7`, `E_8` occur.

* `twoFinite_iff_dynkin` — [FZII, Thm 8.6] with [FZII, Thm 8.1] and its converse (quiver case): a connected
  skew-symmetric `B` is 2-finite iff it is mutation equivalent to an orientation of a Dynkin diagram.
* `orientations_mutEquiv` — [FZII, Thm 8.6, second claim; Prop. 9.1]: all orientations of the same Dynkin
  diagram are mutation equivalent.
* `dynkin_type_unique` — the Dynkin type of a 2-finite quiver is unique ([FZII, Thm 1.4]; here by the
  invariance of `det (cartan Q)` on acyclic quivers).
-/

namespace QuiverMutation

namespace FiniteType

variable {n : ℕ}

/-- Every orientation of a Dynkin diagram is mutation equivalent to the standard one. -/
theorem IsOrientationOf.mutEquiv_quiver {X : DynkinFamily} (hX : X.Valid n) {Q : Mat n}
    (hQ : IsOrientationOf X Q) : MutEquiv Q (X.quiver n) := by
  obtain ⟨hQs, σ, hσ⟩ := hQ
  have hf := forest_of_twoFinite_acyclic (X.quiver_isSkew n) (X.twoFinite hX) (X.quiver_upper n).isAcyclic
  obtain ⟨ks, hks⟩ := CKFin.mutEquiv_of_reflTransGen (CKFin.bgp (X.quiver_isSkew n)
    (X.quiver_upper n).isAcyclic hf (Q' := relabel σ Q) (fun i j => hQs _ _) fun i j => hσ i j)
  have h1 : MutEquiv (X.quiver n) (relabel σ Q) := ⟨ks, 1, by rw [hks, relabel_one]⟩
  exact (mutEquiv_relabel Q σ).symm.trans (MutEquiv.symm h1)

/-- **All orientations of one Dynkin diagram are mutation equivalent** ([FZII, Thm 8.6], second claim). -/
theorem orientations_mutEquiv {X : DynkinFamily} (hX : X.Valid n) {Q Q' : Mat n} (hQ : IsOrientationOf X Q)
    (hQ' : IsOrientationOf X Q') : MutEquiv Q Q' :=
  (hQ.mutEquiv_quiver hX).trans (hQ'.mutEquiv_quiver hX).symm

/-- **Theorem 1 ([FZII, Thm 8.6 / 8.1], quivers).** A connected skew-symmetric `B` on `n ≥ 1` vertices is
2-finite (every mutation equivalent `B'` has `|b'_ij b'_ji| ≤ 3`) iff it is mutation equivalent to an
orientation of one of the Dynkin diagrams `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E_6`, `E_7`, `E_8`. -/
theorem twoFinite_iff_dynkin {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) (hn : 0 < n) :
    TwoFiniteFZ B ↔ ∃ X : DynkinFamily, X.Valid n ∧ ∃ Q : Mat n, IsOrientationOf X Q ∧ MutEquiv B Q := by
  rw [twoFiniteFZ_iff hB]
  constructor
  · intro h2
    obtain ⟨X, hX, hm⟩ := dynkin_of_twoFinite n B hB hconn hn h2
    exact ⟨X, hX, X.quiver n, isOrientationOf_quiver X n, hm⟩
  · rintro ⟨X, hX, Q, hQ, hm⟩
    exact (X.twoFinite hX).of_mutEquiv ((hm.trans (hQ.mutEquiv_quiver hX)).symm)

/-- **Uniqueness of the Dynkin type** ([FZII, Thm 1.4]): if `B` is mutation equivalent to orientations of the
Dynkin diagrams `X_n` and `Y_n`, then `X = Y`. -/
theorem dynkin_type_unique {B : Mat n} {X Y : DynkinFamily} (hX : X.Valid n) (hY : Y.Valid n) {Q Q' : Mat n}
    (hQ : IsOrientationOf X Q) (hQ' : IsOrientationOf Y Q') (hm : MutEquiv B Q) (hm' : MutEquiv B Q') :
    X = Y :=
  DynkinFamily.eq_of_mutEquiv hX hY
    ((((hQ.mutEquiv_quiver hX).symm.trans hm.symm).trans hm').trans (hQ'.mutEquiv_quiver hY))

end FiniteType

end QuiverMutation
