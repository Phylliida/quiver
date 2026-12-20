import QuiverMutation.TLPSurf.TypeA
import QuiverMutation.TLPSurf.LiftSpec

/-!
# TLPSURF: TLP criteria for surface-type mutation classes (index)

Source: [P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A";
`P10-RESULTS.md` item 13.

**General (`Deg.lean`)**: `HasCut`, `dstep` (degrees after a move with sign `s`), `hasCut_lStep`,
`exists_step` (legal sign from `{0,1}` degrees), `family_run`, `family_tlpOnline`.

**Type A model (`PolyGeom`, `PolyMat`, `PolyMut`, `PolyReach`)**: chords `(a, b)` of the convex
`N`-gon, `IsTri N T` (labelled triangulations), `polyB N T` (signed adjacency matrix: faces
`ab → ac → bc → ab`), `gref T` (reference degrees, `1` on `bc → ab`); `flip`, `isTri_flip`,
`flip_flip`, `eq_flipD_of_isTri`; `polyB_flip` (flip = mutation); `flip_cases` (reference degrees
change by formal plus/minus); `exists_insert(_list)` (insertion of chords by flips),
`exists_fan`, `fan_topological`.

**M1 (`TypeASuff`, `TypeA`, `LiftSpec`)**: `mT` (`= min {r : x ≤ T^r y}`, `mT_spec`), `phat`,
`exists_ref`, `test_of_tlp`, **`tlp_typeA_iff`**, **`tlpOnline_typeA`**, `tlp_iff_tlpOnline_typeA`.
-/

namespace QuiverMutation.TLP.Polygon

open QuiverMutation QuiverMutation.TLP

variable {n N : ℕ}

/-- M1: the type A TLP criterion. -/
example {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (o : Equiv.Perm (Fin n)) :
    TLP (polyB N T) o ↔ ∃ p : Fin n → ℤ,
      (∀ i j, 0 < polyB N T i j → cutDeg o i j = gref T i j + p j - p i) ∧
      ∀ i j, p i - p j ≤ mT N (T i) (T j) :=
  tlp_typeA_iff hT o

/-- M1: a passing order is online TLP. -/
example {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {o : Equiv.Perm (Fin n)} {p : Fin n → ℤ}
    (hd : ∀ i j, 0 < polyB N T i j → cutDeg o i j = gref T i j + p j - p i)
    (ht : ∀ i j, p i - p j ≤ mT N (T i) (T j)) : TLPOnline (polyB N T) o :=
  tlpOnline_typeA hT hd ht

/-- M1: the bound is `min {r ∈ ℤ : x ≤ T^r y}`. -/
example {x y : ℕ × ℕ} (hx : x.1 < x.2 ∧ x.2 < N) (hy : y.1 < y.2 ∧ y.2 < N) (r : ℤ) :
    ((x.1 : ℤ) ≤ ((liftPerm N ^ r) ((y.1 : ℤ), (y.2 : ℤ))).1 ∧
      (x.2 : ℤ) ≤ ((liftPerm N ^ r) ((y.1 : ℤ), (y.2 : ℤ))).2) ↔ mT N x y ≤ r :=
  mT_spec hx hy r

/-- Flips are mutations. -/
example {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (k : Fin n) :
    polyB N (flip N T k) = mutate k (polyB N T) := polyB_flip hT k

end QuiverMutation.TLP.Polygon
