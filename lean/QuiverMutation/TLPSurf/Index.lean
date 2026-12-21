import QuiverMutation.TLPSurf.TypeA
import QuiverMutation.TLPSurf.LiftSpec
import QuiverMutation.TLPSurf.TypeD
import QuiverMutation.TLPSurf.AffineA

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

**M2 type D (`DModel`, `DMat`, `DGeom`, `DQuad`, `DCompl`, `DFlip`, `DFaces`, `DMut`, `DMutS`,
`DFlipMut`, `DGauge`, `DNbr`, `DGaugeFlip`, `DSuff`, `DReach`, `TypeDSuff`, `DNec1`–`DNec10`,
`TypeD`)**: tagged triangulations `IsDTri n T` of the once-punctured `n`-gon in periodic coordinates;
`polyD n T` (sum over faces); flips `dflip` with `isDTri_dflip`, `dflip_dflip` and **`polyD_dflip`**
(every flip is the mutation); the bound `mD`; gauge certificates of all flips (`gauge_dflip`);
reference order from a folded fan (`exists_refD`); sufficiency via `phatD` (`tlpOnline_typeD`);
necessity by words reaching folds and fans (`test_of_tlpD`); **`tlp_typeD_iff`**,
**`tlpOnline_typeD`**, `tlp_iff_tlpOnline_typeD`.

**M3 affine type A (`AnnModel`, `AnnArr`, `AnnFlip`, `AnnCut`, `AnnGauge`, `AnnState`, `AnnStrat`,
`AnnStrat2`, `AnnStrat3`, `AnnSuff`, `AnnRef`, `AnnNec1`–`AnnNec9`, `AffineA`; TLPSURF4,
TLPSURF5)**: annulus triangulations cut along a bridge `c` (`AnnTri p q c T`), matrix `annB`
(chord sum, the cut sits on two sides), reference degrees `gP` of [P10], test `Test`; flips away
from the cut are mutations (`annB_aflip`), re-cutting along another bridge keeps the matrix
(`annB_recut`), so every mutation is a flip (`ASt.step_B`); weak gauge certificates
(`wcert_aflip`); the strategy for all ten
quadrilateral types (`AnnStrat2`, `AnnStrat3`); reference order from the zigzag (`ASt.exists_refA`);
**`tlpOnline_affineA`** (sufficiency), **`tlp_affineA_nec`** (consistency, spread, peripheral ≤
bridge), **`tlp_affineA_iff_small`** (full criterion for boundaries with ≤ 3 marked points);
necessity of equal peripheral heights on a boundary with ≥ 4 marked points by staged comparisons
(`ASt.Rel`, `AnnNec5`; disjoint arcs `relD1`, `relD2`; nested arcs `relN1`, `relN2` with flips and
translations by re-cutting; `ASt.nec_outer`, `ASt.nec_inner`); **`tlp_affineA_iff`** (the full
criterion) and **`tlp_iff_tlpOnline_affineA`**.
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

namespace QuiverMutation.TLP.Punctured

open QuiverMutation

/-- M2: flips of tagged triangulations are mutations. -/
example {n m : ℕ} {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) (k : Fin m) :
    IsDTri n (dflip n T k) ∧ dflip n (dflip n T k) k = T ∧
      polyD n (dflip n T k) = mutate k (polyD n T) :=
  ⟨isDTri_dflip hT hn k, dflip_dflip hT hn k, polyD_dflip hT hn k⟩

/-- M2: the type D TLP criterion. -/
example {n m : ℕ} (hn : 3 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) (o : Equiv.Perm (Fin m)) :
    TLP.TLP (polyD n T) o ↔ ∃ p : Fin m → ℤ,
      (∀ i j, 0 < polyD n T i j → TLP.cutDeg o i j = mD n (T i) (T j) + p j - p i) ∧
      ∀ i j, p i - p j ≤ mD n (T i) (T j) :=
  tlp_typeD_iff hn hT o

/-- M2: a passing order is online TLP. -/
example {n m : ℕ} (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {o : Equiv.Perm (Fin m)}
    {p : Fin m → ℤ} (hd : TLP.HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i))
    (htest : TestD n T p) : TLP.TLPOnline (polyD n T) o :=
  tlpOnline_typeD hn hT hd htest

end QuiverMutation.TLP.Punctured

namespace QuiverMutation.TLP.Annulus

open QuiverMutation

/-- M3: flips away from the cut are mutations. -/
example {m p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    {k : Fin (m + 1)} (hk : k ≠ c) :
    AnnTri p q c (aflip p q c T k) ∧ annB p q c (aflip p q c T k) = mutate k (annB p q c T) :=
  ⟨hT.aflip k, annB_aflip hT hk⟩

/-- M3: sufficiency of the affine A test. -/
example {m p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    {o : Equiv.Perm (Fin (m + 1))} {H : Fin (m + 1) → ℤ}
    (hd : ∀ i j, 0 < annB p q c T i j → TLP.cutDeg o i j = gP p T i j + H j - H i)
    (ht : Test p q T H) : TLP.TLPOnline (annB p q c T) o :=
  tlpOnline_affineA hT hd ht

/-- M3: the criterion for boundaries with at most three marked points. -/
example {m p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    (hp3 : p ≤ 3) (hq3 : q ≤ 3) (o : Equiv.Perm (Fin (m + 1))) :
    TLP.TLP (annB p q c T) o ↔ ∃ H : Fin (m + 1) → ℤ,
      (∀ i j, 0 < annB p q c T i j → TLP.cutDeg o i j = gP p T i j + H j - H i) ∧ Test p q T H :=
  tlp_affineA_iff_small hT hp3 hq3 o

/-- M3: the TLP criterion for affine type A (all boundary sizes). -/
example {m p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    (o : Equiv.Perm (Fin (m + 1))) :
    TLP.TLP (annB p q c T) o ↔ ∃ H : Fin (m + 1) → ℤ,
      (∀ i j, 0 < annB p q c T i j → TLP.cutDeg o i j = gP p T i j + H j - H i) ∧ Test p q T H :=
  tlp_affineA_iff hT o

/-- M3: TLP and online TLP agree for affine type A. -/
example {m p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    (o : Equiv.Perm (Fin (m + 1))) :
    TLP.TLP (annB p q c T) o ↔ TLP.TLPOnline (annB p q c T) o :=
  tlp_iff_tlpOnline_affineA hT o

end QuiverMutation.TLP.Annulus
