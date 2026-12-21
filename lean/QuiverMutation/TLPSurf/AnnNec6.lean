import QuiverMutation.TLPSurf.AnnNec5

/-!
# Necessity within a boundary: disjoint arcs (TLPSURF5, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Necessary bounds within a boundary", "Disjoint
interiors". On a boundary `lo, …, lo + s` (`IsBd`), for peripheral labels `X = (x1, x2)` left of
`Y = (y1, y2)` (`x2 ≤ y1`):

* `relD1`: `H X ≤ H Y` by two face stages through `(x1, y2)`;
* `relD2`: `H Y ≤ H X`: faces reduce to `X = (lo, x2)`, `Y = (y1, lo + s)`, and then the 2-path
  `X → c → Y` through the cut has degree sum `1 + H Y - H X` (`D2Core`, proved for the outer
  boundary in `d2core_out` and for the inner boundary in `d2core_in`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

namespace ASt

/-- **Disjoint, `H X ≤ H Y`** for `X` left of `Y` on one boundary. -/
theorem relD1 {lo s : ℕ} (hb : IsBd p q lo s) (y : ASt p q m) {X Y : Fin (m + 1)}
    {x1 x2 y1 y2 : ℕ} (hX : y.T X = (x1, x2)) (hY : y.T Y = (y1, y2)) (h1 : lo ≤ x1)
    (h2 : x1 + 2 ≤ x2) (h3 : x2 ≤ y1) (h4 : y1 + 2 ≤ y2) (h5 : y2 ≤ lo + s) : y.Rel X Y 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(x2, y2), (x1, y2)] (by lst_tac) (by lst_tac) hX hY (by lst_tac) (by lst_tac)
    (fun y' hc hE hX' hY' => ?_)
  obtain ⟨Z, hZ, -⟩ := y'.label_at (hE (x1, y2) (by simp)) (by simp only; omega)
    (by simp only; omega)
  refine Rel.faceL (g := Z) (fun H hd => y'.le_ab_ae hd (by omega) (hE (x2, y2) (by simp)) hX' hZ
    (hb.nbr (by simp only; omega) (by simp only; omega))
    (hb.nbr (by simp only; omega) (by simp only; omega))) ?_
  refine Rel.ins y' [(x1, y1)] (by lst_tac) (by lst_tac) hZ hY' (by lst_tac) (by lst_tac)
    (fun y'' hc' hE' hZ' hY'' => Rel.final fun H hd _ => ?_)
  have := y''.le_ae_be hd (show x1 < y1 by omega) (hE' (x1, y1) (by simp)) hZ' hY''
    (hb.nbr (by simp only; omega) (by simp only; omega))
    (hb.nbr (by simp only; omega) (by simp only; omega))
  omega

/-- The core of the wrap test on a boundary: `X = (lo, x2)` left of `Y = (y1, lo + s)`. -/
def D2Core (p q m lo s : ℕ) : Prop :=
  ∀ (y : ASt p q m) (X Y : Fin (m + 1)) (x2 y1 : ℕ), lo + 2 ≤ x2 → x2 ≤ y1 → y1 + 2 ≤ lo + s →
    y.T X = (lo, x2) → y.T Y = (y1, lo + s) → y.Rel Y X 0

/-- The wrap test with `X = (lo, x2)`. -/
theorem relD2_y {lo s : ℕ} (hb : IsBd p q lo s) (hc : D2Core p q m lo s) (y : ASt p q m)
    {X Y : Fin (m + 1)} {x2 y1 y2 : ℕ} (hX : y.T X = (lo, x2)) (hY : y.T Y = (y1, y2))
    (h2 : lo + 2 ≤ x2) (h3 : x2 ≤ y1) (h4 : y1 + 2 ≤ y2) (h5 : y2 ≤ lo + s) : y.Rel Y X 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  rcases Nat.lt_or_ge y2 (lo + s) with h6 | h6
  · refine Rel.ins y [(y2, lo + s), (y1, lo + s)] (by lst_tac) (by lst_tac) hY hX (by lst_tac)
      (by lst_tac) (fun y' _ hE hY' hX' => ?_)
    obtain ⟨Z, hZ, -⟩ := y'.label_at (hE (y1, lo + s) (by simp)) (by simp only; omega)
      (by simp only; omega)
    exact Rel.faceL (g := Z) (fun H hd => y'.le_ab_ae hd h6 (hE (y2, lo + s) (by simp)) hY' hZ
      (hb.nbr (by simp only; omega) (by simp only; omega))
      (hb.nbr (by simp only; omega) (by simp only; omega)))
      (hc y' X Z x2 y1 h2 h3 (by omega) hX' hZ)
  · have : y2 = lo + s := by omega
    subst this
    exact hc y X Y x2 y1 h2 h3 h4 hX hY

/-- **Disjoint, `H Y ≤ H X`** for `X` left of `Y` on one boundary (the wrap test). -/
theorem relD2 {lo s : ℕ} (hb : IsBd p q lo s) (hc : D2Core p q m lo s) (y : ASt p q m)
    {X Y : Fin (m + 1)} {x1 x2 y1 y2 : ℕ} (hX : y.T X = (x1, x2)) (hY : y.T Y = (y1, y2))
    (h1 : lo ≤ x1) (h2 : x1 + 2 ≤ x2) (h3 : x2 ≤ y1) (h4 : y1 + 2 ≤ y2) (h5 : y2 ≤ lo + s) :
    y.Rel Y X 0 := by
  have hb' := hb; unfold IsBd at hb'
  have hp := y.h.hp; have hq := y.h.hq
  rcases Nat.lt_or_ge lo x1 with h6 | h6
  · refine Rel.ins y [(lo, x1), (lo, x2)] (by lst_tac) (by lst_tac) hY hX (by lst_tac)
      (by lst_tac) (fun y' _ hE hY' hX' => ?_)
    obtain ⟨Z, hZ, -⟩ := y'.label_at (hE (lo, x2) (by simp)) (by simp only; omega)
      (by simp only; omega)
    exact Rel.faceR (g := Z) (relD2_y hb hc y' hZ hY' (by omega) h3 h4 h5)
      (fun H hd => y'.le_ae_be hd h6 (hE (lo, x1) (by simp)) hZ hX'
        (hb.nbr (by simp only; omega) (by simp only; omega))
        (hb.nbr (by simp only; omega) (by simp only; omega)))
  · have : x1 = lo := by omega
    subst this
    exact relD2_y hb hc y hX hY h2 h3 h4 h5

/-- **The wrap test on the outer boundary**: faces `(0, x2, N-1)` and `(y1, p, p+1)` at the two
copies of the cut give the 2-path `X → c → Y`. -/
theorem d2core_out : D2Core p q m 0 p := by
  intro y X Y x2 y1 h2 h3 h4 hX hY
  simp only [Nat.zero_add] at h2 h4 hX hY
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(y1, p + 1), (x2, p + q + 1)] (by lst_tac) (by lst_tac) hY hX (by lst_tac)
    (by lst_tac) (fun y' _ hE hY' hX' => Rel.final fun H hd hn => ?_)
  have hsX : Sits p y'.c y'.T X (0, x2) := Or.inl hX'.symm
  have hsY : Sits p y'.c y'.T Y (y1, p) := Or.inl hY'.symm
  have hs1 : Sits p y'.c y'.T y'.c (0, p + q + 1) := y'.h.sits_cut
  have hs2 : Sits p y'.c y'.T y'.c (p, p + 1) := sits_s2
  have a1 := y'.h.face_ab_ae (a := 0) (b := x2) (e := p + q + 1) (by omega)
    (hE _ (by simp)) hsX hs1
  have a2 := y'.h.face_be_ab (a := y1) (b := p) (e := p + 1) (hE _ (by simp)) hs2 hsY
  have d1 := y'.deg_face hd hsX hs1 a1
  have d2 := y'.deg_face hd hs2 hsY a2
  have n := hn _ _ _ a1 a2
  unfold D at n
  rw [y'.h.gP_eq_gC hsX hs1, y'.h.gP_eq_gC hs2 hsY] at n
  unfold gC IsBr at d1 d2 n; simp only at d1 d2 n
  split_ifs at d1 d2 n <;> omega

/-- **The wrap test on the inner boundary**: faces `(p, p+1, x2)` and `(0, y1, N-1)`. -/
theorem d2core_in : D2Core p q m (p + 1) q := by
  intro y X Y x2 y1 h2 h3 h4 hX hY
  have hp := y.h.hp; have hq := y.h.hq
  refine Rel.ins y [(p, x2), (0, y1)] (by lst_tac) (by lst_tac) hY hX (by lst_tac)
    (by lst_tac) (fun y' _ hE hY' hX' => Rel.final fun H hd hn => ?_)
  have hsX : Sits p y'.c y'.T X (p + 1, x2) := Or.inl hX'.symm
  have hsY : Sits p y'.c y'.T Y (y1, p + 1 + q) := Or.inl hY'.symm
  have hsY' : Sits p y'.c y'.T Y (y1, p + q + 1) := by
    rw [show p + q + 1 = p + 1 + q by omega]; exact hsY
  have hs1 : Sits p y'.c y'.T y'.c (0, p + q + 1) := y'.h.sits_cut
  have hs2 : Sits p y'.c y'.T y'.c (p, p + 1) := sits_s2
  have a1 := y'.h.face_be_ab (a := p) (b := p + 1) (e := x2) (hE _ (by simp)) hsX hs2
  have a2 := y'.h.face_ae_be (a := 0) (b := y1) (e := p + q + 1) (by omega) (hE _ (by simp))
    hs1 hsY'
  have d1 := y'.deg_face hd hsX hs2 a1
  have d2 := y'.deg_face hd hs1 hsY' a2
  have n := hn _ _ _ a1 a2
  unfold D at n
  rw [y'.h.gP_eq_gC hsX hs2, y'.h.gP_eq_gC hs1 hsY'] at n
  unfold gC IsBr at d1 d2 n; simp only at d1 d2 n
  split_ifs at d1 d2 n <;> omega

end ASt

end QuiverMutation.TLP.Annulus
