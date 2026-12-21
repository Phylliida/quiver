import QuiverMutation.TLPSurf.AnnNec9

/-!
# Affine type A: the TLP criterion for annulus triangulations (TLPSURF4, M3)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of affine type A" (Theorem; "The
cyclic list and the test", "Sufficiency", "Necessary bounds between families");
`P10-RESULTS.md` item 15.

Model (`AnnModel.lean`): an annulus with `p ≥ 1` outer and `q ≥ 1` inner marked points, a
triangulation cut along a bridge `c` (`AnnTri p q c T`), its signed adjacency matrix `annB p q c T`,
the reference degrees `gP p T` of [P10] (`0` between bridges, `1` from a bridge to a sector base,
ordinary type A degrees inside sectors) and the test `Test p q T H` (spread at most one,
peripheral heights at most bridge heights, equal peripheral heights on each boundary with at least
four marked points).

* **`tlpOnline_affineA`**: an order whose cut degrees are `gP + δH` with `H` passing the test is
  online TLP (sufficiency).
* **`tlp_affineA_nec`**: a TLP order has cut degrees `gP + δH` with `H` of spread at most one and
  peripheral heights at most bridge heights (necessity of consistency and conditions (1), (2)).
* **`tlp_affineA_iff_small`**: the full criterion when both boundaries have at most three marked
  points (condition (3) is then empty).
* **`tlp_affineA_iff`** (TLPSURF5): the full criterion [P10, affine A, Theorem]: TLP holds iff the
  cut degrees are `gP + δH` for heights `H` passing the test; necessity of condition (3) (equal
  peripheral heights on a boundary with at least four marked points) is `ASt.nec_outer`,
  `ASt.nec_inner` (`AnnNec5`–`AnnNec9`, "Necessary bounds within a boundary").
* **`tlp_iff_tlpOnline_affineA`**: TLP and online TLP agree on annulus triangulations.
-/

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP

variable {m p q : ℕ}

/-- **Sufficiency, online** [P10, affine A, "Sufficiency"]. -/
theorem tlpOnline_affineA {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    {o : Equiv.Perm (Fin (m + 1))} {H : Fin (m + 1) → ℤ}
    (hd : ∀ i j, 0 < annB p q c T i j → cutDeg o i j = gP p T i j + H j - H i)
    (ht : Test p q T H) : TLPOnline (annB p q c T) o :=
  tlpOnline_of_test ⟨c, T, hT⟩ hd ht

/-- **Necessity of consistency and of conditions (1), (2)** [P10, affine A, "Necessary bounds
between families"]. -/
theorem tlp_affineA_nec {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP (annB p q c T) o) :
    ∃ H : Fin (m + 1) → ℤ,
      (∀ i j, 0 < annB p q c T i j → cutDeg o i j = gP p T i j + H j - H i) ∧
      (∀ i j, H i - H j ≤ 1) ∧ (∀ i j, ¬ IsBr p (T i) → IsBr p (T j) → H i ≤ H j) := by
  set x : ASt p q m := ⟨c, T, hT⟩
  obtain ⟨H, hd⟩ := x.exists_heights_of_tlp htlp
  exact ⟨H, hd, x.nec_spread htlp hd, x.nec_per_le htlp hd⟩

/-- **The criterion for boundaries with at most three marked points.** -/
theorem tlp_affineA_iff_small {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    (hp3 : p ≤ 3) (hq3 : q ≤ 3) (o : Equiv.Perm (Fin (m + 1))) :
    TLP (annB p q c T) o ↔ ∃ H : Fin (m + 1) → ℤ,
      (∀ i j, 0 < annB p q c T i j → cutDeg o i j = gP p T i j + H j - H i) ∧ Test p q T H := by
  constructor
  · intro htlp
    obtain ⟨H, hd, h1, h2⟩ := tlp_affineA_nec hT htlp
    exact ⟨H, hd, h1, h2, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · rintro ⟨H, hd, ht⟩
    exact (tlpOnline_affineA hT hd ht).tlp

/-- **The TLP criterion for affine type A** [P10, "All ranks of affine type A", Theorem]: for a
triangulation of the annulus with `p` outer and `q` inner marked points, cut along the bridge `c`,
an order is totally linearly proper iff its cut degrees on the arrows are `gP + δH` for heights `H`
with spread at most one, peripheral heights at most bridge heights, and equal peripheral heights on
each boundary with at least four marked points. -/
theorem tlp_affineA_iff {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    (o : Equiv.Perm (Fin (m + 1))) :
    TLP (annB p q c T) o ↔ ∃ H : Fin (m + 1) → ℤ,
      (∀ i j, 0 < annB p q c T i j → cutDeg o i j = gP p T i j + H j - H i) ∧ Test p q T H := by
  constructor
  · intro htlp
    set x : ASt p q m := ⟨c, T, hT⟩
    obtain ⟨H, hd⟩ := x.exists_heights_of_tlp htlp
    exact ⟨H, hd, x.nec_spread htlp hd, x.nec_per_le htlp hd,
      fun hp4 i j hi hj => x.nec_outer htlp hd hp4 hi hj,
      fun hq4 i j hi hj => x.nec_inner htlp hd hq4 hi hj⟩
  · rintro ⟨H, hd, ht⟩
    exact (tlpOnline_affineA hT hd ht).tlp

/-- **TLP and online TLP agree** on annulus triangulations [P10, affine A, Theorem: "The test also
decides existence of an online strategy"]. -/
theorem tlp_iff_tlpOnline_affineA {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ}
    (hT : AnnTri p q c T) (o : Equiv.Perm (Fin (m + 1))) :
    TLP (annB p q c T) o ↔ TLPOnline (annB p q c T) o := by
  constructor
  · intro htlp
    obtain ⟨H, hd, ht⟩ := (tlp_affineA_iff hT o).1 htlp
    exact tlpOnline_affineA hT hd ht
  · exact fun h => h.tlp

end QuiverMutation.TLP.Annulus
