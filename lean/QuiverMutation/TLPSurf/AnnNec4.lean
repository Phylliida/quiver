import QuiverMutation.TLPSurf.AnnNec3

/-!
# Necessity: spread and peripheral below bridges (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Necessary bounds between families": re-cutting
along any bridge `z` reduces to the cut (`nec_cut_bridge`, `nec_cut_out`, `nec_cut_in`).

* `nec_br_per`: `H A ≤ H z ≤ H A + 1` for every bridge `z` and peripheral `A`;
* `nec_br_br`: `|H z - H z'| ≤ 1` for bridges;
* **`nec_spread`**, **`nec_per_le`**: conditions (1) and (2) of the test.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

namespace ASt

/-- Re-cutting along a bridge keeps TLP and the heights. -/
lemma recut_data (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {z : Fin (m + 1)} (hz : z ≠ x.c)
    (hb : IsBr p (x.T z)) :
    TLP (x.recutTo z hz hb).B o ∧ HasCut (x.recutTo z hz hb).B o ((x.recutTo z hz hb).D H) ∧
    (x.recutTo z hz hb).c = z ∧ ∀ i, (IsBr p ((x.recutTo z hz hb).T i) ↔ IsBr p (x.T i)) ∧
      (IsOut p ((x.recutTo z hz hb).T i) ↔ IsOut p (x.T i)) ∧
      (IsIn p ((x.recutTo z hz hb).T i) ↔ IsIn p (x.T i)) := by
  refine ⟨by rw [x.recutTo_B hz hb]; exact htlp,
    transfer (x.recutTo_B hz hb) (fun i j h => x.recutTo_gP hz hb (ne_of_gt h)) hd, rfl,
    fun i => recut_kind x.h hz (Prod.mk.eta).symm hb i⟩

/-- **A bridge against a peripheral arc**: `H A ≤ H z ≤ H A + 1`. -/
theorem nec_br_per (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {z A : Fin (m + 1)}
    (hz : IsBr p (x.T z)) (hA : ¬ IsBr p (x.T A)) : H A - H z ≤ 0 ∧ H z - H A ≤ 1 := by
  have key : ∀ y : ASt p q m, TLP y.B o → HasCut y.B o (y.D H) → ¬ IsBr p (y.T A) →
      H A - H y.c ≤ 0 ∧ H y.c - H A ≤ 1 := by
    intro y ht hd' hA'
    have hAc : A ≠ y.c := fun e => hA' (e ▸ y.h.br_cut)
    rcases y.h.kind A with ⟨h, -⟩ | ⟨-, ho, -⟩ | ⟨-, -, hi⟩
    · exact absurd h hA'
    · exact y.nec_cut_out ht hd' hAc ho
    · exact y.nec_cut_in ht hd' hAc hi
  by_cases hzc : z = x.c
  · rw [hzc]; exact key x htlp hd hA
  · obtain ⟨h1, h2, h3, h4⟩ := x.recut_data htlp hd hzc hz
    have := key _ h1 h2 (fun h => hA ((h4 A).1.1 h))
    rw [h3] at this; exact this

/-- **Two bridges**: `|H z - H z'| ≤ 1`. -/
theorem nec_br_br (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {z z' : Fin (m + 1)}
    (hz : IsBr p (x.T z)) (hz' : IsBr p (x.T z')) : H z - H z' ≤ 1 := by
  by_cases he : z = z'
  · rw [he]; simp
  have key : ∀ y : ASt p q m, TLP y.B o → HasCut y.B o (y.D H) → z' ≠ y.c →
      IsBr p (y.T z') → H y.c - H z' ≤ 1 := by
    intro y ht hd' hne hb
    exact (y.nec_cut_bridge ht hd' hne hb).1
  by_cases hzc : z = x.c
  · rw [hzc] at he ⊢; exact key x htlp hd (Ne.symm he) hz'
  · obtain ⟨h1, h2, h3, h4⟩ := x.recut_data htlp hd hzc hz
    have := key _ h1 h2 (by rw [h3]; exact Ne.symm he) ((h4 z').1.2 hz')
    rw [h3] at this; exact this

/-- **Condition (1): spread at most one.** -/
theorem nec_spread (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) (i j : Fin (m + 1)) : H i - H j ≤ 1 := by
  have hc := x.h.br_cut
  by_cases hi : IsBr p (x.T i) <;> by_cases hj : IsBr p (x.T j)
  · exact x.nec_br_br htlp hd hi hj
  · exact (x.nec_br_per htlp hd hi hj).2
  · have := (x.nec_br_per htlp hd hj hi).1; omega
  · have h1 := (x.nec_br_per htlp hd hc hi).1
    have h2 := (x.nec_br_per htlp hd hc hj).2
    omega

/-- **Condition (2): peripheral heights at most bridge heights.** -/
theorem nec_per_le (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) (i j : Fin (m + 1))
    (hi : ¬ IsBr p (x.T i)) (hj : IsBr p (x.T j)) : H i ≤ H j := by
  have := (x.nec_br_per htlp hd hj hi).1; omega

end ASt

end QuiverMutation.TLP.Annulus
