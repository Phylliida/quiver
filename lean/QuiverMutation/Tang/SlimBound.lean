import QuiverMutation.Tang.SlimLift
import QuiverMutation.Tang.FrameP

/-!
# Q6 for the slim matrix with a bound parameter instead of `K*` (bit-size reduction, part of B-I1)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.2 (reduction R2).

The committed `rowOrbit_iff_mutEquivS` (`Tang/SlimLift.lean`) needs frozen scales `p_f > Kstar E`, the
largest entry of `E`. The generic Q6 (`gMutEquiv_M7G_iff`, `Tang/Q6Gen.lean`) only needs a bound `Kst`
such that every old active row has a nonzero active entry of absolute value `≤ Kst`. Here:

* `rowHyp_M6S_le`: `RowHyp (M6S S E d) Kst` as soon as every row of `E` has a nonzero entry of absolute
  value `≤ Kst` and `2 ≤ Kst`;
* **`rowOrbit_iff_mutEquivS_le`**: the slim intermediate theorem with any such `Kst` and scales `p_f > Kst`;
* `rowHyp_M6S_EmatP`, **`rowOrbit_iff_mutEquivS_EmatP`**: for the per-pair matrix `EmatP v`
  (`Tang/FrameP.lean`) the bound is `4`, so frozen scales `p_f > 4` suffice.
-/

namespace Tang

open QuiverMutation Matrix

variable {K R P : Type*} [DecidableEq K] [DecidableEq R]

/-- The slim matrix satisfies the row hypotheses of the generic Q6 for any bound `Kst ≥ 2` that
bounds a nonzero entry of every row of `E`. -/
theorem rowHyp_M6S_le [Fintype K] [Fintype R] (S : SlimData K R P) {E : Matrix K K ℤ} (hE : EHyp E)
    {Kst : ℕ} (hK : 2 ≤ Kst) (hrow : ∀ s, ∃ t, E s t ≠ 0 ∧ |E s t| ≤ Kst) (d : R → K → ℤ) :
    RowHyp (M6S S E d) Kst where
  skew := (rowHyp_M6S S hE d).skew
  even := (rowHyp_M6S S hE d).even
  fr := (rowHyp_M6S S hE d).fr
  act x := by
    rcases x with a | ⟨p, i⟩
    · obtain ⟨t, ht0, ht⟩ := hrow a.1
      refine ⟨Sum.inl (t, false), ?_, ?_⟩
      · show M6 E d (kp a) (kp (t, false)) ≠ 0
        simp only [M6_kp_kp, B0, sgn_false, mul_one]
        exact mul_ne_zero (by cases a.2 <;> simp) ht0
      · show |M6 E d (kp a) (kp (t, false))| ≤ _
        simp only [M6_kp_kp, B0, sgn_false, mul_one, abs_mul]
        have : |sgn a.2| = 1 := by cases a.2 <;> simp
        rw [this, one_mul]
        exact ht
    · refine ⟨Sum.inr (p, i + 1), ?_, ?_⟩
      · show M6 E d (gd (S.ends p, i)) (gd (S.ends p, i + 1)) ≠ 0
        simp [gadP_succ]
      · show |M6 E d (gd (S.ends p, i)) (gd (S.ends p, i + 1))| ≤ _
        have h2 : (2 : ℤ) ≤ Kst := by exact_mod_cast hK
        simpa [gadP_succ] using h2

/-- **The slim intermediate theorem with a bound parameter**: frozen scales `p_f > Kst` suffice. -/
theorem rowOrbit_iff_mutEquivS_le [Fintype K] [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData K R P) {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) {Kst : ℕ} (hK : 2 ≤ Kst)
    (hrow : ∀ s, ∃ t, E s t ≠ 0 ∧ |E s t| ≤ Kst) (hinj : Function.Injective p)
    (hbig : ∀ f, Kst < p f) (hsq : ∀ f g, p f ≠ p g ^ 2) {N : ℕ} (e : I7S K R P ≃ Fin N)
    (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7S S E p X)) (reindex e e (M7S S E p Y)) := by
  rw [mutEquiv_reindex_iff, M7S, M7S,
    gMutEquiv_M7G_iff (rowHyp_M6S_le S hE hK hrow X) (rowHyp_M6S_le S hE hK hrow Y) hK hinj hbig hsq,
    mutEquivFixS_iff_rowOrbit S hE]

/-! ### The per-pair matrix `EmatP`: bound `4` -/

variable {m : ℕ} {v : Fin m → V4 → ℤ}

theorem EmatP_row_four (hv : FrameHyp m v) (s : Fin m × Bool) :
    ∃ t, EmatP v s t ≠ 0 ∧ |EmatP v s t| ≤ 4 := by
  obtain ⟨t, ht⟩ := EmatP_four hv s
  refine ⟨t, fun h => ?_, ht.le⟩
  rw [h, abs_zero] at ht
  norm_num at ht

theorem rowHyp_M6S_EmatP [Fintype R] (S : SlimData (Fin m × Bool) R P) (hv : FrameHyp m v)
    (d : R → Fin m × Bool → ℤ) : RowHyp (M6S S (EmatP v) d) 4 :=
  rowHyp_M6S_le S (ehyp_EmatP v hv) (by norm_num) (EmatP_row_four hv) d

/-- **The slim intermediate theorem for `EmatP`**: frozen scales `p_f > 4` suffice. -/
theorem rowOrbit_iff_mutEquivS_EmatP [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData (Fin m × Bool) R P) (hv : FrameHyp m v) {p : Fr (Fin m × Bool) R → ℕ}
    (hinj : Function.Injective p) (hbig : ∀ f, 4 < p f) (hsq : ∀ f g, p f ≠ p g ^ 2) {N : ℕ}
    (e : I7S (Fin m × Bool) R P ≃ Fin N) (X Y : R → Fin m × Bool → ℤ) :
    RowOrbit (DmatP v) X Y ↔ MutEquiv (reindex e e (M7S S (EmatP v) p X)) (reindex e e (M7S S (EmatP v) p Y)) := by
  rw [DmatP_eq_Dof v hv]
  exact rowOrbit_iff_mutEquivS_le S (ehyp_EmatP v hv) (by norm_num) (EmatP_row_four hv) hinj hbig hsq e X Y

end Tang

/-
Axiom check (`lean/scratch-BF/AxiomsI1a.lean`, 2026-11-30): `rowHyp_M6S_le`, `rowOrbit_iff_mutEquivS_le`,
`rowHyp_M6S_EmatP`, `rowOrbit_iff_mutEquivS_EmatP` depend on [propext, Classical.choice, Quot.sound].
-/
