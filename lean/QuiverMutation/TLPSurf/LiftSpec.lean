import QuiverMutation.TLPSurf.TypeASuff

/-!
# The bound `mT` is `min {r ∈ ℤ : x ≤ T^r y}` (TLPSURF, type A)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A", "The test": on pairs of
integers let `T(a, b) = (b, a + N)` and order pairs coordinatewise; the test bound is
`m(e, f) = min {r ∈ ℤ : e ≤ T^r f}`, and only `r = 0, 1, 2` need be tried.

* `liftPerm N`: `T` as a permutation of `ℤ × ℤ`; `liftPerm_zpow`: closed form of `T^r` for `r ∈ ℤ`.
* `mT_spec`: for numbered pairs `x, y` (coordinates `< N`), `x ≤ T^r y ↔ mT N x y ≤ r` for every
  integer `r`; so `mT N x y` is the minimum.
-/

namespace QuiverMutation.TLP.Polygon

/-- The lift `T(a, b) = (b, a + N)` as a permutation of `ℤ × ℤ`. -/
def liftPerm (N : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun x := (x.2, x.1 + N)
  invFun x := (x.2 - N, x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- Closed form of `T^r`: `T^{2q}(a, b) = (a + qN, b + qN)`, `T^{2q+1}(a, b) = (b + qN, a + (q+1)N)`. -/
def liftForm (N r : ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if r % 2 = 0 then (x.1 + r / 2 * N, x.2 + r / 2 * N) else (x.2 + r / 2 * N, x.1 + (r / 2 + 1) * N)

lemma liftPerm_liftForm (N r : ℤ) (x : ℤ × ℤ) :
    liftPerm N (liftForm N r x) = liftForm N (r + 1) x := by
  unfold liftForm liftPerm
  simp only [Equiv.coe_fn_mk]
  rcases Int.emod_two_eq_zero_or_one r with h | h
  · have h1 : (r + 1) % 2 = 1 := by omega
    have h2 : (r + 1) / 2 = r / 2 := by omega
    rw [if_pos h, if_neg (by omega), h2]
    ext <;> simp only <;> ring
  · have h1 : (r + 1) % 2 = 0 := by omega
    have h2 : (r + 1) / 2 = r / 2 + 1 := by omega
    rw [if_neg (by omega), if_pos h1, h2]
    ext <;> simp only <;> ring

/-- **The iterates of `T`.** -/
theorem liftPerm_zpow (N r : ℤ) (x : ℤ × ℤ) : (liftPerm N ^ r) x = liftForm N r x := by
  induction r using Int.induction_on with
  | zero => simp [liftForm]
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, liftPerm_liftForm, add_comm]
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply, ih, zpow_neg_one,
      Equiv.Perm.inv_eq_iff_eq, liftPerm_liftForm]
    congr 1; ring

/-- **`mT` is the minimal exponent** [P10-PROOF, type A, "The test"]: for numbered pairs `x, y`
with coordinates `< N`, `x ≤ T^r y` (coordinatewise) iff `mT N x y ≤ r`. -/
theorem mT_spec {N : ℕ} {x y : ℕ × ℕ} (hx : x.1 < x.2 ∧ x.2 < N) (hy : y.1 < y.2 ∧ y.2 < N)
    (r : ℤ) :
    ((x.1 : ℤ) ≤ ((liftPerm N ^ r) ((y.1 : ℤ), (y.2 : ℤ))).1 ∧
      (x.2 : ℤ) ≤ ((liftPerm N ^ r) ((y.1 : ℤ), (y.2 : ℤ))).2) ↔ mT N x y ≤ r := by
  rw [liftPerm_zpow]
  unfold liftForm mT Le2 liftT
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hx hy ⊢
  have hq : r / 2 ≤ -1 ∨ r / 2 = 0 ∨ 1 ≤ r / 2 := by omega
  rcases hq with hq | hq | hq
  · have b1 : r / 2 * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
    have b2 : (r / 2 + 1) * (N : ℤ) ≤ 0 := by nlinarith
    rw [add_mul, one_mul] at b2 ⊢
    generalize r / 2 * (N : ℤ) = P at *
    split_ifs <;> simp only <;> omega
  · rw [hq]
    simp only [zero_mul, add_zero, zero_add, one_mul]
    split_ifs <;> simp only <;> omega
  · have b1 : (N : ℤ) ≤ r / 2 * (N : ℤ) := by nlinarith
    rw [add_mul, one_mul]
    generalize r / 2 * (N : ℤ) = P at *
    split_ifs <;> simp only <;> omega

end QuiverMutation.TLP.Polygon
