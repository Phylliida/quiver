import Mathlib

/-!
# The Collatz map and the component of `1`

* `collatz : ℕ → ℕ` (`n ↦ n / 2` for even `n`, `3 n + 1` for odd `n`);
* `CStep m n` (on `ℤ`): `m = 2 n`, or `m = 2 k + 1` and `n = 6 k + 4`. These are the two partial maps
  `b_{2k} ↦ b_k` and `b_{2k+1} ↦ b_{6k+4}` encoded by the stable letters `t` and `s` of the Collatz group;
  `CStep m n ↔ n = C(m)` for the integer Collatz map `C`;
* `compOne`: the undirected component of `1` under `CStep` (its equivalence closure);
* **`natCast_mem_compOne_iff : (p : ℤ) ∈ compOne ↔ ∃ k, collatz^[k] p = 1`** for every `p : ℕ`
  (including `p = 0`: the component of `0` is `{0}`).
-/

namespace Collatz

/-- The Collatz map on the natural numbers. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_of_even {n : ℕ} (h : n % 2 = 0) : collatz n = n / 2 := if_pos h

theorem collatz_of_odd {n : ℕ} (h : n % 2 = 1) : collatz n = 3 * n + 1 := if_neg (by omega)

/-- One Collatz step on `ℤ`: `2 n ↦ n` and `2 k + 1 ↦ 6 k + 4`. -/
def CStep (m n : ℤ) : Prop := m = 2 * n ∨ ∃ k, m = 2 * k + 1 ∧ n = 6 * k + 4

/-- The undirected component of `1` under the two partial maps. -/
def compOne : Set ℤ := {n | Relation.EqvGen CStep n 1}

theorem one_mem_compOne : (1 : ℤ) ∈ compOne := Relation.EqvGen.refl 1

theorem mem_compOne_of_step {m n : ℤ} (h : CStep m n) : m ∈ compOne ↔ n ∈ compOne :=
  ⟨fun hm => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)) hm,
    fun hn => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h) hn⟩

/-- `2 n ∈ A ↔ n ∈ A`. -/
theorem two_mul_mem_compOne (n : ℤ) : 2 * n ∈ compOne ↔ n ∈ compOne :=
  mem_compOne_of_step (Or.inl rfl)

/-- `2 k + 1 ∈ A ↔ 6 k + 4 ∈ A`. -/
theorem odd_mem_compOne (k : ℤ) : 2 * k + 1 ∈ compOne ↔ 6 * k + 4 ∈ compOne :=
  mem_compOne_of_step (Or.inr ⟨k, rfl, rfl⟩)

/-- Every natural Collatz step is a `CStep`. -/
theorem cstep_collatz (p : ℕ) : CStep p (collatz p) := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · left
    rw [collatz_of_even h]
    omega
  · right
    refine ⟨(p / 2 : ℕ), ?_, ?_⟩
    · omega
    · rw [collatz_of_odd h]
      omega

/-- Reaching `1` gives membership in the component of `1`. -/
theorem mem_compOne_of_reach : ∀ (k p : ℕ), collatz^[k] p = 1 → (p : ℤ) ∈ compOne := by
  intro k
  induction k with
  | zero =>
    intro p hp
    simp only [Function.iterate_zero, id_eq] at hp
    subst hp
    exact one_mem_compOne
  | succ k ih =>
    intro p hp
    rw [Function.iterate_succ_apply] at hp
    exact (mem_compOne_of_step (cstep_collatz p)).2 (ih _ hp)

/-- `m` is (the cast of) a natural number whose orbit reaches `1`. -/
def Reach (m : ℤ) : Prop := ∃ p : ℕ, (p : ℤ) = m ∧ ∃ k, collatz^[k] p = 1

theorem collatz_iterate_zero (k : ℕ) : collatz^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, collatz_of_even (by rfl)]; exact ih

/-- A step backwards from a reaching integer. -/
theorem reach_of_succ {p q : ℕ} (hpq : collatz p = q) (hq : ∃ k, collatz^[k] q = 1) :
    ∃ k, collatz^[k] p = 1 := by
  obtain ⟨k, hk⟩ := hq
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, hpq, hk]⟩

/-- A step forwards from a reaching integer. -/
theorem reach_of_pred {p q : ℕ} (hpq : collatz p = q) (hp : ∃ k, collatz^[k] p = 1) :
    ∃ k, collatz^[k] q = 1 := by
  obtain ⟨k, hk⟩ := hp
  cases k with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hk
    subst hk
    rw [← hpq]
    exact ⟨2, rfl⟩
  | succ k =>
    rw [Function.iterate_succ_apply, hpq] at hk
    exact ⟨k, hk⟩

/-- `Reach` is invariant under one step. -/
theorem reach_step {m n : ℤ} (h : CStep m n) : Reach m ↔ Reach n := by
  rcases h with rfl | ⟨k, rfl, rfl⟩
  · constructor
    · rintro ⟨p, hp, hr⟩
      have hev : p % 2 = 0 := by omega
      refine ⟨p / 2, by omega, reach_of_pred (collatz_of_even hev) hr⟩
    · rintro ⟨q, rfl, hr⟩
      refine ⟨2 * q, by push_cast; ring, reach_of_succ ?_ hr⟩
      rw [collatz_of_even (by omega)]
      omega
  · constructor
    · rintro ⟨p, hp, hr⟩
      have hod : p % 2 = 1 := by omega
      refine ⟨3 * p + 1, by push_cast; omega, reach_of_pred (collatz_of_odd hod) hr⟩
    · rintro ⟨q, hq, hr⟩
      refine ⟨(q - 1) / 3, by omega, reach_of_succ ?_ hr⟩
      rw [collatz_of_odd (by omega)]
      omega

theorem reach_of_mem_compOne {m : ℤ} (hm : m ∈ compOne) : Reach m := by
  have key : ∀ x y : ℤ, Relation.EqvGen CStep x y → (Reach x ↔ Reach y) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact reach_step h
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key m 1 hm).2 ⟨1, rfl, 0, rfl⟩

/-- **The component of `1` on `ℕ` is the set of integers whose Collatz orbit reaches `1`.** -/
theorem natCast_mem_compOne_iff (p : ℕ) : (p : ℤ) ∈ compOne ↔ ∃ k, collatz^[k] p = 1 := by
  constructor
  · intro hp
    obtain ⟨q, hq, hr⟩ := reach_of_mem_compOne hp
    rw [Nat.cast_inj] at hq
    exact hq ▸ hr
  · rintro ⟨k, hk⟩
    exact mem_compOne_of_reach k p hk

/-- `0` is not in the component of `1`. -/
theorem zero_not_mem_compOne : (0 : ℤ) ∉ compOne := by
  intro h
  obtain ⟨k, hk⟩ := (natCast_mem_compOne_iff 0).1 (by exact_mod_cast h)
  rw [collatz_iterate_zero] at hk
  exact absurd hk (by decide)

end Collatz

/-
Axiom check (`lean/scratch-CZ/Axioms1.lean`, 2026-11-30): `natCast_mem_compOne_iff` depends on
[propext, Classical.choice, Quot.sound].
-/
