import QuiverMutation.AdjDescent.Moves

/-!
# Wiggles realize all allowed reorderings (PROOF.md, "The procedure")

`docs/adjacent-descent/PROOF.md`. A **wiggle** swaps the terms at consecutive positions `p, p + 1`
when their pairing `χ_U(Γ p, Γ (p + 1))` vanishes (`Wiggle`). A step of the adjacent descent
(`AStep`, `Moves.lean`) first reorders the family by a permutation `π` keeping the Gram matrix upper
unitriangular. This file shows that these reorderings are exactly what sequences of wiggles achieve.

Main results:
* `wiggle_isUnitri`: a wiggle keeps the Gram matrix upper unitriangular;
* `wiggles_of_isUnitri`: if `gram U Γ` and `gram U (Γ ∘ π)` are upper unitriangular, `Γ ∘ π` is
  reached from `Γ` by wiggles (bubble sort: an adjacent descent of `π` is a wiggle, and the measure
  `Σ_q q · π q` strictly increases);
* `reach_wiggle_iff`, `isUnitri_comp_iff_wiggles`: for `Γ` with upper unitriangular Gram matrix, the
  families reached by wiggles are exactly the reorderings `Γ ∘ π` with upper unitriangular Gram
  matrix (equivalently, by `isUnitri_comp_iff`, the linear extensions of `≺`).

With `isUnitri_comp_iff` this proves the claim of "The procedure" in linear-extension form: a
reordering is reachable by wiggles iff it is a linear extension of the precedence `≺`; in particular
a pair `a < b` can be made adjacent by wiggles if it is wiggle-adjacent (`exists_linExt_adjacent`).
-/

namespace QuiverMutation.AdjDescent

open Matrix

variable {n : ℕ}

/-- A **wiggle**: swap the terms at consecutive positions `p, p + 1` when their pairing vanishes. -/
def Wiggle (U : Mat n) (Γ Γ' : Fin n → Vec n) : Prop :=
  ∃ (p : ℕ) (hp : p + 1 < n), bil U (Γ ⟨p, by omega⟩) (Γ ⟨p + 1, hp⟩) = 0 ∧
    Γ' = Γ ∘ Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩

/-- A wiggle keeps the Gram matrix upper unitriangular. -/
lemma wiggle_isUnitri {U : Mat n} {Γ Γ' : Fin n → Vec n} (hΓ : IsUnitri (gram U Γ))
    (hw : Wiggle U Γ Γ') : IsUnitri (gram U Γ') := by
  obtain ⟨p, hp, h0, rfl⟩ := hw
  set i : Fin n := ⟨p, by omega⟩ with hi_def
  set j : Fin n := ⟨p + 1, hp⟩ with hj_def
  have hxx : bil U (Γ i) (Γ i) = 1 := by simpa using hΓ.diag i
  have hyy : bil U (Γ j) (Γ j) = 1 := by simpa using hΓ.diag j
  refine isUnitri_gram_block hΓ (i := i) (j := j) (s₁ := 0) (t₁ := 1) (s₂ := 1) (t₂ := 0)
    (by simp [i, j]) (fun c hci hcj => ?_) ?_ ?_ ?_ ?_ ?_
  · simp [Equiv.swap_apply_of_ne_of_ne hci hcj]
  · simp
  · simp
  · simpa using hyy
  · simpa using hxx
  · simpa using h0

/-- The measure of the bubble sort. -/
private def bubble (π : Equiv.Perm (Fin n)) : ℤ := ∑ q : Fin n, ((q : ℕ) : ℤ) * ((π q : ℕ) : ℤ)

private lemma bubble_le (π : Equiv.Perm (Fin n)) : bubble π ≤ (n : ℤ) * n * n := by
  unfold bubble
  calc ∑ q : Fin n, ((q : ℕ) : ℤ) * ((π q : ℕ) : ℤ) ≤ ∑ _q : Fin n, (n : ℤ) * n := by
        refine Finset.sum_le_sum fun q _ => ?_
        have h1 : ((q : ℕ) : ℤ) ≤ n := by exact_mod_cast q.2.le
        have h2 : ((π q : ℕ) : ℤ) ≤ n := by exact_mod_cast (π q).2.le
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (n : ℤ) * n * n := by simp; ring

/-- Swapping an adjacent descent of `π` raises the measure by `π p - π (p + 1)`. -/
private lemma bubble_swap (π : Equiv.Perm (Fin n)) {p : ℕ} (hp : p + 1 < n) :
    bubble ((Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩).trans π) =
      bubble π + ((π ⟨p, by omega⟩ : ℕ) : ℤ) - ((π ⟨p + 1, hp⟩ : ℕ) : ℤ) := by
  set i : Fin n := ⟨p, by omega⟩
  set j : Fin n := ⟨p + 1, hp⟩
  have hij : i ≠ j := fun h => by simp [i, j] at h
  unfold bubble
  simp only [Equiv.trans_apply]
  rw [← Equiv.sum_comp (Equiv.swap i j)]
  simp only [Equiv.swap_apply_self]
  have h : ∑ q : Fin n, (((Equiv.swap i j q : Fin n) : ℕ) : ℤ) * ((π q : ℕ) : ℤ) -
      ∑ q : Fin n, ((q : ℕ) : ℤ) * ((π q : ℕ) : ℤ) =
      ((π i : ℕ) : ℤ) - ((π j : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add i j hij (fun c hc => by
      rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, sub_self])]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [i, j]
    push_cast
    ring
  linarith

/-- A permutation of `Fin n` without adjacent descents is the identity. -/
private lemma eq_one_of_no_descent (π : Equiv.Perm (Fin n))
    (h : ∀ (p : ℕ) (hp : p + 1 < n), π ⟨p, by omega⟩ ≤ π ⟨p + 1, hp⟩) : π = 1 := by
  have hge : ∀ (m : ℕ) (hm : m < n), m ≤ (π ⟨m, hm⟩ : ℕ) := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h m hm
      have h3 : π ⟨m, by omega⟩ ≠ π ⟨m + 1, hm⟩ := fun e => by
        have := π.injective e; simp at this
      have h4 : (π ⟨m, by omega⟩ : ℕ) < π ⟨m + 1, hm⟩ :=
        Fin.lt_def.1 (lt_of_le_of_ne h2 h3)
      omega
  have hsum : ∑ q : Fin n, (q : ℕ) = ∑ q : Fin n, (π q : ℕ) :=
    (Equiv.sum_comp π (fun q : Fin n => (q : ℕ))).symm
  have hall := (Finset.sum_eq_sum_iff_of_le (fun q _ => hge q.1 q.2)).1 hsum
  ext q
  simpa using (hall q (Finset.mem_univ q)).symm

/-- **Wiggles realize the reorderings.** If `gram U Γ` and `gram U (Γ ∘ π)` are upper unitriangular,
then `Γ ∘ π` is reached from `Γ` by wiggles. -/
theorem wiggles_of_isUnitri {U : Mat n} {Γ : Fin n → Vec n} (hΓ : IsUnitri (gram U Γ))
    (π : Equiv.Perm (Fin n)) (hπ : IsUnitri (gram U (Γ ∘ π))) :
    Relation.ReflTransGen (Wiggle U) Γ (Γ ∘ π) := by
  have key : ∀ k : ℕ, ∀ π : Equiv.Perm (Fin n), ((n : ℤ) * n * n - bubble π).toNat = k →
      IsUnitri (gram U (Γ ∘ π)) → Relation.ReflTransGen (Wiggle U) Γ (Γ ∘ π) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro π hk hπ
      by_cases hdes : ∃ (p : ℕ) (hp : p + 1 < n), π ⟨p + 1, hp⟩ < π ⟨p, by omega⟩
      · obtain ⟨p, hp, hlt⟩ := hdes
        set π' := (Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩).trans π with hπ'_def
        have hcomp : (Γ ∘ π') ∘ Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩ = Γ ∘ π := by
          funext a; simp [π']
        -- the wiggle from `Γ ∘ π` to `Γ ∘ π'`, and back
        have hw1 : Wiggle U (Γ ∘ π) (Γ ∘ π') := by
          refine ⟨p, hp, ?_, rfl⟩
          simpa using hΓ.lower _ _ hlt
        have hw2 : Wiggle U (Γ ∘ π') (Γ ∘ π) := by
          refine ⟨p, hp, ?_, hcomp.symm⟩
          have := hπ.lower ⟨p + 1, hp⟩ ⟨p, by omega⟩ (Fin.lt_def.2 (by simp))
          simpa [π'] using this
        have hπ' : IsUnitri (gram U (Γ ∘ π')) := wiggle_isUnitri hπ hw1
        have hM := bubble_swap π hp
        rw [← hπ'_def] at hM
        have hlt' : ((π ⟨p + 1, hp⟩ : ℕ) : ℤ) < ((π ⟨p, by omega⟩ : ℕ) : ℤ) := by
          exact_mod_cast Fin.lt_def.1 hlt
        have hle := bubble_le π'
        have hdec : ((n : ℤ) * n * n - bubble π').toNat < k := by
          rw [← hk, Int.toNat_lt_toNat (by linarith)]
          linarith
        exact (ih _ hdec π' rfl hπ').tail hw2
      · push Not at hdes
        have h1 : π = 1 := eq_one_of_no_descent π (fun p hp => hdes p hp)
        subst h1
        rw [Equiv.Perm.coe_one, Function.comp_id]
  exact key _ π rfl hπ

/-- For `Γ` with upper unitriangular Gram matrix, the families reached by wiggles are exactly the
reorderings `Γ ∘ π` with upper unitriangular Gram matrix. -/
theorem reach_wiggle_iff {U : Mat n} {Γ : Fin n → Vec n} (hΓ : IsUnitri (gram U Γ))
    (Δ : Fin n → Vec n) :
    Relation.ReflTransGen (Wiggle U) Γ Δ ↔
      ∃ π : Equiv.Perm (Fin n), Δ = Γ ∘ π ∧ IsUnitri (gram U Δ) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, by rw [Equiv.Perm.coe_one, Function.comp_id], hΓ⟩
    | tail _ hw ih =>
      obtain ⟨π, rfl, hπ⟩ := ih
      have hu := wiggle_isUnitri hπ hw
      obtain ⟨p, hp, -, rfl⟩ := hw
      exact ⟨(Equiv.swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, hp⟩).trans π, rfl, hu⟩
  · rintro ⟨π, rfl, hπ⟩
    exact wiggles_of_isUnitri hΓ π hπ

/-- **The reorderings of a step are the wiggle sequences**: for `Γ` with upper unitriangular Gram
matrix, `gram U (Γ ∘ π)` is upper unitriangular iff `Γ ∘ π` is reached from `Γ` by wiggles (and,
by `isUnitri_comp_iff`, iff `π` is a linear extension of the precedence `≺`). -/
theorem isUnitri_comp_iff_wiggles {U : Mat n} {Γ : Fin n → Vec n} (hΓ : IsUnitri (gram U Γ))
    (π : Equiv.Perm (Fin n)) :
    IsUnitri (gram U (Γ ∘ π)) ↔ Relation.ReflTransGen (Wiggle U) Γ (Γ ∘ π) :=
  ⟨wiggles_of_isUnitri hΓ π, fun h => ((reach_wiggle_iff hΓ _).1 h).choose_spec.2⟩

end QuiverMutation.AdjDescent
