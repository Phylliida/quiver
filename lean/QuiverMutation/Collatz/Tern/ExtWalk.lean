import QuiverMutation.Collatz.Tern.Lambda
import QuiverMutation.Collatz.Tern.Graph

/-!
# Extended weighted walks are at least `Δ`

`docs/collatz/BAND-BLUEPRINT.md`, §8 (input for the band count). A weighted walk in the extended Collatz graph on
`ℤ[1/3]` (`EWWithin wt w x`: from `x` to `1`, the edge `y → Cext y` weighing `wt y`) starting at an integer `n`
has weight at least `Δ(n)`, as soon as integer edges weigh at least their `λ`-weights `2 λ(⌊m/2⌋) + 1`.

Proof: project every node of the component of `1` to the first integer on its forward orbit (`proj`). A
non-integer edge `y → Cext y` does not move the projection; an integer edge is an edge of the integer graph.

* **`deltaW_le_ext`**.
-/

namespace Collatz.Tern

open Collatz

/-- Extended weighted walks to `1` (the edge `y → Cext y` weighs `wt y`). -/
inductive EWWithin (wt : Z3 → ℕ) : ℕ → Z3 → Prop
  | base : EWWithin wt 0 1
  | mono {w : ℕ} {x : Z3} : EWWithin wt w x → EWWithin wt (w + 1) x
  | fwd {w : ℕ} {x : Z3} : EWWithin wt w x → EWWithin wt (w + wt x) (Cext x)
  | bwd {w : ℕ} {x : Z3} : EWWithin wt w (Cext x) → EWWithin wt (w + wt x) x

theorem WWithin.le {w w' : ℕ} {n : ℤ} (h : WWithin w n) (hle : w ≤ w') : WWithin w' n := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.mono

/-- `x` reaches an integer. -/
def ReachInt (x : Z3) : Prop := ∃ i : ℕ, ∃ m : ℤ, Cext^[i] x = (m : Z3)

theorem reachInt_of_mem {x : Z3} (hx : x ∈ C1) : ReachInt x := by
  obtain ⟨i, j, h⟩ := (eqvGen_iff_of_functional Cext EStep eStep_iff x 1).1 hx
  refine ⟨i, Cint^[j] 1, ?_⟩
  rw [h, show (1 : Z3) = ((1 : ℤ) : Z3) by simp, Cext_iterate_coe]

open Classical in
/-- The index of the first integer on the forward orbit. -/
noncomputable def firstIdx (x : Z3) (h : ReachInt x) : ℕ := Nat.find h

open Classical in
/-- The first integer on the forward orbit. -/
noncomputable def proj (x : Z3) (h : ReachInt x) : ℤ := Classical.choose (Nat.find_spec h)

theorem proj_spec (x : Z3) (h : ReachInt x) : Cext^[firstIdx x h] x = (proj x h : Z3) := by
  classical
  exact Classical.choose_spec (Nat.find_spec h)

theorem reachInt_coe (m : ℤ) : ReachInt (m : Z3) := ⟨0, m, rfl⟩

theorem proj_coe (m : ℤ) (h : ReachInt (m : Z3)) : proj (m : Z3) h = m := by
  classical
  have h0 : firstIdx (m : Z3) h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨m, rfl⟩)
  have := proj_spec (m : Z3) h
  rw [h0, Function.iterate_zero_apply] at this
  exact intCast_z3_injective this.symm

theorem reachInt_Cext {x : Z3} (h : ReachInt x) : ReachInt (Cext x) := by
  obtain ⟨i, m, hm⟩ := h
  refine ⟨i, Cint m, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hm, Cext_coe]

theorem proj_Cext {x : Z3} (h : ReachInt x) (hx : ∀ m : ℤ, x ≠ (m : Z3)) :
    proj (Cext x) (reachInt_Cext h) = proj x h := by
  classical
  have h0 : ¬ (∃ m : ℤ, Cext^[0] x = (m : Z3)) := fun ⟨m, hm⟩ => hx m hm
  have h2 : ∃ i, ∃ m : ℤ, Cext^[i + 1] x = (m : Z3) := by
    obtain ⟨i, m, hm⟩ := h
    rcases i with _ | i
    · exact absurd ⟨m, hm⟩ h0
    · exact ⟨i, m, hm⟩
  have hfind : firstIdx x h = Nat.find h2 + 1 := Nat.find_comp_succ h h2 h0
  have hfind' : firstIdx (Cext x) (reachInt_Cext h) = Nat.find h2 := by
    unfold firstIdx
    congr 1
  have e1 := proj_spec x h
  have e2 := proj_spec (Cext x) (reachInt_Cext h)
  rw [hfind, Function.iterate_succ_apply] at e1
  rw [hfind'] at e2
  exact intCast_z3_injective (e2.symm.trans e1)

/-- The integer weight of the edge `m → C(m)`. -/
theorem cStepW_Cint (m : ℤ) : CStepW m (Cint m) (2 * lam3 (m / 2) + 1) := by
  by_cases h : m % 2 = 0
  · left
    refine ⟨?_, ?_⟩
    · simp only [Cint, if_pos h]; omega
    · simp only [Cint, if_pos h]
  · right
    refine ⟨m / 2, by omega, ?_, rfl⟩
    simp only [Cint, if_neg h]; omega

/-- **Extended walks from an integer weigh at least `Δ`.** -/
theorem deltaW_le_ext (wt : Z3 → ℕ) (hwt : ∀ m : ℤ, 2 * lam3 (m / 2) + 1 ≤ wt (m : Z3))
    {w : ℕ} {n : ℤ} (h : EWWithin wt w (n : Z3)) : DeltaW n ≤ w := by
  have key : ∀ (w : ℕ) (x : Z3), EWWithin wt w x → ∃ hx : x ∈ C1, WWithin w (proj x (reachInt_of_mem hx)) := by
    intro w x hw
    induction hw with
    | base =>
      refine ⟨Relation.EqvGen.refl _, ?_⟩
      have := proj_coe 1 (reachInt_of_mem (Relation.EqvGen.refl _))
      simp only [Int.cast_one] at this
      rw [this]
      exact WWithin.base
    | mono _ ih =>
      obtain ⟨hx, hw⟩ := ih
      exact ⟨hx, hw.mono⟩
    | @fwd w x _ ih =>
      obtain ⟨hx, hw⟩ := ih
      have hx' : Cext x ∈ C1 := (mem_C1_of_step ((eStep_iff x _).2 rfl)).1 hx
      refine ⟨hx', ?_⟩
      by_cases hint : ∃ m : ℤ, x = (m : Z3)
      · obtain ⟨m, rfl⟩ := hint
        have e1 : proj (m : Z3) (reachInt_of_mem hx) = m := proj_coe m _
        have e2 : proj (Cext (m : Z3)) (reachInt_of_mem hx') = Cint m := by
          have : Cext (m : Z3) = ((Cint m : ℤ) : Z3) := Cext_coe m
          revert hx'
          rw [this]
          intro hx'
          exact proj_coe _ _
        rw [e1] at hw
        rw [e2]
        exact (hw.step (Or.inl (cStepW_Cint m))).le (by have := hwt m; omega)
      · push_neg at hint
        have e : proj (Cext x) (reachInt_of_mem hx') = proj x (reachInt_of_mem hx) :=
          proj_Cext (reachInt_of_mem hx) hint
        rw [e]
        exact hw.le (by omega)
    | @bwd w x _ ih =>
      obtain ⟨hx, hw⟩ := ih
      have hx' : x ∈ C1 := (mem_C1_of_step ((eStep_iff x _).2 rfl)).2 hx
      refine ⟨hx', ?_⟩
      by_cases hint : ∃ m : ℤ, x = (m : Z3)
      · obtain ⟨m, rfl⟩ := hint
        have e1 : proj (m : Z3) (reachInt_of_mem hx') = m := proj_coe m _
        have e2 : proj (Cext (m : Z3)) (reachInt_of_mem hx) = Cint m := by
          have : Cext (m : Z3) = ((Cint m : ℤ) : Z3) := Cext_coe m
          revert hx
          rw [this]
          intro hx hw
          exact proj_coe _ _
        rw [e2] at hw
        rw [e1]
        exact (hw.step (Or.inr (cStepW_Cint m))).le (by have := hwt m; omega)
      · push_neg at hint
        have e : proj (Cext x) (reachInt_of_mem hx) = proj x (reachInt_of_mem hx') :=
          proj_Cext (reachInt_of_mem hx') hint
        rw [e] at hw
        exact hw.le (by omega)
  obtain ⟨hx, hw⟩ := key w _ h
  rw [proj_coe] at hw
  exact deltaW_le hw

end Collatz.Tern
