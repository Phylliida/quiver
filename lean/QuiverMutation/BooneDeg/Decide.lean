import QuiverMutation.BooneDeg.Run

/-!
# BOONEDEG, part B5: deciding the goal component with one `W e` query

`Dk e x`: let `z = endP x`; `z = goal e`, or `z` is the terminal point of the run from the start point
`σ (z 4) (z 6) (z 8)` named by its inert coordinates, these are `un`-values `(un e, un n, un t)`, and `W e n`.

* `Dk_σ`: `Dk e (σ a b c) ↔ K e a b c` (`a = un e ∧ (∃ n, b = un n ∧ W e n) ∧ c ∈ range un`);
* `Dk_invariant`: `Dk e` is constant on components;
* **`connected_iff`**: `Connected rules x (goal e) ↔ Dk e x`;
* **`W_iff_connected`**: `W e n ↔ Connected rules (σ (un e) (un n) 0) (goal e)`.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

/-- The condition on a start point. -/
def K (e : ℕ) (a b c : ℤ) : Prop := a = un e ∧ (∃ n, b = un n ∧ W e n) ∧ ∃ t, c = un t

/-- The decision predicate (depends on `x` only through `endP x`). -/
def DkE (e : ℕ) (z : Vec 9) : Prop :=
  z = goal e ∨ (endP (σ (z 4) (z 6) (z 8)) = z ∧ K e (z 4) (z 6) (z 8))

def Dk (e : ℕ) (x : Vec 9) : Prop := DkE e (endP x)

theorem s0_ne : s0 ≠ 0 := by
  unfold s0 stD; omega

theorem W_of_run {n e t : ℕ} (h : runU t (Y n e) = some (0, 0)) : W e n :=
  (halting_iff n e).1 ((halting_iff_run _).2 ⟨t, h⟩)

theorem goal_ne_of_zero (a b : ℤ) (e : ℕ) : endP (σ a b 0) ≠ goal e := by
  intro hz
  have hF := endP_terminal (σ a b 0)
  rcases term_cases (Inv_endP a b 0) hF with ⟨n, e', t, -, -, hc, hr, -⟩ | ⟨h4, -⟩
  · have ht : t = 0 := un_inj (by rw [← hc]; rfl)
    subst ht
    simp only [runU, Option.some.injEq] at hr
    have := congrArg Prod.fst hr
    rw [Y_eq] at this
    exact s0_ne this
  · rw [hz] at h4; exact h4 rfl

theorem goal_inj {e e' : ℕ} (h : goal e = goal e') : e = e' :=
  un_inj (congrFun h 4)

theorem Dk_σ (e : ℕ) (a b c : ℤ) : Dk e (σ a b c) ↔ K e a b c := by
  have hF := endP_terminal (σ a b c)
  rcases term_cases (Inv_endP a b c) hF with ⟨n, e', t, ha, hb, hc, hr, hz⟩ | ⟨h0, h4, h6, h8⟩
  · have hW := W_of_run hr
    unfold Dk DkE
    rw [hz]
    have h2 : ¬ (endP (σ (goal e' 4) (goal e' 6) (goal e' 8)) = goal e' ∧
        K e (goal e' 4) (goal e' 6) (goal e' 8)) := fun h => goal_ne_of_zero _ _ e' h.1
    simp only [h2, or_false]
    constructor
    · intro he
      have := goal_inj he
      subst this
      exact ⟨ha, ⟨n, hb, hW⟩, t, hc⟩
    · rintro ⟨ha', -, -⟩
      rw [goal_inj (show goal e' = goal e by rw [goal, goal, ← ha, ha'])]
  · unfold Dk DkE
    have hng : endP (σ a b c) ≠ goal e := fun h => h0 (by rw [h]; rfl)
    simp only [hng, false_or, h4, h6, h8, true_and]

theorem un_range_iff (c : ℤ) : (∃ t, c = un t) ↔ ∃ t, 3 * c + 1 = un t := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t + 1, rfl⟩
  · rintro ⟨t, ht⟩
    rcases un_emod_cases t with ⟨h0, -⟩ | ⟨t', rfl, -, -⟩
    · omega
    · exact ⟨t', by simp only [un] at ht; omega⟩

theorem Dk_link (e : ℕ) (a b c : ℤ) : Dk e (σ a b c) ↔ Dk e (σ a b (3 * c + 1)) := by
  rw [Dk_σ, Dk_σ, K, K, un_range_iff]

theorem Dk_step {e : ℕ} {x y : Vec 9} (h : F x = some y) : Dk e x ↔ Dk e y := by
  unfold Dk; rw [endP_step h]

theorem Dk_invariant (e : ℕ) {x y : Vec 9} (h : Connected rules x y) : Dk e x ↔ Dk e y := by
  induction h with
  | rel a b hab =>
    rcases (step_iff a b).1 hab with ⟨c, d, f, rfl, rfl⟩ | hF
    · exact Dk_link e c d f
    · exact Dk_step hF
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem F_goal (e : ℕ) : F (goal e) = none := by
  simp [F, goal]

theorem Dk_goal (e : ℕ) : Dk e (goal e) := by
  unfold Dk DkE; left; exact endP_of_none (F_goal e)

theorem link_chain (a b : ℤ) (t : ℕ) : Connected rules (σ a b 0) (σ a b (un t)) := by
  induction t with
  | zero => exact Relation.EqvGen.refl _
  | succ t ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ (step_link a b (un t)))

theorem connected_of_Dk {e : ℕ} {x : Vec 9} (h : Dk e x) : Connected rules x (goal e) := by
  have hxz := connected_endP x
  rcases h with hz | ⟨hz, ha, ⟨n, hb, hW⟩, t0, hc⟩
  · rwa [hz] at hxz
  · set z := endP x
    obtain ⟨T, hT⟩ := (halting_iff_run _).1 ((halting_iff n e).2 hW)
    have h1 : Connected rules z (σ (un e) (un n) (un t0)) := by
      have := (connected_endP (σ (z 4) (z 6) (z 8))).symm
      rw [hz] at this
      rwa [ha, hb, hc] at this
    have h2 : Connected rules (σ (un e) (un n) (un t0)) (σ (un e) (un n) (un T)) :=
      (link_chain _ _ t0).symm.trans _ _ _ (link_chain _ _ T)
    have h3 : Connected rules (σ (un e) (un n) (un T)) (goal e) := by
      rw [← endP_valid hT]; exact connected_endP _
    exact hxz.trans _ _ _ (h1.trans _ _ _ (h2.trans _ _ _ h3))

/-- **The goal component is decided by `Dk`.** -/
theorem connected_iff (e : ℕ) (x : Vec 9) : Connected rules x (goal e) ↔ Dk e x :=
  ⟨fun h => (Dk_invariant e h).2 (Dk_goal e), connected_of_Dk⟩

/-- **The many-one reduction `W e ≤ₘ Comp_e`.** -/
theorem W_iff_connected (e n : ℕ) : W e n ↔ Connected rules (σ (un e) (un n) 0) (goal e) := by
  rw [connected_iff, show (0 : ℤ) = un 0 from rfl, Dk_σ]
  constructor
  · intro hW; exact ⟨rfl, ⟨n, rfl, hW⟩, 0, rfl⟩
  · rintro ⟨-, ⟨n', hn, hW⟩, -⟩
    rwa [un_inj hn]

end BooneDeg
