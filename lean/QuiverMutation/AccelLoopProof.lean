import QuiverMutation.AccelLoop

/-!
# Correctness of the computable ACCEL-R (stage D), part 1: the queries and the charged system

* `DivOK`: the Euclidean quotients of positive pairs lie in `[0, 2E+1]` (true at the good run, by the caps).
* `findThickC_some`, `findThickC_none`: the thick search is exact.
* `topC_spec`: `topC` returns an element of maximal height.
* `sysUG2`: ACCEL-R whose episodes are charged `k + 1`; `call_map2` maps its runs to runs of `sys` with
  the same counts `t, d, s` of thick steps and episodes.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

variable {B : Mat n} {φ : Fin n → ℝ} (O : Oracle φ)

variable (B φ) in
/-- The Euclidean quotients of positive pairs lie in `[0, 2E+1]`. -/
def DivOK (E : ℕ) (Γ : Fin n → Vec n) : Prop :=
  ∀ i j, PosPair B φ Γ i j → bil (cartan B) (Γ j) (Γ i) = 2 ∧ ev φ (Γ j) < 2 * ev φ (Γ i) →
    0 ≤ divK φ (Γ i) (Γ j) ∧ divK φ (Γ i) (Γ j) ≤ 2 * E + 1

open Classical in
lemma val_thickPairC {E : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n} (hdiv : DivOK B φ E Γ)
    (p : Fin n × Fin n) :
    (thickPairC O B E I Γ p).val = true ↔
      p.1 ∈ I ∧ p.2 ∈ I ∧ PosPair B φ Γ p.1 p.2 ∧ IsThick B φ (Γ p.1) (Γ p.2) := by
  unfold thickPairC
  by_cases hc : p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≠ p.2 ∧ 0 < bil (cartan B) (Γ p.1) (Γ p.2)
  · rw [if_pos hc]
    simp only [Costed.val_bind]
    rw [val_ltC]
    by_cases hlt : ev φ (Γ p.1) < ev φ (Γ p.2)
    · simp only [decide_eq_true hlt, if_true]
      have hd : 0 < ev φ (Γ p.2 - Γ p.1) := by rw [ev_sub']; linarith
      rw [val_thickC O B E hd (hdiv p.1 p.2 ⟨hc.2.2.1, hc.2.2.2, hlt⟩), decide_eq_true_iff]
      exact ⟨fun h => ⟨hc.1, hc.2.1, ⟨hc.2.2.1, hc.2.2.2, hlt⟩, h⟩, fun h => h.2.2.2⟩
    · simp only [decide_eq_false hlt, Bool.false_eq_true, if_false, Costed.val_pure]
      exact ⟨fun h => by simp at h, fun h => absurd h.2.2.1.2.2 hlt⟩
  · rw [if_neg hc]
    simp only [Costed.val_pure, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, ⟨h3, h4, -⟩, -⟩
    exact hc ⟨h1, h2, h3, h4⟩

lemma findThickC_some {E : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n} (hdiv : DivOK B φ E Γ)
    {i j : Fin n} (h : (findThickC O B E I Γ).val = some (i, j)) :
    i ∈ I ∧ j ∈ I ∧ PosPair B φ Γ i j ∧ IsThick B φ (Γ i) (Γ j) :=
  (val_thickPairC O hdiv (i, j)).1 (findC_some _ _ h).2

lemma findThickC_none {E : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n} (hdiv : DivOK B φ E Γ)
    (h : (findThickC O B E I Γ).val = none) :
    ¬ ∃ i ∈ I, ∃ j ∈ I, PosPair B φ Γ i j ∧ IsThick B φ (Γ i) (Γ j) := by
  rintro ⟨i, hi, j, hj, hp, ht⟩
  have := findC_none _ _ h (i, j) (mem_allPairs _)
  have h2 := (val_thickPairC O hdiv (i, j)).2 ⟨hi, hj, hp, ht⟩
  rw [this] at h2; exact absurd h2 (by decide)

/-! ### The top -/

/-- The pure version of the step of `topC`. -/
noncomputable def topStep (Γ : Fin n → Vec n) (o : Option (Fin n)) (j : Fin n) : Option (Fin n) :=
  match o with
  | none => some j
  | some y => some (if ev φ (Γ y) < ev φ (Γ j) then j else y)

lemma val_foldl_top (Γ : Fin n → Vec n) :
    ∀ (l : List (Fin n)) (acc : Costed (Option (Fin n))),
      (l.foldl (fun acc j => do
        let a ← acc
        match a with
        | none => pure (some j)
        | some y => do
          let lt ← ltC O (Γ y) (Γ j)
          pure (some (if lt then j else y))) acc).val = l.foldl (topStep (φ := φ) Γ) acc.val := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons j l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    simp only [Costed.val_bind]
    rcases acc.val with _ | y
    · rfl
    · simp only [topStep, Costed.val_bind, Costed.val_pure, val_ltC]
      split_ifs <;> simp_all

lemma foldl_top_spec (Γ : Fin n → Vec n) (I : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (o : Option (Fin n)), (∀ x ∈ l, x ∈ I) → (∀ y, o = some y → y ∈ I) →
      ∀ y', l.foldl (topStep (φ := φ) Γ) o = some y' →
        y' ∈ I ∧ (∀ j ∈ l, ev φ (Γ j) ≤ ev φ (Γ y')) ∧ (∀ y, o = some y → ev φ (Γ y) ≤ ev φ (Γ y')) := by
  intro l
  induction l with
  | nil =>
    intro o _ ho y' h
    simp only [List.foldl_nil] at h
    exact ⟨ho y' h, by simp, fun y hy => by rw [h] at hy; cases hy; exact le_rfl⟩
  | cons j l ih =>
    intro o hl ho y' h
    simp only [List.foldl_cons] at h
    have hjI := hl j (by simp)
    have ho' : ∀ y, topStep (φ := φ) Γ o j = some y → y ∈ I := by
      intro y hy
      rcases o with _ | z
      · simp only [topStep, Option.some.injEq] at hy; subst hy; exact hjI
      · simp only [topStep, Option.some.injEq] at hy; subst hy
        split_ifs; exact hjI; exact ho z rfl
    obtain ⟨h1, h2, h3⟩ := ih (topStep Γ o j) (fun x hx => hl x (by simp [hx])) ho' y' h
    refine ⟨h1, fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rcases o with _ | z
        · exact h3 x (by simp [topStep])
        · by_cases hlt : ev φ (Γ z) < ev φ (Γ x)
          · exact h3 x (by simp [topStep, hlt])
          · have := h3 z (by simp [topStep, hlt]); push Not at hlt; linarith
      · exact h2 x hx
    · subst hy
      by_cases hlt : ev φ (Γ y) < ev φ (Γ j)
      · have := h3 j (by simp [topStep, hlt]); linarith
      · exact h3 y (by simp [topStep, hlt])

lemma val_topC (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (topC O I Γ).val = ((List.finRange n).filter (· ∈ I)).foldl (topStep (φ := φ) Γ) none := by
  unfold topC
  exact val_foldl_top O Γ _ _

/-- **The top is a maximal element.** -/
lemma topC_spec {I : Finset (Fin n)} (hI : I.Nonempty) (Γ : Fin n → Vec n) :
    ∃ y, (topC O I Γ).val = some y ∧ y ∈ I ∧ ∀ j ∈ I, ev φ (Γ j) ≤ ev φ (Γ y) := by
  rw [val_topC]
  set l := (List.finRange n).filter (· ∈ I)
  have hl : ∀ x ∈ l, x ∈ I := fun x hx => by simpa [l] using (List.mem_filter.1 hx).2
  obtain ⟨i0, hi0⟩ := hI
  have hne : l.foldl (topStep (φ := φ) Γ) none ≠ none := by
    have hmem : i0 ∈ l := by simp [l, hi0]
    have key : ∀ (l : List (Fin n)) (o : Option (Fin n)), i0 ∈ l → l.foldl (topStep (φ := φ) Γ) o ≠ none := by
      intro l
      induction l with
      | nil => intro o h; simp at h
      | cons j l ih =>
        intro o h
        simp only [List.foldl_cons]
        rcases List.mem_cons.1 h with rfl | h
        · have : ∀ (l : List (Fin n)) (o : Option (Fin n)), o ≠ none → l.foldl (topStep (φ := φ) Γ) o ≠ none := by
            intro l
            induction l with
            | nil => intro o h; simpa using h
            | cons k l ih' => intro o _; simp only [List.foldl_cons]; exact ih' _ (by cases o <;> simp [topStep])
          exact this l _ (by cases o <;> simp [topStep])
        · exact ih _ h
    exact key l _ hmem
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨h1, h2, -⟩ := foldl_top_spec Γ I l _ hl (fun y h => by simp at h) y hy
  refine ⟨y, hy, h1, fun j hj => h2 j (by simp [l, hj])⟩

end Accel

end QuiverMutation
