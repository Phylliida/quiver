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

/-! ### The charged system -/

variable (B φ) in
/-- ACCEL-R whose episodes are charged `k + 1` (one more than the number of PSD macros). -/
noncomputable def sysUG2 : Sys (St B φ) (Fin n) where
  pos := (sys B φ).pos
  hasThick := (sys B φ).hasThick
  thick := (sys B φ).thick
  top := (sys B φ).top
  red S y Γ Γ' k := ∃ k0, k = k0 + 1 ∧ (sysUG B φ).red S y Γ Γ' k0

/-- Runs of `sysUG2` are runs of `sys` with the same numbers of thick steps and episodes. -/
lemma call_map2 {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ' : St B φ} {c t d : ℕ} {s : Bool}
    (h : Call (sysUG2 B φ) U I Γ Γ' c t d s) : ∃ c', Call (sys B φ) U I Γ Γ' c' t d s := by
  induction h with
  | done hp => exact ⟨0, .done hp⟩
  | thick hth _ ih => obtain ⟨c', h'⟩ := ih; exact ⟨c' + 1, .thick hth h'⟩
  | episode hp hnt htop hy hcard _ hr hk _ ih1 ih2 =>
    obtain ⟨c1', h1⟩ := ih1
    obtain ⟨c2', h2⟩ := ih2
    obtain ⟨k0, rfl, hred⟩ := hr
    exact ⟨_, .episode hp hnt htop hy hcard h1 ⟨steps_mono (fun _ _ => macroUG_tg) hred.1, hred.2⟩
      (by omega) h2⟩

lemma call2_end_done {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ' : St B φ} {c t d : ℕ} {s : Bool}
    (h : Call (sysUG2 B φ) U I Γ Γ' c t d s) : ¬ (sys B φ).pos I Γ' := h.end_done

/-! ### Chains of PSD macros -/

lemma macro_frame {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} (h : MacroUG S y Γ Γ') :
    (∀ k, k ≠ y → Γ'.1 k = Γ.1 k) ∧ ev φ (Γ'.1 y) ≤ ev φ (Γ.1 y) := tg_frame (macroUG_tg h)

lemma msteps_frame {S : Finset (Fin n)} {y : Fin n} {k : ℕ} {Γ Γ' : St B φ}
    (h : Steps (MacroUG S y) k Γ Γ') :
    (∀ i, i ≠ y → Γ'.1 i = Γ.1 i) ∧ ev φ (Γ'.1 y) ≤ ev φ (Γ.1 y) := by
  induction h with
  | zero a => exact ⟨fun _ _ => rfl, le_rfl⟩
  | succ hab _ ih =>
    obtain ⟨f1, f2⟩ := macro_frame hab
    obtain ⟨g1, g2⟩ := ih
    exact ⟨fun i hi => (g1 i hi).trans (f1 i hi), g2.trans f2⟩

lemma tg_strict {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} (h : Relation.TransGen (Fire B φ S y) Γ Γ') :
    ev φ (Γ'.1 y) < ev φ (Γ.1 y) := by
  induction h with
  | single h => have := fire_drop hmle h; linarith
  | tail _ hbc ih => have := (fire_frame hbc).2; linarith

lemma msteps_strict {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    {S : Finset (Fin n)} {y : Fin n} {k : ℕ} {Γ Γ' : St B φ} (h : Steps (MacroUG S y) k Γ Γ')
    (hk : 1 ≤ k) : ev φ (Γ'.1 y) < ev φ (Γ.1 y) := by
  cases h with
  | zero => omega
  | succ hab hrest =>
    have h1 := tg_strict hm hmle (macroUG_tg hab)
    have h2 := (msteps_frame hrest).2
    linarith

/-! ### Unfolding the loop -/

section Unfold

variable (B) (affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)) (E Ub : ℕ)

/-- The value of the loop, forgetting the bound on the remaining budget. -/
def accelV (budget : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) : Option ((Fin n → Vec n) × ℕ) :=
  (accelC O B affM E Ub budget I Γ).val.map Subtype.val

lemma accelV_done {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (h : ¬ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (cartan B) (Γ i) (Γ j)) :
    accelV B O affM E Ub budget I Γ = some (Γ, budget) := by
  unfold accelV; rw [accelC.eq_1, if_pos h]; rfl

lemma accelV_thick {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hpos : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (cartan B) (Γ i) (Γ j)) (hb : budget ≠ 0)
    (hcap : capOK E Γ = true) {i j : Fin n} (hth : (findThickC O B E I Γ).val = some (i, j)) :
    accelV B O affM E Ub budget I Γ = accelV B O affM E Ub (budget - 1) I
      (Function.update (Function.update Γ i (macroNewC O B E (Γ i) (Γ j)).val.1) j
        (macroNewC O B E (Γ i) (Γ j)).val.2) := by
  unfold accelV
  rw [accelC.eq_1, if_neg (not_not.2 hpos), dif_neg hb, if_neg (by simp [hcap])]
  simp only [Costed.val_bind, hth, Costed.val_pure, Option.map_map]; rfl

lemma accelV_episode {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hpos : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (cartan B) (Γ i) (Γ j)) (hb : budget ≠ 0)
    (hcap : capOK E Γ = true) (hth : (findThickC O B E I Γ).val = none) {y : Fin n}
    (hy : (topC O I Γ).val = some y) (hyI : y ∈ I) {Γ1 Γ2 : Fin n → Vec n} {b1 k : ℕ}
    (h1 : accelV B O affM E Ub budget (I.erase y) Γ = some (Γ1, b1))
    (h2 : (reduceC O B affM (I.erase y) y (Ub + 1) ∅ Γ1 0).val = some (Γ2, k)) (hk : k + 1 ≤ b1) :
    accelV B O affM E Ub budget I Γ = accelV B O affM E Ub (b1 - k - 1) I Γ2 := by
  unfold accelV at h1 ⊢
  rw [accelC.eq_1, if_neg (not_not.2 hpos), dif_neg hb, if_neg (by simp [hcap])]
  simp only [Costed.val_bind, hth, hy, dif_pos hyI]
  rcases hr1 : (accelC O B affM E Ub budget (I.erase y) Γ).val with _ | ⟨⟨Γ1', b1'⟩, hb1'⟩
  · rw [hr1] at h1; simp at h1
  · rw [hr1] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [Costed.val_bind, h2, dif_pos hk, Costed.val_pure, Option.map_map]; rfl

end Unfold

end Accel

end QuiverMutation
