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
    (thickPairC O (cartan B) E I Γ p).val = true ↔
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
    {i j : Fin n} (h : (findThickC O (cartan B) E I Γ).val = some (i, j)) :
    i ∈ I ∧ j ∈ I ∧ PosPair B φ Γ i j ∧ IsThick B φ (Γ i) (Γ j) :=
  (val_thickPairC O hdiv (i, j)).1 (findC_some _ _ h).2

lemma findThickC_none {E : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n} (hdiv : DivOK B φ E Γ)
    (h : (findThickC O (cartan B) E I Γ).val = none) :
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

variable (B) (affM : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n))
  (cap : (Fin n → Vec n) → Bool) (E Ub : ℕ)

/-- The value of the loop, forgetting the bound on the remaining budget. -/
def accelV (B : Mat n) (O : RawO n)
    (affM : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n))
    (cap : (Fin n → Vec n) → Bool) (E Ub : ℕ) (budget : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    Option ((Fin n → Vec n) × ℕ) :=
  (accelC O (cartan B) affM cap E Ub budget I Γ).val.map Subtype.val

lemma accelV_done {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (h : ¬ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (cartan B) (Γ i) (Γ j)) :
    accelV B O affM cap E Ub budget I Γ = some (Γ, budget) := by
  unfold accelV; rw [accelC.eq_1, if_pos h]; rfl

lemma accelV_thick {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hpos : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (cartan B) (Γ i) (Γ j)) (hb : budget ≠ 0)
    (hcap : cap Γ = true) {i j : Fin n} (hth : (findThickC O (cartan B) E I Γ).val = some (i, j)) :
    accelV B O affM cap E Ub budget I Γ = accelV B O affM cap E Ub (budget - 1) I
      (Function.update (Function.update Γ i (macroNewC O (cartan B) E (Γ i) (Γ j)).val.1) j
        (macroNewC O (cartan B) E (Γ i) (Γ j)).val.2) := by
  unfold accelV
  rw [accelC.eq_1, if_neg (not_not.2 hpos), dif_neg hb, if_neg (by simp [hcap])]
  simp only [Costed.val_bind, hth, Costed.val_pure, Option.map_map]; rfl

lemma accelV_episode {budget : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hpos : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (cartan B) (Γ i) (Γ j)) (hb : budget ≠ 0)
    (hcap : cap Γ = true) (hth : (findThickC O (cartan B) E I Γ).val = none) {y : Fin n}
    (hy : (topC O I Γ).val = some y) (hyI : y ∈ I) {Γ1 Γ2 : Fin n → Vec n} {b1 k : ℕ}
    (h1 : accelV B O affM cap E Ub budget (I.erase y) Γ = some (Γ1, b1))
    (h2 : (reduceC O (cartan B) (affM (I.erase y) y) cap (I.erase y) y (Ub + 1) ∅ Γ1 0).val = some (Γ2, k)) (hk : k + 1 ≤ b1) :
    accelV B O affM cap E Ub budget I Γ = accelV B O affM cap E Ub (b1 - k - 1) I Γ2 := by
  unfold accelV at h1 ⊢
  rw [accelC.eq_1, if_neg (not_not.2 hpos), dif_neg hb, if_neg (by simp [hcap])]
  simp only [Costed.val_bind, hth, hy, dif_pos hyI]
  rcases hr1 : (accelC O.toRawO (cartan B) affM cap E Ub budget (I.erase y) Γ).val with _ | ⟨⟨Γ1', b1'⟩, hb1'⟩
  · rw [hr1] at h1; simp at h1
  · rw [hr1] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [Costed.val_bind, h2, dif_pos hk, Costed.val_pure, Option.map_map]; rfl

end Unfold

/-! ### The loop follows a run of the charged system -/

section Impl

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn)
  (O : Oracle φ) (affM : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n))
  (cap : (Fin n → Vec n) → Bool) (E Ub : ℕ)
  (hcap : ∀ Γ : St B φ, (∀ i, ev φ (Γ.1 i) ≤ H0) → cap Γ.1 = true ∧ DivOK B φ E Γ.1)
  (hAff : ∀ (Γ0 : St B φ) (S : Finset (Fin n)) (y : Fin n), y ∉ S →
    (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) → (∀ i, ev φ (Γ0.1 i) ≤ H0) →
    AffSpecH S y Γ0 (ev φ (Γ0.1 y)) (affM S y))
  (hUb : ∀ r < n, ubd r Bn ≤ Ub)

include hB hgen hw0 hP hm hmle hBn hcap hAff hUb

/-- **The computable loop follows a run of the charged system.** From every valid state with heights
`≤ H₀`, there is a run of `sysUG2` of cost `c` from `Γ` to `Γ'` such that the loop with any budget `≥ c`
returns `Γ'` with `budget − c` left. -/
theorem accel_impl (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) :
    ∀ (I : Finset (Fin n)) (Γ : St B φ), (∀ i, ev φ (Γ.1 i) ≤ H0) →
      ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool),
        Call (sysUG2 B φ) (fun r => ubd r Bn + 1) I Γ Γ' c t d s ∧
        (Γ' = Γ ∨ meas H0 hF Γ' < meas H0 hF Γ) ∧
        ∀ budget, c ≤ budget → accelV B O affM cap E Ub budget I Γ.1 = some (Γ'.1, budget - c) := by
  have hS := isCartanLike_cartan hB
  intro I
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ m ihI =>
  intro Γ
  induction hN : meas H0 hF Γ using Nat.strong_induction_on generalizing Γ with
  | _ N ihN =>
  intro hH
  obtain ⟨hcapΓ, hdiv⟩ := hcap Γ hH
  by_cases hpos : (sys B φ).pos I Γ
  swap
  · exact ⟨Γ, 0, 0, 0, false, .done hpos, Or.inl rfl, fun budget _ => by
      rw [accelV_done B O affM cap E Ub hpos]; simp⟩
  rcases hth : (findThickC O.toRawO (cartan B) E I Γ.1).val with _ | ⟨i, j⟩
  swap
  · -- a thick macro-move, at the pair found by the search
    obtain ⟨hi, hj, hpp, ht⟩ := findThickC_some O hdiv hth
    set Γ1 : St B φ := ⟨_, macro_valid hB hgen Γ.2 hpp ht⟩
    have hpp' := hpp
    obtain ⟨hij, hα, hlt⟩ := hpp
    have hd : 0 < ev φ (Γ.1 j - Γ.1 i) := by rw [ev_sub']; linarith
    have hmn : (macroNewC O (cartan B) E (Γ.1 i) (Γ.1 j)).val = macroNew B φ (Γ.1 i) (Γ.1 j) :=
      val_macroNewC O B E hd (hdiv i j hpp')
    have hne : Γ.1 i ≠ Γ.1 j := ne_of_unimod Γ.2.unimod hij
    have hα' : 0 < bil (cartan B) (Γ.1 j) (Γ.1 i) := by rw [bil_comm hS]; exact hα
    obtain ⟨m1, m2⟩ := macro_le hB hgen hw0 hP (Γ.2.pos i) (Γ.2.pos j) hne hα' hlt
    have hi1 : Γ1.1 i = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by
      show Function.update (Function.update Γ.1 i _) j _ i = _
      rw [Function.update_of_ne hij, Function.update_self]
    have hj1 : Γ1.1 j = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by
      show Function.update (Function.update Γ.1 i _) j _ j = _
      rw [Function.update_self]
    have hk1 : ∀ k, k ≠ i → k ≠ j → Γ1.1 k = Γ.1 k := fun k hki hkj => by
      show Function.update (Function.update Γ.1 i _) j _ k = _
      rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    have hle1 : ∀ k, ev φ (Γ1.1 k) ≤ ev φ (Γ.1 k) := fun k => by
      by_cases hkj : k = j
      · subst hkj; rw [hj1]; exact m2
      by_cases hki : k = i
      · subst hki; rw [hi1]; exact m1
      rw [hk1 k hki hkj]
    have hlt1 : meas H0 hF Γ1 < meas H0 hF Γ := by
      by_cases hs : ev φ (Γ1.1 j) < ev φ (Γ.1 j)
      · exact meas_lt H0 hF hle1 hH hs
      · have hs' : ev φ (Γ1.1 i) < ev φ (Γ.1 i) := by
          by_contra hc
          have e1 : ev φ (Γ1.1 i) = ev φ (Γ.1 i) := le_antisymm (hle1 i) (not_lt.1 hc)
          have e2 : ev φ (Γ1.1 j) = ev φ (Γ.1 j) := le_antisymm (hle1 j) (not_lt.1 hs)
          unfold IsThick at ht
          rw [← hi1, ← hj1, e1, e2] at ht
          have := mul_pos (Γ.2.pos i).2 (Γ.2.pos j).2
          linarith
        exact meas_lt H0 hF hle1 hH hs'
    obtain ⟨Γ', c, t, d, s, hrun, -, himpl⟩ := ihN _ (hN ▸ hlt1) Γ1 rfl
      (fun k => (hle1 k).trans (hH k))
    have hthick : (sys B φ).thick I Γ Γ1 := ⟨i, hi, j, hj, ⟨hij, hα, hlt⟩, ht, rfl⟩
    obtain ⟨c', hrun'⟩ := call_map2 hrun
    refine ⟨Γ', c + 1, t + 1, d, false, .thick hthick hrun, Or.inr ?_, fun budget hb => ?_⟩
    · exact lt_of_le_of_lt (meas_le H0 hF (call_frame hB hgen hw0 hP hrun').2) (hN ▸ hlt1)
    · rw [accelV_thick B O affM cap E Ub hpos (by omega) hcapΓ hth, hmn, ← hi1, ← hj1]
      have hΓ1 : Function.update (Function.update Γ.1 i (Γ1.1 i)) j (Γ1.1 j) = Γ1.1 := by
        rw [hi1, hj1]
      rw [hΓ1, himpl (budget - 1) (by omega)]
      congr 2; omega
  · -- an episode at the top found by `topC`
    have hnth : ¬ (sys B φ).hasThick I Γ := findThickC_none O hdiv hth
    have hIne : I.Nonempty := by obtain ⟨i, hi, -⟩ := hpos; exact ⟨i, hi⟩
    obtain ⟨y, hyv, hy, htop⟩ := topC_spec O hIne Γ.1
    have hcard : 2 ≤ I.card := by
      obtain ⟨i, hi, j, hj, hij, -⟩ := hpos
      exact Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
    have hlt : (I.erase y).card < m := by rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨Γ1, c1, t1, d1, s1, hsub, hprog, himpl1⟩ := ihI _ hlt (I.erase y) rfl Γ hH
    obtain ⟨c1', hsub'⟩ := call_map2 hsub
    obtain ⟨hfr1, hle1⟩ := call_frame hB hgen hw0 hP hsub'
    have hH1 : ∀ k, ev φ (Γ1.1 k) ≤ H0 := fun k => (hle1 k).trans (hH k)
    have hyS : y ∉ I.erase y := Finset.notMem_erase y I
    have hSnp : ∀ σ ∈ I.erase y, ∀ τ ∈ I.erase y, σ ≠ τ → bil (cartan B) (Γ1.1 σ) (Γ1.1 τ) ≤ 0 := by
      intro σ hσ τ hτ hστ
      by_contra hc; push Not at hc
      exact hsub.end_done ⟨σ, hσ, τ, hτ, hστ, hc⟩
    have hcardS : (I.erase y).card < n := by
      have := Finset.card_le_univ I
      rw [Finset.card_erase_of_mem hy]; simp at this; omega
    obtain ⟨Γ2, kr, hres, hks, hT, hkr⟩ := reduce_correct O hB hgen hm hmle hyS hSnp (affM (I.erase y) y)
      (hAff Γ1 (I.erase y) y hyS hSnp hH1) (fun Γ' hΓ' => (hcap Γ' fun k => (hΓ' k).trans (hH1 k)).1)
      ((hH1 y).trans hBn)
      (b := Ub + 1) (by have := hUb _ hcardS; omega)
    have hred : (sysUG2 B φ).red (I.erase y) y Γ1 Γ2 (kr + 1) := ⟨kr, rfl, hks, hT⟩
    have hkk : kr + 1 ≤ ubd (I.card - 1) Bn + 1 := by
      rw [Finset.card_erase_of_mem hy] at hkr; omega
    obtain ⟨hgfr, hle2'⟩ := msteps_frame hks
    have hle2 : ∀ k, ev φ (Γ2.1 k) ≤ ev φ (Γ1.1 k) := fun k => by
      by_cases hk : k = y
      · subst hk; exact hle2'
      · rw [hgfr k hk]
    have hH2 : ∀ k, ev φ (Γ2.1 k) ≤ H0 := fun k => (hle2 k).trans (hH1 k)
    -- progress
    have hprog2 : meas H0 hF Γ2 < meas H0 hF Γ := by
      rcases hprog with he | hlt1
      · rcases Nat.eq_zero_or_pos kr with hk0 | hkpos
        · exfalso
          subst hk0
          have hΓ2 : Γ2 = Γ := by cases hks; exact he
          have hT' : TPos B φ (I.erase y) y Γ := by rw [← hΓ2]; exact hT
          have hdone := hsub.end_done
          rw [he] at hdone
          obtain ⟨σ0, hσ0, hpσ0⟩ : ∃ σ ∈ I.erase y, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) := by
            obtain ⟨i, hi, j, hj, hij, hp⟩ := hpos
            by_cases hiy : i = y
            · subst hiy; exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, hp⟩
            by_cases hjy : j = y
            · subst hjy; exact ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, by rw [bil_comm hS]; exact hp⟩
            exact absurd ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, j, Finset.mem_erase.2 ⟨hjy, hj⟩, hij, hp⟩
              hdone
          obtain ⟨σ, hσ, hpσ, hge⟩ : ∃ σ ∈ I.erase y, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) ∧
              ev φ (Γ.1 y) ≤ (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) := by
            rcases hT' with hall | h
            · exact absurd (hall σ0 hσ0) (not_le.2 hpσ0)
            · exact h
          have hσy : σ ≠ y := (Finset.mem_erase.1 hσ).1
          have hσI : σ ∈ I := (Finset.mem_erase.1 hσ).2
          have hz := Γ.2.pos σ
          have hx := Γ.2.pos y
          have hxz : Γ.1 y ≠ Γ.1 σ := ne_of_unimod Γ.2.unimod (Ne.symm hσy)
          have hne := heights_ne hB hw0 hP hgen hz hx (Ne.symm hxz) hpσ
          have hsl : ev φ (Γ.1 σ) < ev φ (Γ.1 y) := lt_of_le_of_ne (htop σ hσI) hne
          have hroot : IsRealRoot (cartan B) (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) := by
            have := (hz.1.reflMat_isW hS).isRealRoot hx.1
            rwa [reflMat_mulVec, bil_comm hS] at this
          have hev : ev φ (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) =
              ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) := by
            simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
          have hneg : ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) < 0 := by
            have h0 := hgen _ hroot
            rw [hev] at h0
            exact lt_of_le_of_ne (by linarith) h0
          have hp' : 0 < bil (cartan B) (Γ.1 σ) (Γ.1 y) := by rw [bil_comm hS]; exact hpσ
          exact hnth ⟨σ, hσI, y, hy, ⟨hσy, hp', hsl⟩,
            thick_of_case2 hB hgen hw0 hP hz hx (Ne.symm hxz) hpσ hsl hneg⟩
        · have hstrict := msteps_strict hm hmle hks hkpos
          rw [he] at hstrict hle2
          exact meas_lt H0 hF hle2 hH hstrict
      · exact lt_of_le_of_lt (meas_le H0 hF hle2) hlt1
    obtain ⟨Γ3, c2, t2, d2, s2, hrest, -, himpl2⟩ := ihN _ (hN ▸ hprog2) Γ2 rfl hH2
    obtain ⟨c2', hrest'⟩ := call_map2 hrest
    refine ⟨Γ3, c1 + (kr + 1) + c2, t1 + t2, d1 + d2 + if s2 then 1 else 0, true,
      .episode hpos hnth htop hy hcard hsub hred hkk hrest, Or.inr ?_, fun budget hb => ?_⟩
    · exact lt_of_le_of_lt (meas_le H0 hF (call_frame hB hgen hw0 hP hrest').2) (hN ▸ hprog2)
    · have h1 := himpl1 budget (by omega)
      rw [accelV_episode B O affM cap E Ub hpos (by omega) hcapΓ hth hyv hy h1 hres (by omega),
        himpl2 _ (by omega)]
      congr 2; omega

/-- **The computable ACCEL-R in polynomially many charged steps.** From a valid state with heights `≤ H₀`, the
loop with any budget `≥ c` returns the simple system `Π_φ`, where
`c ≤ nX + Σ_{r=1}^{n-1} (ubd(r, B) + 1)·(nX + 1)`, `X = log₂(H₀/h_min)`. -/
theorem accel_impl_poly (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : St B φ) (c : ℕ), (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * L hmin H0 + usum (fun r => ubd r Bn + 1) n * (n * L hmin H0 + 1) ∧
      ∀ budget, c ≤ budget → accelV B O affM cap E Ub budget Finset.univ Γ.1 = some (Γ'.1, budget - c) := by
  obtain ⟨Γ', c, t, d, s, hcall, -, himpl⟩ := accel_impl hB hgen hw0 hP hm hmle H0 hBn O affM cap E Ub
    hcap hAff hUb (finite_low hw0 hP H0) Finset.univ Γ hH
  obtain ⟨c', hsys⟩ := call_map2 hcall
  refine ⟨Γ', c, accel_end hB hw0 hP hsys, ?_, himpl⟩
  have hpot := pot_le (Psi B φ hmin) (fun I Γ Γ1 h => psi_thick hm h)
    (fun S y Γ Γ1 k h => psi_red hm h)
    (fun I Γ y Γ1 Γ2 k c1 t1 d1 s1 htop hy hsub hr hp hnt =>
      consecutive hB hgen hw0 hP hm htop hy hsub hr hp hnt) hsys
  have hΨ' : 0 ≤ Psi B φ hmin Γ' := Finset.sum_nonneg fun i _ => L_nonneg hm (hmle _ (Γ'.2.pos i))
  have hΨ : Psi B φ hmin Γ ≤ n * L hmin H0 := by
    unfold Psi
    calc ∑ i, L hmin (ev φ (Γ.1 i)) ≤ ∑ _i : Fin n, L hmin H0 :=
          Finset.sum_le_sum fun i _ => L_mono hm (Γ.2.pos i).2 (hH i)
      _ = n * L hmin H0 := by simp
  have hc := cost_le hcall
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have htd : ((t + d : ℕ) : ℝ) ≤ n * L hmin H0 := by linarith
  have hb := bool_le_one s
  have hcR : (c : ℝ) ≤ t + usum (fun r => ubd r Bn + 1) n * (t + d + (if s then 1 else 0 : ℕ)) := by
    exact_mod_cast hc
  have hU : (0 : ℝ) ≤ usum (fun r => ubd r Bn + 1) n := Nat.cast_nonneg _
  have hs : ((if s then 1 else 0 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hb
  push_cast at htd
  have ht : (t : ℝ) ≤ n * L hmin H0 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  calc (c : ℝ) ≤ t + usum (fun r => ubd r Bn + 1) n * (t + d + (if s then 1 else 0 : ℕ)) := hcR
    _ ≤ n * L hmin H0 + usum (fun r => ubd r Bn + 1) n * (n * L hmin H0 + 1) := by
        have : (t : ℝ) + d + ((if s then 1 else 0 : ℕ) : ℝ) ≤ n * L hmin H0 + 1 := by linarith
        nlinarith

end Impl

end Accel

end QuiverMutation
