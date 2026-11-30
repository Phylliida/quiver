import QuiverMutation.UserImpl.ZEmptyCPlus
import QuiverMutation.UserImpl.EigenBounds
import QuiverMutation.SpectralExists
import QuiverMutation.DominantLimit

/-!
# The simple-basis search rule: definitions and the augmented loop (SEARCH-RULE-BLUEPRINT S1)

`docs/lean-ug/SEARCH-RULE-BLUEPRINT.md` §0.
* A **candidate** `(N, S)` (`IsCand`): `N` integral, `≥ 0`, strictly upper triangular; `S` integral and invertible
  over `ℤ` with `Sᵀ (1 − N) S = U`; `d = ψ S⁻¹ > 0` entrywise.
* `CandOK S C`: every vector of the family `C` has nonnegative coordinates `S *ᵥ C k`.
* The augmented loop `loopBodyS U ψ mmax R` carries the set `K` of surviving candidates: at a family `C` it
  intersects `K` with `{p | CandOK p.2 C}`, returns `False` if the result is empty (the search rule) or if the
  extra rule `R` holds, and otherwise makes the move of the adjacent program.
* `SRunsTo`, and the whole program `AdjSRunsWith U s R b` (Sage's beacon with its asserts and the eigenspace check,
  no cap).

Results: run states hold visited families (`sIter_run_visited`); a `True` answer is a `True` answer of the program as
written (`sRunsTo_true`), hence correct (`adjSRunsWith_yes`); when no rule fires along the run, the augmented loop
follows the plain one (`sRunsTo_of_noFire`, `sRunsTo_false_of_noFire`).
-/

namespace QuiverMutation.UserImpl

open Matrix

variable {n : ℕ}

/-- The eigenspace check of the program: the left `λ₊`- and `λ₋`-eigenspaces of `c` are the lines of `v₊`, `v₋`
(the same proposition as `EigenCheck` of `TermMain.lean`, restated here to keep this file's imports light). -/
def EigenLines (U : Mat n) (lp lm : ℝ) (vp vm : Fin n → ℝ) : Prop :=
  (∀ w, w ᵥ* coxR U = lp • w → ∃ a : ℝ, w = a • vp) ∧ (∀ w, w ᵥ* coxR U = lm • w → ∃ a : ℝ, w = a • vm)

/-- A **candidate** `(N, S)`. -/
def IsCand (U : Mat n) (ψ : Fin n → ℝ) (N S : Mat n) : Prop :=
  (∀ i j, 0 ≤ N i j) ∧ (∀ i j, j ≤ i → N i j = 0) ∧ IsUnit S.det ∧ Sᵀ * (1 - N) * S = U ∧
    ∀ i, 0 < (ψ ᵥ* toReal S⁻¹) i

/-- The candidate simple coordinates of every vector of `C` are nonnegative. -/
def CandOK (S : Mat n) (C : Fin n → Vec n) : Prop := ∀ k i, 0 ≤ (S *ᵥ C k) i

/-- All candidates. -/
def candSet (U : Mat n) (ψ : Fin n → ℝ) : Set (Mat n × Mat n) := {p | IsCand U ψ p.1 p.2}

/-- The candidates compatible with the family `C`. -/
def candOKSet (C : Fin n → Vec n) : Set (Mat n × Mat n) := {p | CandOK p.2 C}

/-- The state of the augmented loop: running with the family `C` and the surviving candidates `K`, or returned. -/
inductive SState (n : ℕ) where
  | run (C : Fin n → Vec n) (K : Set (Mat n × Mat n))
  | done (b : Bool)

open Classical in
/-- One iteration of the main loop with the search rule and an extra stopping rule `R`. -/
noncomputable def loopBodyS (U : Mat n) (ψ : Fin n → ℝ) (mmax : ℕ) (R : (Fin n → Vec n) → Prop) :
    SState n → SState n
  | .run C K =>
    if K ∩ candOKSet C = ∅ then .done false
    else if R C then .done false
    else match adjStep U ψ C with
      | none => .done (adjFinal U C mmax)
      | some r => .run r.2 (K ∩ candOKSet C)
  | .done b => .done b

/-- The start state. -/
noncomputable def sStart (U : Mat n) (ψ : Fin n → ℝ) : SState n := .run (initFamily ψ) (candSet U ψ)

/-- The augmented loop returns `b`. -/
def SRunsTo (U : Mat n) (ψ : Fin n → ℝ) (mmax : ℕ) (R : (Fin n → Vec n) → Prop) (b : Bool) : Prop :=
  ∃ k, (loopBodyS U ψ mmax R)^[k] (sStart U ψ) = .done b

/-- **The program with the search rule** (and the extra rule `R ψ`, which may depend on the beacon) at parameter `s`
returns `b`: Sage's beacon with its asserts and the eigenspace check, the main loop with the search rule and `R`,
no entry cap. `R = fun _ _ => False` is the search rule alone; `R = AllRules U` adds all structural rules. -/
def AdjSRunsWith (U : Mat n) (s : ℝ) (R : (Fin n → ℝ) → (Fin n → Vec n) → Prop) (b : Bool) : Prop :=
  0 < s ∧ ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK U lp lm vp vm ∧ IsEchelon vp ∧ IsEchelon vm ∧
    EigenLines U lp lm vp vm ∧ AdjWindowReturns s lp vp vm ∧
    SRunsTo U (beaconOfR U s vp vm) (adjWindow s lp vp vm) (R (beaconOfR U s vp vm)) b

section Loop

variable {U : Mat n} {ψ : Fin n → ℝ} {mmax : ℕ} {R : (Fin n → Vec n) → Prop}

lemma sIter_done (b : Bool) (k : ℕ) : (loopBodyS U ψ mmax R)^[k] (.done b) = .done b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Run states hold visited families. -/
lemma sIter_run_visited : ∀ (k : ℕ) (C : Fin n → Vec n) (K : Set (Mat n × Mat n)),
    (loopBodyS U ψ mmax R)^[k] (sStart U ψ) = .run C K → ∃ j, adjIter U ψ j (initFamily ψ) = some C
  | 0, C, K, h => by
    simp only [Function.iterate_zero, id, sStart, SState.run.injEq] at h
    exact ⟨0, by rw [h.1]; rfl⟩
  | k + 1, C, K, h => by
    rw [Function.iterate_succ_apply'] at h
    cases h' : (loopBodyS U ψ mmax R)^[k] (sStart U ψ) with
    | done b => rw [h'] at h; simp [loopBodyS] at h
    | run C' K' =>
      rw [h'] at h
      obtain ⟨j, hj⟩ := sIter_run_visited k C' K' h'
      simp only [loopBodyS] at h
      split_ifs at h
      cases hs : adjStep U ψ C' with
      | none => rw [hs] at h; cases h
      | some r =>
        rw [hs] at h
        simp only [SState.run.injEq] at h
        refine ⟨j + 1, ?_⟩
        rw [adjIter_succ', hj, Option.bind_some, hs, Option.map_some, h.1]

/-- A returned answer is `False` or the final test at a visited family where the program stops. -/
lemma sIter_done_cases : ∀ (k : ℕ) (b : Bool), (loopBodyS U ψ mmax R)^[k] (sStart U ψ) = .done b →
    b = false ∨ ∃ C, Visited U ψ C ∧ adjStep U ψ C = none ∧ adjFinal U C mmax = b
  | 0, b, h => by simp [sStart] at h
  | k + 1, b, h => by
    rw [Function.iterate_succ_apply'] at h
    cases h' : (loopBodyS U ψ mmax R)^[k] (sStart U ψ) with
    | done b' =>
      rw [h'] at h
      have : b' = b := by simpa [loopBodyS] using h
      subst this
      exact sIter_done_cases k b' h'
    | run C K =>
      rw [h'] at h
      have hv := sIter_run_visited k C K h'
      simp only [loopBodyS] at h
      split_ifs at h with h1 h2
      · simp at h; exact Or.inl h
      · simp at h; exact Or.inl h
      · cases hs : adjStep U ψ C with
        | none =>
          rw [hs] at h
          simp only [SState.done.injEq] at h
          exact Or.inr ⟨C, hv, hs, h⟩
        | some r => rw [hs] at h; cases h

/-- **A `True` answer of the augmented loop is a `True` answer of the program as written.** -/
theorem sRunsTo_true (h : SRunsTo U ψ mmax R true) : AdjReturns U ψ mmax true := by
  obtain ⟨k, hk⟩ := h
  rcases sIter_done_cases k true hk with h | ⟨C, hv, hs, hf⟩
  · cases h
  · exact adjReturns_iff.2 ⟨C, hv, hs, hf⟩

/-- When no rule fires along the run (a fixed candidate `p₀` survives every visited family, and `R` never holds),
the augmented loop follows the plain loop. -/
lemma sIter_follow {p₀ : Mat n × Mat n} (hp₀ : p₀ ∈ candSet U ψ)
    (hok : ∀ C, Visited U ψ C → CandOK p₀.2 C) (hR : ∀ C, Visited U ψ C → ¬ R C) : ∀ k,
    (∃ C K, (loopBodyS U ψ mmax R)^[k] (sStart U ψ) = .run C K ∧ p₀ ∈ K ∧
        (loopBody U ψ none mmax)^[k] (.run (initFamily ψ)) = .run C) ∨
      ∃ b, (loopBodyS U ψ mmax R)^[k] (sStart U ψ) = .done b ∧
        (loopBody U ψ none mmax)^[k] (.run (initFamily ψ)) = .done b
  | 0 => Or.inl ⟨initFamily ψ, candSet U ψ, rfl, hp₀, rfl⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases sIter_follow hp₀ hok hR k with ⟨C, K, h1, hK, h2⟩ | ⟨b, h1, h2⟩
    · rw [h1, h2]
      have hv : Visited U ψ C := ⟨k, (iterate_none_run k _ C).1 h2⟩
      have hne : ¬ K ∩ candOKSet C = ∅ := fun he =>
        (Set.eq_empty_iff_forall_notMem.1 he) p₀ ⟨hK, hok C hv⟩
      simp only [loopBodyS, loopBody, if_neg hne, if_neg (hR C hv), not_capHit_none, if_false]
      cases hs : adjStep U ψ C with
      | none => exact Or.inr ⟨_, rfl, rfl⟩
      | some r => exact Or.inl ⟨r.2, _, rfl, ⟨hK, hok C hv⟩, rfl⟩
    · rw [h1, h2]; exact Or.inr ⟨b, rfl, rfl⟩

lemma sRunsTo_of_noFire {p₀ : Mat n × Mat n} (hp₀ : p₀ ∈ candSet U ψ)
    (hok : ∀ C, Visited U ψ C → CandOK p₀.2 C) (hR : ∀ C, Visited U ψ C → ¬ R C) {b : Bool}
    (h : AdjReturns U ψ mmax b) : SRunsTo U ψ mmax R b := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rcases sIter_follow (mmax := mmax) hp₀ hok hR k with ⟨C, K, -, -, h2⟩ | ⟨b', h1, h2⟩
  · rw [hk] at h2; cases h2
  · rw [hk] at h2; cases h2; exact h1

lemma adjReturns_of_sRunsTo_noFire {p₀ : Mat n × Mat n} (hp₀ : p₀ ∈ candSet U ψ)
    (hok : ∀ C, Visited U ψ C → CandOK p₀.2 C) (hR : ∀ C, Visited U ψ C → ¬ R C) {b : Bool}
    (h : SRunsTo U ψ mmax R b) : AdjReturns U ψ mmax b := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rcases sIter_follow (mmax := mmax) hp₀ hok hR k with ⟨C, K, h1, -, -⟩ | ⟨b', h1, h2⟩
  · rw [hk] at h1; cases h1
  · rw [hk] at h1; cases h1; exact h2

end Loop

/-- **YES soundness of the program with the search rule.** -/
theorem adjSRunsWith_yes {U : Mat n} (hU : IsUnitri U) {s : ℝ} {R : (Fin n → ℝ) → (Fin n → Vec n) → Prop}
    (h : AdjSRunsWith U s R true) : MutationAcyclic (Uᵀ - U) := by
  obtain ⟨hs, lp, lm, vp, vm, he, ep, em, -, hw, hr⟩ := h
  exact adjRunsWith_yes hU ⟨hs, lp, lm, vp, vm, he, ep, em, hw, sRunsTo_true hr⟩

end QuiverMutation.UserImpl
