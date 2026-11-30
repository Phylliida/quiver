import QuiverMutation.UserImpl.RulesGen
import QuiverMutation.UserImpl.EigenBounds

/-!
# Assembly of the termination theorem (WP8 of `TERMINATION-LEAN-BLUEPRINT.md`), part 1

* `linearIndependent_of_gram`: a family with unitriangular `χ`-Gram matrix (for unitriangular `U`) is
  `ℤ`-linearly independent (`det(colMat C)² = 1`).
* `nonhalt_run`: if the program with the full rule set never returns, its families form an infinite descent run
  (`InfRun.IsRun` for `U + Uᵀ`) of visited, linearly independent families with nonnegative heights and
  `χ(γ, γ) = 1`, on which no rule ever fires. These are the hypotheses of `silent_no_vanishing` (WP6) and of the
  `Z = ∅` theorem (WP7).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.InfRun

variable {n : ℕ}

lemma gram_eq_colMat (U : Mat n) (C : Fin n → Vec n) :
    QuiverMutation.AdjDescent.gram U C = (colMat C)ᵀ * U * colMat C := by
  ext a b; rw [transpose_colMat_mul_mul_apply]; rfl

/-- **Unitriangular Gram matrix ⇒ linearly independent.** -/
lemma linearIndependent_of_gram {U : Mat n} (hU : IsUnitri U) {C : Fin n → Vec n}
    (hg : IsUnitri (QuiverMutation.AdjDescent.gram U C)) : LinearIndependent ℤ C := by
  have hdet : (colMat C).det ≠ 0 := by
    intro h0
    have := congrArg det (gram_eq_colMat U C)
    rw [ST.det_of_isUnitri hg, det_mul, det_mul, det_transpose, h0, zero_mul, zero_mul] at this
    exact one_ne_zero this
  refine Fintype.linearIndependent_iff.2 fun g hg0 => ?_
  have hv : colMat C *ᵥ g = 0 := by
    ext i
    have := congrFun hg0 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [mulVec, dotProduct, colMat, of_apply, Pi.zero_apply]
    rw [← this]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  exact fun i => congrFun (eq_zero_of_mulVec_eq_zero hdet hv) i

/-- **A program that never returns gives an infinite silent descent run.** -/
theorem nonhalt_run {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {mmax : ℕ}
    (hno : ∀ k, ∃ C, (loopBodyG U ψ none mmax (AllRules U ψ))^[k] (.run (initFamily ψ)) = .run C) :
    ∃ Γ : ℕ → Fin n → Vec n, IsRun (U + Uᵀ) ψ Γ ∧ (∀ t, Visited U ψ (Γ t)) ∧
      (∀ t k, 0 ≤ ev ψ (Γ t k)) ∧ (∀ t, LinearIndependent ℤ (Γ t)) ∧
      (∀ t k, bil U (Γ t k) (Γ t k) = 1) ∧ (∀ t, ¬ AllRules U ψ (Γ t)) ∧
      (∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1))) := by
  choose Γ hΓ using hno
  -- the families are visited
  have hvis : ∀ t, Visited U ψ (Γ t) := by
    intro t
    rcases gen_sim (U := U) (ψ := ψ) (cap := none) (mmax := mmax) (R := AllRules U ψ) t with h | ⟨h, -⟩
    · exact run_visited (h.symm.trans (hΓ t))
    · rw [hΓ t] at h; cases h
  -- one step of the loop
  have hstep : ∀ t, ¬ AllRules U ψ (Γ t) ∧ ∃ r, adjStep U ψ (Γ t) = some r ∧ r.2 = Γ (t + 1) := by
    intro t
    have h := hΓ (t + 1)
    rw [Function.iterate_succ_apply', hΓ t] at h
    simp only [loopBodyG, CapHit, if_false] at h
    by_cases hr : AllRules U ψ (Γ t)
    · rw [if_pos hr] at h; cases h
    · rw [if_neg hr] at h
      refine ⟨hr, ?_⟩
      cases ha : adjStep U ψ (Γ t) with
      | none => rw [ha] at h; cases h
      | some r => rw [ha] at h; exact ⟨r, rfl, LoopState.run.inj h⟩
  have hgram : ∀ t, IsUnitri (QuiverMutation.AdjDescent.gram U (Γ t)) := fun t => ((hvis t).reach hU).2
  refine ⟨Γ, fun t => ?_, hvis, fun t k => ?_, fun t => linearIndependent_of_gram hU (hgram t),
    fun t k => ?_, fun t => (hstep t).1, fun t => ?_⟩
  · obtain ⟨-, r, hr, hr2⟩ := hstep t
    have := adjStep_astep (hgram t) hr
    rw [hr2] at this
    exact this.exists_dstep
  · exact ((hvis t).heightInv k).1
  · have := (hgram t).diag k
    simpa [QuiverMutation.AdjDescent.gram] using this
  · obtain ⟨-, r, hr, hr2⟩ := hstep t
    exact ⟨r.1, by rw [hr, ← hr2]⟩

/-- **Non-halting ⇒ the `Z = ∅` regime with Pair and Flip silent.** Combining `nonhalt_run` with WP6
(`silent_no_vanishing`). With WP7 (no such run exists), the full program halts. -/
theorem nonhalt_Zempty {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {mmax : ℕ}
    (hno : ∀ k, ∃ C, (loopBodyG U ψ none mmax (AllRules U ψ))^[k] (.run (initFamily ψ)) = .run C) :
    ∃ Γ : ℕ → Fin n → Vec n, IsRun (U + Uᵀ) ψ Γ ∧ (∀ t, Visited U ψ (Γ t)) ∧
      (∀ t k, 0 ≤ ev ψ (Γ t k)) ∧ (∃ c : ℝ, 0 < c ∧ ∃ T, ∀ t, T ≤ t → ∀ k, c ≤ ev ψ (Γ t k)) ∧
      (∀ t, ¬ PairFires U ψ (Γ t) ∧ ¬ FlipFires U ψ (Γ t)) ∧
      (∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1))) := by
  obtain ⟨Γ, hrun, hvis, hpos, hind, hdiag, hsil, hsucc⟩ := nonhalt_run hU hno
  have hpre : ∀ t, ¬ JFires U ψ (Γ t) ∧ ¬ BFires U ψ (Γ t) ∧ ¬ PSFires U ψ (Γ t) := fun t =>
    ⟨fun h => hsil t (Or.inr (Or.inr (Or.inl h))), fun h => hsil t (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hsil t (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  refine ⟨Γ, hrun, hvis, hpos, silent_no_vanishing U hrun hpos hind hdiag hpre, fun t => ⟨?_, ?_⟩, hsucc⟩
  · exact fun h => hsil t (Or.inl (Or.inr h))
  · exact fun h => hsil t (Or.inr (Or.inl h))

/-! ### The full program (stopping rules, no cap, eigenspace check) -/

/-- **The eigenspace check** (user's option (a), 2026-11-29): the left eigenspaces of `c` for `λ₊` and `λ₋` are
one-dimensional, spanned by Sage's `v₊` and `v₋`. It sits with the program's other asserts, so it is part of the
program, not a hypothesis. -/
def EigenCheck (U : Mat n) (lp lm : ℝ) (vp vm : Fin n → ℝ) : Prop :=
  (∀ w, w ᵥ* coxR U = lp • w → ∃ a : ℝ, w = a • vp) ∧ (∀ w, w ᵥ* coxR U = lm • w → ∃ a : ℝ, w = a • vm)

/-- **The full program** at parameter `s` returns `b`: Sage's beacon (with its asserts and the eigenspace check),
the main loop with all stopping rules (R1, Tri, Pair, Flip, J, `b < 0`, path shadow), and no entry cap. -/
def AdjFullRunsWith (U : Mat n) (s : ℝ) (b : Bool) : Prop :=
  0 < s ∧ ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK U lp lm vp vm ∧ IsEchelon vp ∧ IsEchelon vm ∧
    EigenCheck U lp lm vp vm ∧ AdjWindowReturns s lp vp vm ∧
    AdjGRunsTo U (beaconOfR U s vp vm) none (adjWindow s lp vp vm) (AllRules U (beaconOfR U s vp vm)) b

/-- **YES soundness of the full program.** -/
theorem adjFullRunsWith_yes {U : Mat n} (hU : IsUnitri U) {s : ℝ} (h : AdjFullRunsWith U s true) :
    MutationAcyclic (Uᵀ - U) := by
  obtain ⟨hs, lp, lm, vp, vm, he, ep, em, -, hw, hr⟩ := h
  exact adjRunsWith_yes hU ⟨hs, lp, lm, vp, vm, he, ep, em, hw, allRules_true hr⟩

end QuiverMutation.UserImpl
