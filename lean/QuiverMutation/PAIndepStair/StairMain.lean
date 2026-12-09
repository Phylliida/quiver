import QuiverMutation.PAIndepStair.StairSource
import QuiverMutation.PAIndep.Main

/-!
# Stair26: it never stops beeping, and a PA-independent family of quiver pairs from it

Agents MIRA2S (ordinal half) and MIRA2S2 (machine half, assembly).

**The machine.** Stair26 (`stairTM`, `Table.lean`): the 26-state, 2-symbol Turing machine of Mira-Cult/math,
`src/turing-machines/pa-independent-beepers/machines/M26/machine.tm` (table transcribed and checked against the
literal file text; their written proof `PROOF.md` was followed as a proof skeleton, all proofs here are our
own). Its architecture follows A. Kapila, *The 51-state beeper M51: every battle ends, and what Peano
Arithmetic can prove about it* (hexagon:2611.00281v1, after Racheline's 51-state machine). A *beep* is a
transition of state `11` reading `0`.

**Headlines.**
* `stair_never_stops_beeping`: started on the blank tape, Stair26 never halts and beeps at infinitely many
  times (Mira-Cult/math `PROOF.md` §0: "There are infinitely many marks on this literal blank run").
* `stair_beeps_slowly`: for every `α < ε₀` and every `K` there is `n ≥ K` such that at most `n` beeps occur up
  to time `F_α(n)` (the beep times outgrow every `F_α`, hence every PA-provably total function).
* `stair_family_mutEquiv`, `stair_family_computable`, `stair_independence`: the guarded-wrapper family of
  `PAIndep/Family.lean` instantiated with the Stair26 growth source `stairSource` (analogue of
  `PAIndep.hardy_independence`): every pair `(Qs n, Qs' n)` is mutation equivalent, the family is
  computable, and for every standard Σ₁ definition `Chk` of "a mutation word of length `≤ x₁` connects
  `Qs x₀` and `Qs' x₀`", the true sentence `∀x₀ ∃x₁ Chk` is neither provable nor refutable in PA.
-/

namespace PAIndepStair

open QuiverMutation Tang KDesc PAIndep

/-- The source quivers of the Stair26 family. -/
abbrev Qs (n : ℕ) : Mat tangN := famQ n

/-- The target quivers of the Stair26 family (guarded wrapper around "halt at the `(n+1)`-th beep"). -/
noncomputable abbrev Qs' (n : ℕ) : Mat tangN := famQ' stairSource n

/-- **Every pair of the Stair26 family is mutation equivalent.** -/
theorem stair_family_mutEquiv (n : ℕ) : MutEquiv (Qs n) (Qs' n) := family_mutEquiv stairSource n

/-- **The Stair26 family is computable.** -/
theorem stair_family_computable : Computable Qs' := family_computable stairSource

/-- The quivers are skew-symmetric. -/
theorem stair_family_skew (n : ℕ) : IsSkew (Qs n) ∧ IsSkew (Qs' n) :=
  ⟨tangB0_skew, quiverOf_skew _ _⟩

/-- **Independence (packaged)**, Stair26 instance of `PAIndep.hardy_independence`: there is a closed sentence
`∀x₀ ∃x₁ Chk` with `Chk` standard Σ₁, defining "every pair `(Qs n, Qs' n)` is connected by a mutation word",
which is true in `ℕ`, not provable in PA, and whose negation is not provable in PA. -/
theorem stair_independence :
    ∃ Chk : Fm, Sigma1 Chk ∧ (Fm.all 0 (Fm.ex 1 Chk)).Closed ∧
      (∀ ρ : ℕ → ℕ, Chk.sat ρ ↔ MutEquivWithin (ρ 1) (Qs (ρ 0)) (Qs' (ρ 0))) ∧
      (∀ ρ : ℕ → ℕ, (Fm.all 0 (Fm.ex 1 Chk)).sat ρ) ∧
      ¬ Derives (.all 0 (.ex 1 Chk)) ∧ ¬ Derives (.neg (.all 0 (.ex 1 Chk))) := by
  obtain ⟨Chk, hChk, hfv, hdef⟩ := exists_sigma1_def stairSource
  exact ⟨Chk, hChk, closed_all_ex hfv, hdef, pa_independent stairSource hChk hdef⟩

/-- **Independence for every Σ₁ definition** of the certificate predicate (Stair26 family). -/
theorem stair_pa_independent {Chk : Fm} (hChk : Sigma1 Chk)
    (hdef : ∀ ρ : ℕ → ℕ, Chk.sat ρ ↔ MutEquivWithin (ρ 1) (Qs (ρ 0)) (Qs' (ρ 0))) :
    (∀ ρ : ℕ → ℕ, (Fm.all 0 (Fm.ex 1 Chk)).sat ρ) ∧
      ¬ Derives (.all 0 (.ex 1 Chk)) ∧ ¬ Derives (.neg (.all 0 (.ex 1 Chk))) :=
  pa_independent stairSource hChk hdef

theorem marks_zero_of {k : ℕ} : ∀ {c : Turing.TM0.Cfg ℕ ℕ}, (∀ j < k, markAt (run j c) = 0) → marks k c = 0 := by
  induction k with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c h
    rw [marks, show markAt c = 0 from h 0 (by omega), ih (fun j hj => by
      rw [← run_succ]; exact h (j + 1) (by omega))]

/-- **Stair26 never stops beeping.** Started on the blank tape, the machine never halts (`run` is the
sequence of `stairTM.step` successors), and at infinitely many times it is in state `11` reading `0` (the
beep). Mira-Cult/math, `pa-independent-beepers/machines/M26/PROOF.md`; own proof (cut law + Kapila-style
battle termination). -/
theorem stair_never_stops_beeping :
    (∀ t, stairTM.step (run t (Turing.TM0.init [])) = some (run (t + 1) (Turing.TM0.init []))) ∧
    ∀ N, ∃ t, N ≤ t ∧ (run t (Turing.TM0.init [])).q = 11 ∧ (run t (Turing.TM0.init [])).Tape.head = 0 := by
  refine ⟨step_run, fun N => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hbound : ∀ k, marks (N + k) (Turing.TM0.init []) = marks N (Turing.TM0.init []) := by
    intro k
    rw [marks_add, marks_zero_of (k := k) (c := run N (Turing.TM0.init [])) (fun j _ => ?_), Nat.add_zero]
    rw [← run_add]
    unfold markAt
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hcon (N + j) (by omega) h1 h2
  obtain ⟨t, ht⟩ := marks_unbounded (marks N (Turing.TM0.init []) + 1)
  have := marks_mono (Nat.le_add_left t N) (Turing.TM0.init [])
  rw [hbound t] at this
  omega

/-- **The beeps come slowly**: for every `α < ε₀` and every `K` there is `n ≥ K` such that at most `n` beeps
occur among the transitions at times `0, …, F_α(n)`. -/
theorem stair_beeps_slowly (α : E0) (K : ℕ) :
    ∃ n, K ≤ n ∧ marks (E0.F α n + 1) (Turing.TM0.init []) ≤ n := by
  obtain ⟨n, hn, h⟩ := stairStage_dominates α K
  refine ⟨n, hn, ?_⟩
  have := h (E0.F α n) le_rfl
  by_contra hc
  exact absurd ((stairStage_iff n (E0.F α n)).2 (by omega)) (by rw [this]; simp)

end PAIndepStair
