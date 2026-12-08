import QuiverMutation.PAIndep.Growth

/-!
# A PA-independent family of mutation-equivalent quiver pairs

`docs/formalization-survey/mira2/BLUEPRINT.md`; agent MIRA2. Headline theorems, Hardy instance.

**The family.** `Q n = Tang.tangB0` and `Q' n = Tang.tangQuiver c★ n`: the quiver pair produced by the
universal TM→quiver pipeline of this project (`Tang/Main.lean`: Mathlib program → universal machine →
Aanderaa–Cohen group → Tang's quivers) for the **guarded wrapper** `c★ = cStar hardySource`. On input `n`, c★
runs the Hardy iteration `(α, x) ↦ (α−1, x+1)` / `(α[x], x)` from `(τ_{n+1}, n)` (`τ_0 = 0`,
`τ_{k+1} = ω^{τ_k}`) and halts when it reaches `0`. Before each step `t` it checks whether a mutation word of
length `≤ t` connects its own pair, and loops forever if one does. That guard provably never fires, so
extensionally c★ is "halt when the Hardy iteration ends". c★ is obtained from Kleene's recursion theorem
(`Nat.Partrec.Code.fixed_point₂`): the family is `Computable`, but c★ is not an explicit code, so the family
cannot be `#eval`-ed.

**The arithmetized statement.** `PAIndep.Derives` is our own Hilbert-calculus first-order Peano arithmetic
(`Syntax.lean`). `PAIndep.Sigma1` is the standard Σ₁ class: atoms and negated atoms, `∧`, `∨`, unbounded `∃`,
and bounded `∀ x < t` / `∃ x < t`. "Every pair is mutation equivalent" is formalized as `∀x₀ ∃x₁ Chk(x₀, x₁)`,
where `Chk` is any Σ₁ formula defining "a mutation word of length `≤ x₁` connects `Q x₀` and `Q' x₀`".

**Sources.** The PA analysis (Hilbert PA, ordinals below `ε₀`, normed infinitary calculus, cut elimination,
Σ₁ witness bounding) follows the proof skeleton of Mira-Cult/math,
`turing-machines/pa-independent-beepers/lean` (Stair26). Background: Buchholz–Wainer (1987) and
Schwichtenberg–Wainer, *Proofs and Computations* (2012). All code here is our own. The growth source used here
is the Hardy hierarchy. Stair26 (Mira-Cult; after A. Kapila's 51-state beeper, hexagon:2611.00281) can be
plugged in as another `GrowthSource` without changing anything else.
-/

namespace PAIndep

open QuiverMutation Tang KDesc

/-- The source quivers of the family. -/
abbrev Q (n : ℕ) : Mat tangN := famQ n

/-- The target quivers of the family (guarded wrapper around the Hardy iteration). -/
noncomputable abbrev Q' (n : ℕ) : Mat tangN := famQ' hardySource n

/-- **Every pair of the family is mutation equivalent.** -/
theorem hardy_family_mutEquiv (n : ℕ) : MutEquiv (Q n) (Q' n) := family_mutEquiv hardySource n

/-- **The family is computable.** -/
theorem hardy_family_computable : Computable Q' := family_computable hardySource

/-- The quivers are skew-symmetric. -/
theorem hardy_family_skew (n : ℕ) : IsSkew (Q n) ∧ IsSkew (Q' n) :=
  ⟨tangB0_skew, quiverOf_skew _ _⟩

/-- **Robust unprovability**: for every standard Σ₁ formula `Φ(x₀, x₁)` whose true instances yield mutation
words of length `≤ x₁` connecting `Q x₀` and `Q' x₀`, PA does not prove `∀x₀ ∃x₁ Φ`. -/
theorem hardy_pa_not_proves {Φ : Fm} (hΦ : Sigma1 Φ)
    (hsound : ∀ ρ : ℕ → ℕ, Φ.sat ρ → MutEquivWithin (ρ 1) (Q (ρ 0)) (Q' (ρ 0))) :
    ¬ Derives (.all 0 (.ex 1 Φ)) :=
  pa_not_proves hardySource hΦ hsound

/-- **Independence** for every Σ₁ definition `Chk` of the certificate predicate: the sentence
`∀x₀ ∃x₁ Chk` ("every pair is mutation equivalent") is true in `ℕ`, PA does not prove it, and PA does not
prove its negation. -/
theorem hardy_pa_independent {Chk : Fm} (hChk : Sigma1 Chk)
    (hdef : ∀ ρ : ℕ → ℕ, Chk.sat ρ ↔ MutEquivWithin (ρ 1) (Q (ρ 0)) (Q' (ρ 0))) :
    (∀ ρ : ℕ → ℕ, (Fm.all 0 (Fm.ex 1 Chk)).sat ρ) ∧
      ¬ Derives (.all 0 (.ex 1 Chk)) ∧ ¬ Derives (.neg (.all 0 (.ex 1 Chk))) :=
  pa_independent hardySource hChk hdef

theorem closed_all_ex {Chk : Fm} (h : ∀ v ∈ Chk.freeVars, v = 0 ∨ v = 1) :
    (Fm.all 0 (Fm.ex 1 Chk)).Closed := by
  simp only [Fm.Closed, Fm.ex, Fm.freeVars, List.filter_eq_nil_iff, List.mem_filter, decide_eq_true_eq]
  intro v hv
  rcases h v hv.1 with rfl | rfl
  · simp
  · exact absurd hv.2 (by simp)

/-- **Main theorem (packaged).** There is a closed arithmetical sentence `∀x₀ ∃x₁ Chk` with `Chk` standard Σ₁,
defining "every pair `(Q n, Q' n)` is connected by a mutation word", which is true in `ℕ`, not provable in
PA, and whose negation is not provable in PA. -/
theorem hardy_independence :
    ∃ Chk : Fm, Sigma1 Chk ∧ (Fm.all 0 (Fm.ex 1 Chk)).Closed ∧
      (∀ ρ : ℕ → ℕ, Chk.sat ρ ↔ MutEquivWithin (ρ 1) (Q (ρ 0)) (Q' (ρ 0))) ∧
      (∀ ρ : ℕ → ℕ, (Fm.all 0 (Fm.ex 1 Chk)).sat ρ) ∧
      ¬ Derives (.all 0 (.ex 1 Chk)) ∧ ¬ Derives (.neg (.all 0 (.ex 1 Chk))) := by
  obtain ⟨Chk, hChk, hfv, hdef⟩ := exists_sigma1_def hardySource
  exact ⟨Chk, hChk, closed_all_ex hfv, hdef, hardy_pa_independent hChk hdef⟩

end PAIndep
