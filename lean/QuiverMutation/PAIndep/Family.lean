import QuiverMutation.PAIndep.Repr
import QuiverMutation.PAIndep.Embed
import QuiverMutation.Tang.Main
import QuiverMutation.KDesc.BusyBeaver

/-!
# The guarded wrapper and the PA-independent family of quiver pairs

`docs/formalization-survey/mira2/BLUEPRINT.md`, §1.4 and §4 files 11–12.

A **growth source** is a computable stage predicate `stage n t` ("the `(n+1)`-th event has happened by time
`t`") that eventually succeeds for every `n`, and whose success time eventually exceeds every `F_α`, `α < ε₀`
(infinitely often). Instances: the Hardy source (`Growth.lean`) and, later, Stair26's beeps.

The **guarded wrapper** `cStar S` (Kleene's recursion theorem, `Nat.Partrec.Code.fixed_point₂`): on input `n`
it searches `t = 0, 1, 2, …` and at stage `t`
* loops forever if a mutation word of length `≤ t` connects its own pair `(tangB0, tangQuiver (cStar S) n)`;
* otherwise halts if `stage n t` holds.
The guard never fires (that would contradict `Tang.tangQuiver_spec`), so `cStar S` halts on every input
(extensionally it is "halt at the `(n+1)`-th event"), every pair is mutation equivalent, and every connecting
word is longer than the success time of `stage n`. The family is `Computable`; `cStar S` is a fixed but
non-explicit code (it comes from an existence theorem), so the family is not `#eval`-able.

Main results: `family_mutEquiv`, `family_computable`, `guard_lower_bound`, `pa_not_proves` (robust form: no
Σ₁ formula whose witnesses bound connecting words is PA-provably total), `exists_sigma1_def`,
`pa_independent`.
-/

namespace PAIndep

open QuiverMutation Tang KDesc Nat.Partrec

/-- A **growth source**: a computable stage predicate, eventually true for each `n`, whose first success
time is infinitely often beyond every `F_α`. -/
structure GrowthSource where
  stage : ℕ → ℕ → Bool
  computable : Computable₂ stage
  total : ∀ n, ∃ t, stage n t = true
  dominates : ∀ (α : E0) (K : ℕ), ∃ n, K ≤ n ∧ ∀ t, t ≤ E0.F α n → stage n t = false

/-- The certificate test: a word of length `≤ t` connects `tangB0` to `tangQuiver c n`. -/
noncomputable def certTest (c : Code) (n t : ℕ) : Bool :=
  @decide (MutEquivWithin t tangB0 (tangQuiver c n)) (Classical.dec _)

theorem certTest_iff (c : Code) (n t : ℕ) : certTest c n t = true ↔ MutEquivWithin t tangB0 (tangQuiver c n) := by
  simp [certTest]

theorem certTest_computable : Computable fun q : (Code × ℕ) × ℕ => certTest q.1.1 q.1.2 q.2 := by
  obtain ⟨D, hD⟩ := computablePred_within (tangB0 : Mat tangN)
  have h : Computable fun q : (Code × ℕ) × ℕ => (tangQuiver q.1.1 q.1.2, q.2) :=
    (tangQuiver_computable.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)).pair
      Computable.snd
  refine (hD.comp h).of_eq fun q => ?_
  simp only [certTest]
  exact decide_eq_decide.2 Iff.rfl

/-- The guarded wrapper as a partial function of its own code. -/
noncomputable def guardFn (S : GrowthSource) (c : Code) (n : ℕ) : Part ℕ :=
  (Nat.rfind fun t => Part.some (certTest c n t || S.stage n t)).bind fun t =>
    Nat.rfind fun _ => Part.some (!certTest c n t)

theorem guardFn_partrec (S : GrowthSource) : Partrec₂ (guardFn S) := by
  have hc := certTest_computable
  have hs : Computable fun q : (Code × ℕ) × ℕ => S.stage q.1.2 q.2 :=
    S.computable.comp (Computable.snd.comp Computable.fst) Computable.snd
  have h1 : Partrec₂ fun (a : Code × ℕ) (t : ℕ) => Part.some (certTest a.1 a.2 t || S.stage a.2 t) :=
    (Primrec.or.to_comp.comp hc hs).partrec
  have h2 : Partrec₂ fun (a : Code × ℕ) (t : ℕ) => Nat.rfind fun _ => Part.some (!certTest a.1 a.2 t) := by
    have h3 : Partrec₂ fun (q : (Code × ℕ) × ℕ) (_ : ℕ) => Part.some (!certTest q.1.1 q.1.2 q.2) :=
      ((Primrec.not.to_comp.comp hc).comp Computable.fst).partrec
    exact Partrec.rfind h3
  exact (Partrec.bind (Partrec.rfind h1) h2).of_eq fun _ => rfl

/-- **The guarded wrapper** (a fixed point of `guardFn`). -/
noncomputable def cStar (S : GrowthSource) : Code :=
  Classical.choose (Code.fixed_point₂ (guardFn_partrec S))

theorem cStar_spec (S : GrowthSource) : (cStar S).eval = guardFn S (cStar S) :=
  Classical.choose_spec (Code.fixed_point₂ (guardFn_partrec S))

/-- The source quivers (constant). -/
abbrev famQ (_ : ℕ) : Mat tangN := tangB0

/-- The target quivers: the compiled guarded wrapper on input `n`. -/
noncomputable abbrev famQ' (S : GrowthSource) (n : ℕ) : Mat tangN := tangQuiver (cStar S) n

theorem family_computable (S : GrowthSource) : Computable (famQ' S) :=
  tangQuiver_computable.comp (Computable.const _) Computable.id

theorem mutEquivWithin_of_mutEquiv {N : ℕ} {B B' : Mat N} (h : MutEquiv B B') :
    ∃ L, MutEquivWithin L B B' := by
  obtain ⟨ks, π, h⟩ := h
  exact ⟨ks.length, ks, π, le_rfl, h⟩

/-- `Nat.rfind` of a constantly false predicate diverges. -/
theorem rfind_false_not_dom : ¬ (Nat.rfind fun _ => Part.some false).Dom := by
  rw [Nat.rfind_dom]
  rintro ⟨n, hn, -⟩
  simp at hn

/-- `Nat.rfind` of a constantly true predicate converges. -/
theorem rfind_true_dom : (Nat.rfind fun _ => Part.some true).Dom := by
  rw [Nat.rfind_dom]
  exact ⟨0, by simp, fun _ => trivial⟩

/-- If the search stops at a stage where the guard fires, the wrapper diverges. -/
theorem guardFn_not_dom {S : GrowthSource} {c : Code} {n t₀ : ℕ}
    (ht₀ : t₀ ∈ Nat.rfind fun t => Part.some (certTest c n t || S.stage n t))
    (hcert : certTest c n t₀ = true) : ¬ (guardFn S c n).Dom := by
  intro hd
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hd
  obtain ⟨a, ha, hya⟩ := Part.mem_bind_iff.1 hy
  have : a = t₀ := Part.mem_unique ha ht₀
  subst this
  rw [hcert] at hya
  exact rfind_false_not_dom (Part.dom_iff_mem.2 ⟨y, hya⟩)

/-- **The guard gives the lower bound**: a connecting word of length `≤ L` forces a success before `L`. -/
theorem guard_lower_bound (S : GrowthSource) {n L : ℕ} (h : MutEquivWithin L (famQ n) (famQ' S n)) :
    ∃ t < L, S.stage n t = true := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set c := cStar S
  have hL : certTest c n L = true := (certTest_iff c n L).2 h
  obtain ⟨t₀, ht₀, hle⟩ := Nat.rfind_min' (p := fun t => certTest c n t || S.stage n t) (m := L)
    (by simp [hL])
  have hspec := Nat.rfind_spec ht₀
  simp only [PFun.coe_val, Part.mem_some_iff] at hspec
  have hcert : certTest c n t₀ = true := by
    rcases Nat.lt_or_ge t₀ L with hlt | hge
    · have hs : S.stage n t₀ = false := by simpa using hno t₀ hlt
      rw [hs, Bool.or_false] at hspec
      exact hspec.symm
    · rw [show t₀ = L by omega]; exact hL
  have hdom : (c.eval n).Dom := (tangQuiver_spec c n).2 h.mutEquiv
  rw [cStar_spec] at hdom
  exact guardFn_not_dom ht₀ hcert hdom

/-- **Every pair is mutation equivalent** (the guarded wrapper halts on every input). -/
theorem family_mutEquiv (S : GrowthSource) (n : ℕ) : MutEquiv (famQ n) (famQ' S n) := by
  by_contra hne
  set c := cStar S
  have hcert : ∀ t, certTest c n t = false := by
    intro t
    cases hct : certTest c n t
    · rfl
    · exact absurd ((certTest_iff c n t).1 hct).mutEquiv hne
  obtain ⟨T, hT⟩ := S.total n
  obtain ⟨t₀, ht₀, -⟩ := Nat.rfind_min' (p := fun t => certTest c n t || S.stage n t) (m := T)
    (by simp [hT])
  have h2 : (Nat.rfind fun _ => Part.some (!certTest c n t₀)).Dom := by
    simp only [hcert t₀, Bool.not_false]; exact rfind_true_dom
  have hdom : (guardFn S c n).Dom := Part.dom_iff_mem.2 ⟨_, Part.mem_bind_iff.2 ⟨t₀, ht₀, Part.get_mem h2⟩⟩
  have hev : (c.eval n).Dom := by rw [cStar_spec]; exact hdom
  exact hne ((tangQuiver_spec c n).1 hev)

/-- The guarded wrapper halts on every input. -/
theorem cStar_halts (S : GrowthSource) (n : ℕ) : ((cStar S).eval n).Dom :=
  (tangQuiver_spec (cStar S) n).2 (family_mutEquiv S n)

/-! ### Unprovability in PA -/

/-- **Robust unprovability**: no standard Σ₁ formula `Φ(x₀, x₁)` whose true instances give connecting words
of length `≤ x₁` for the pair `x₀` has `∀x₀ ∃x₁ Φ` provable in PA. -/
theorem pa_not_proves (S : GrowthSource) {Φ : Fm} (hΦ : Sigma1 Φ)
    (hsound : ∀ ρ : ℕ → ℕ, Φ.sat ρ → MutEquivWithin (ρ 1) (famQ (ρ 0)) (famQ' S (ρ 0))) :
    ¬ Derives (.all 0 (.ex 1 Φ)) := by
  intro hd
  obtain ⟨α, K, hb⟩ := pi2_bound hΦ hd
  obtain ⟨n, hn, hdom⟩ := S.dominates α K
  obtain ⟨y, hy, hsat⟩ := hb n hn
  have hw := hsound _ hsat
  simp only [Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by norm_num)] at hw
  obtain ⟨t, ht, hst⟩ := guard_lower_bound S hw
  rw [hdom t (by omega)] at hst
  exact absurd hst (by simp)

set_option maxHeartbeats 1000000 in
theorem certPred_computable_raw (c : Code) :
    ComputablePred fun p : ℕ × ℕ => MutEquivWithin p.2 tangB0 (tangQuiver c p.1) := by
  have hq : Computable fun p : ℕ × ℕ => tangQuiver c p.1 :=
    tangQuiver_computable.comp (Computable.const c) Computable.fst
  have h : Computable fun p : ℕ × ℕ => (tangQuiver c p.1, p.2) := hq.pair Computable.snd
  obtain ⟨D, hD⟩ := computablePred_within (tangB0 : Mat tangN)
  exact ⟨fun p => D (tangQuiver c p.1, p.2), hD.comp h⟩

/-- The certificate predicate "a word of length `≤ x₁` connects the pair `x₀`" is computable. -/
theorem certPred_computable (S : GrowthSource) :
    ComputablePred fun p : ℕ × ℕ => MutEquivWithin p.2 (famQ p.1) (famQ' S p.1) :=
  (certPred_computable_raw (cStar S)).of_eq fun _ => by rfl

/-- **A Σ₁ formalization exists**: a standard Σ₁ formula with free variables among `x₀, x₁` defining
"a mutation word of length `≤ x₁` connects `famQ x₀` and `famQ' S x₀`". -/
theorem exists_sigma1_def (S : GrowthSource) :
    ∃ Chk : Fm, Sigma1 Chk ∧ (∀ v ∈ Chk.freeVars, v = 0 ∨ v = 1) ∧
      ∀ ρ : ℕ → ℕ, Chk.sat ρ ↔ MutEquivWithin (ρ 1) (famQ (ρ 0)) (famQ' S (ρ 0)) :=
  sigma1_of_computablePred (P := fun n L => MutEquivWithin L (famQ n) (famQ' S n)) (certPred_computable S)

/-- **Independence**: for every standard Σ₁ formula `Chk` defining the certificate predicate, the true
sentence `∀x₀ ∃x₁ Chk` ("every pair of the family is mutation equivalent") is neither provable nor refutable
in PA. -/
theorem pa_independent (S : GrowthSource) {Chk : Fm} (hChk : Sigma1 Chk)
    (hdef : ∀ ρ : ℕ → ℕ, Chk.sat ρ ↔ MutEquivWithin (ρ 1) (famQ (ρ 0)) (famQ' S (ρ 0))) :
    (∀ ρ : ℕ → ℕ, (Fm.all 0 (Fm.ex 1 Chk)).sat ρ) ∧
      ¬ Derives (.all 0 (.ex 1 Chk)) ∧ ¬ Derives (.neg (.all 0 (.ex 1 Chk))) := by
  have htrue : ∀ ρ : ℕ → ℕ, (Fm.all 0 (Fm.ex 1 Chk)).sat ρ := by
    intro ρ n
    obtain ⟨L, hL⟩ := mutEquivWithin_of_mutEquiv (family_mutEquiv S n)
    refine (Fm.sat_ex _ _ _).2 ⟨L, (hdef _).2 ?_⟩
    simpa [Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by norm_num)] using hL
  refine ⟨htrue, pa_not_proves S hChk fun ρ h => (hdef ρ).1 h, fun hd => ?_⟩
  exact (hd.sound (fun _ => 0)) (htrue _)

end PAIndep
