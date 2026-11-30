import QuiverMutation.UserImpl.Cap.CapClosed

/-!
# `EntryBoundOK` for CAP's explicit cap, and the capped programs at Sage's default `s` (CAP-LEAN-BLUEPRINT M11)

* `entryBoundOK_capE`: `EntryBoundOK (capE n β) n β` for all `n`, `β`, unconditionally, where
  `capE n β = (n(1+β))^⌈c(n)⌉`, `c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4` (CAP §8).
* `is_mutation_acyclic_adj_capE_iff`: on every input in scope the patched program (cap `capE n β`) returns `b`
  iff the unpatched one does.
* At the best class, with only the definitional hypotheses of `CapSage.lean` (`β = maxAbs B`):
  - `adj_sage_run_capE`: for every eigen choice Sage can make, the capped loop returns `True`
    (`AdjRunsTo … (some (capE n β)) … true`);
  - `is_mutation_acyclic_adj_capE_true` / `_not_false`: the patched whole program returns `True`, never `False`;
  - `adjRulesRunsTo_sage_capE`, `adjRunsWithRules_sage_capE_true` / `_not_false`: the same for the
    rule-augmented capped program.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **`EntryBoundOK` for CAP's explicit cap** (M11). -/
theorem entryBoundOK_capE (n β : ℕ) : EntryBoundOK (capE n β) n β := by
  intro B σ hin
  obtain ⟨hn, hβ⟩ := inScope_bounds hin
  exact entryBoundOK_of_le (capEL_le hn hβ) B σ hin

/-- **The patched whole program equals the unpatched one** on every input in scope (cap `capE n β`). -/
theorem is_mutation_acyclic_adj_capE_iff {β : ℕ} {B : Mat n} {σ : Equiv.Perm (Fin n)}
    (hin : InScope β B σ) (b : Bool) :
    is_mutation_acyclic_adj (companionAt B σ) (some (capE n β)) b ↔
      is_mutation_acyclic_adj (companionAt B σ) none b :=
  is_mutation_acyclic_adj_capped_iff (entryBoundOK_capE n β) hin b

section Capped

variable {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B)
  {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ) (hsel : SageSelected (companionAt B σ))
include hskew0 hup0 hconn0 hwild0 hks hσ hsel

lemma inScope_of : InScope (maxAbs B) B σ :=
  ⟨⟨B0, ks, π, hskew0, hup0, hconn0, hwild0, hks⟩, le_rfl, hσ, hsel⟩

/-- The visited families of every Sage beacon at `sageS n` have entries `≤ capE n (maxAbs B)`. -/
lemma visitedBounded_capE {ψ : Fin n → ℝ} (hψ : AdjBeaconOK (companionAt B σ) (sageS n) ψ) :
    VisitedBounded (companionAt B σ) ψ (capE n (maxAbs B)) :=
  entryBoundOK_capE n (maxAbs B) B σ (inScope_of hskew0 hup0 hconn0 hwild0 hks hσ hsel) ψ hψ

/-- **The capped loop returns `True`** at Sage's `s`, for every eigen choice Sage can make, at the window
`adjWindow` (cap `capE n β`, `β = maxAbs B`). -/
theorem adj_sage_run_capE (lp lm : ℝ) (vp vm : Fin n → ℝ) (he : EigenOK (companionAt B σ) lp lm vp vm)
    (ep : IsEchelon vp) (em : IsEchelon vm) :
    AdjRunsTo (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) (some (capE n (maxAbs B)))
      (adjWindow (sageS n) lp vp vm) true := by
  obtain ⟨-, -, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  exact adjReturnsCapped_of_adjReturns hret
    (visitedBounded_capE hskew0 hup0 hconn0 hwild0 hks hσ hsel ⟨sageS_pos n, lp, lm, vp, vm, he, ep, em, rfl⟩)

/-- **The patched program as written returns `True` at the best class** (Sage's `s`, cap `capE n β`). -/
theorem is_mutation_acyclic_adj_capE_true :
    is_mutation_acyclic_adj (companionAt B σ) (some (capE n (maxAbs B))) true :=
  (is_mutation_acyclic_adj_capE_iff (inScope_of hskew0 hup0 hconn0 hwild0 hks hσ hsel) true).2
    (is_mutation_acyclic_adj_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel)

/-- **The patched program never answers `False` at the best class** (Sage's `s`, cap `capE n β`). -/
theorem is_mutation_acyclic_adj_capE_not_false :
    ¬ is_mutation_acyclic_adj (companionAt B σ) (some (capE n (maxAbs B))) false := fun h =>
  is_mutation_acyclic_adj_sage_not_false hskew0 hup0 hconn0 hwild0 hks hσ hsel
    ((is_mutation_acyclic_adj_capE_iff (inScope_of hskew0 hup0 hconn0 hwild0 hks hσ hsel) false).1 h)

/-- **The rule-augmented capped loop returns `True`** at Sage's `s`, for every eigen choice. -/
theorem adjRulesRunsTo_sage_capE (lp lm : ℝ) (vp vm : Fin n → ℝ)
    (he : EigenOK (companionAt B σ) lp lm vp vm) (ep : IsEchelon vp) (em : IsEchelon vm) :
    AdjRulesRunsTo (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm)
      (some (capE n (maxAbs B))) (adjWindow (sageS n) lp vp vm) true :=
  (adjRules_iff_of_noFire (adjRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em)
    true).2 (adj_sage_run_capE hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em)

/-- **The rule-augmented capped program returns `True` at the best class** (Sage's `s`, cap `capE n β`). -/
theorem adjRunsWithRules_sage_capE_true :
    AdjRunsWithRules (companionAt B σ) (sageS n) (some (capE n (maxAbs B))) true := by
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  have hsel' : SageSelected (companionAt B σ) := ⟨lp, lm, vp, vm, he, ep, em, htest⟩
  obtain ⟨hw, -, -⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em
  exact ⟨sageS_pos n, lp, lm, vp, vm, he, ep, em, hw,
    adjRulesRunsTo_sage_capE hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em⟩

/-- **The rule-augmented capped program never answers `False` at the best class.** -/
theorem adjRunsWithRules_sage_capE_not_false :
    ¬ AdjRunsWithRules (companionAt B σ) (sageS n) (some (capE n (maxAbs B))) false := by
  rintro ⟨-, lp, lm, vp, vm, he, ep, em, -, hr⟩
  have hr' := (adjRules_iff_of_noFire
    (adjRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em) false).1 hr
  exact absurd (AdjRunsTo.unique hr' (adj_sage_run_capE hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm
    he ep em)) (by decide)

end Capped

end QuiverMutation.UserImpl
