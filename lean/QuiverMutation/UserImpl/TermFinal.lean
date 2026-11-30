import QuiverMutation.UserImpl.TermMain
import QuiverMutation.UserImpl.ZEmptyMain

/-!
# The adjacent program halts on every input (termination theorem T1)

`TERMINATION-LEAN-BLUEPRINT.md`. With all stopping rules (R1, Tri, Pair, Flip, J, `b < 0`, path shadow) and
**no entry cap**, the main loop returns an answer for every beacon Sage can produce that passes its asserts and the
eigenspace check, at every parameter `s > 0`.

Proof:
* if the loop never returns, `nonhalt_Zempty` (WP5, WP6, WP8) gives an infinite run through visited families in
  the regime `Z = ∅` with Pair and Flip silent;
* `zempty_caught` (WP7: bounded Gram plus Theorem C⁺) says no such run exists;
* Lemma P's spectral hypotheses come from the eigenspace check and `eig_sq_ne_one`.

No genericity of the beacon is assumed. Zero-height vectors are inert, and rule J fires on them.
-/

namespace QuiverMutation.UserImpl

open Matrix

variable {n : ℕ}

/-- **Termination of the loop.** -/
theorem adjG_allRules_halts {U : Mat n} (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) (hchk : EigenCheck U lp lm vp vm) {s : ℝ} (hs : 0 < s) (mmax : ℕ) :
    ∃ b, AdjGRunsTo U (beaconOfR U s vp vm) none mmax (AllRules U (beaconOfR U s vp vm)) b := by
  by_contra hno
  push Not at hno
  have hrun : ∀ k, ∃ C, (loopBodyG U (beaconOfR U s vp vm) none mmax
      (AllRules U (beaconOfR U s vp vm)))^[k] (.run (initFamily (beaconOfR U s vp vm))) = .run C := by
    intro k
    cases h : (loopBodyG U (beaconOfR U s vp vm) none mmax
        (AllRules U (beaconOfR U s vp vm)))^[k] (.run (initFamily (beaconOfR U s vp vm))) with
    | run C => exact ⟨C, rfl⟩
    | done b => exact absurd ⟨k, h⟩ (hno b)
  obtain ⟨Γ, hIs, hvis, hnn, hc, hsil, hsucc⟩ := nonhalt_Zempty hU hrun
  obtain ⟨hlp, hlm⟩ := eig_sq_ne_one hU he
  exact zempty_caught hU he hchk.1 hchk.2 hlp hlm hs rfl hIs hvis hnn hc hsil hsucc

/-- **T1: the full program halts.** For every `s > 0` and every eigen data Sage can return that passes its asserts
and the eigenspace check, the rule-augmented, cap-free program returns an answer. -/
theorem adjFull_halts {U : Mat n} (hU : IsUnitri U) {s : ℝ} (hs : 0 < s) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) (ep : IsEchelon vp) (em : IsEchelon vm) (hchk : EigenCheck U lp lm vp vm)
    (hw : AdjWindowReturns s lp vp vm) : ∃ b, AdjFullRunsWith U s b := by
  obtain ⟨b, hb⟩ := adjG_allRules_halts hU he hchk hs (adjWindow s lp vp vm)
  exact ⟨b, hs, lp, lm, vp, vm, he, ep, em, hchk, hw, hb⟩

end QuiverMutation.UserImpl
