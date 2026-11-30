import QuiverMutation.UserImpl.TermFinal
import QuiverMutation.UserImpl.CapSage
import QuiverMutation.Wide.Shadow
import QuiverMutation.UserImpl.Cap.CapFinal

/-!
# Correctness of the full program (termination theorem T2)

`TERMINATION-LEAN-BLUEPRINT.md`, "T2 assembly recipe". The full program `AdjFullRunsWith U s b` (all stopping
rules, no entry cap, the eigenspace check) at Sage's default `s = sageS n`.

At the best class (`B` mutation-equivalent to a connected wild acyclic upper-labelled `B⁰`, `σ ∈ Λ(B)`,
`SageSelected`), with only these definitional hypotheses (those of `CapSage.lean` and `Cap/CapFinal.lean`):
* `eigenCheck_sage`: every eigen choice Sage can make passes the eigenspace check (`ρ` is a simple root);
* `allRules_sage_noFire`: no stopping rule fires at a visited family (Pair, R1, Tri by `ruleFires_contra`, Flip by
  `flipFires_contra`, J / `b < 0` / path shadow by Route A's `prefix_silent_of_visited`), against the run's obtuse
  end with positive heights (`adj_sage_run`, `exists_final_of_true`);
* `adjFull_sage_run`: for every eigen choice, the full loop returns `True` (cap-free analogue of
  `adj_sage_run_capE` and `adjRulesRunsTo_sage_capE`);
* `adjFullRunsWith_sage_true`, `adjFullRunsWith_sage_not_false`, `adjFullRunsWith_sage_iff`: the full program
  returns `True` and never `False` (analogues of `is_mutation_acyclic_adj_capE_true`/`_not_false` and
  `adjRunsWithRules_sage_capE_true`/`_not_false`);
* `adjFullRunsWith_sage_iff_adj`: at the best class the full program and the program as written (no rules, no cap)
  give the same answers (analogue of `is_mutation_acyclic_adj_capE_iff`).

End-to-end (`adjFull_correct`, `adjFull_correct_best`): for every input on which Sage's beacon is defined, the full
program halts (T1, `adjFull_halts`); a `True` answer means mutation-acyclic (`adjFullRunsWith_yes`), so on a
mutation-cyclic input it answers `False`; and at the best class it answers `True`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### End-to-end statements valid for every input -/

/-- **The full program halts and answers correctly** (every `U`, every `s > 0`, every eigen data Sage can return
that passes its asserts, the eigenspace check and the window loop): it returns an answer, and every `True` answer
is correct. -/
theorem adjFull_correct {U : Mat n} (hU : IsUnitri U) {s : ℝ} (hs : 0 < s) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) (ep : IsEchelon vp) (em : IsEchelon vm) (hchk : EigenCheck U lp lm vp vm)
    (hw : AdjWindowReturns s lp vp vm) :
    (∃ b, AdjFullRunsWith U s b) ∧ (AdjFullRunsWith U s true → MutationAcyclic (Uᵀ - U)) :=
  ⟨adjFull_halts hU hs he ep em hchk hw, adjFullRunsWith_yes hU⟩

/-- **On a mutation-cyclic input the full program answers `False`** (and never `True`). -/
theorem adjFull_false_of_cyclic {U : Mat n} (hU : IsUnitri U) {s : ℝ} (hs : 0 < s) {lp lm : ℝ}
    {vp vm : Fin n → ℝ} (he : EigenOK U lp lm vp vm) (ep : IsEchelon vp) (em : IsEchelon vm)
    (hchk : EigenCheck U lp lm vp vm) (hw : AdjWindowReturns s lp vp vm) (hcyc : ¬ MutationAcyclic (Uᵀ - U)) :
    AdjFullRunsWith U s false ∧ ¬ AdjFullRunsWith U s true := by
  have hno : ¬ AdjFullRunsWith U s true := fun h => hcyc (adjFullRunsWith_yes hU h)
  obtain ⟨b, hb⟩ := adjFull_halts hU hs he ep em hchk hw
  cases b with
  | false => exact ⟨hb, hno⟩
  | true => exact absurd hb hno

/-! ### The best class -/

section Best

variable {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B)
  {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)

include hskew0 hup0 hconn0 hwild0 hks hσ in
/-- **The eigenspace check passes at the best class**, for every eigen choice: `ρ` is a simple root of the
Coxeter polynomial, so the left eigenspaces of `c` for `λ₊ = ρ` and (via `c⁻¹`) `λ₋ = ρ⁻¹` are lines. -/
theorem eigenCheck_sage {lp lm : ℝ} {vp vm : Fin n → ℝ} (he : EigenOK (companionAt B σ) lp lm vp vm) :
    EigenCheck (companionAt B σ) lp lm vp vm := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  have hcp := (theoremB_at_adj hskew0 hup0 hconn0 hwild0 sd σ hL).1
  obtain ⟨hlp, hlm⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he
  unfold companionAt at he hcp ⊢
  obtain ⟨hvp0, hvp, hvm0, hvm, -⟩ := he
  have hU : IsUnitri (companion (relabel σ B)) := companion_isUnitri _
  rw [coxQ_real hU] at hvp hvm
  subst hlp hlm
  set c := reflProd (companion (relabel σ B) + (companion (relabel σ B))ᵀ) simple
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hs1 : ((toReal c)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, hcp]; exact sd.simple
  have hs2 : ((toReal (coxPow hU (-1)))ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, charpoly_coxInv' (relabel σ B), hcp]
    exact sd.simple
  have hi : ∀ v : Fin (m + 1) → ℝ, v ᵥ* toReal c = sd.ρ⁻¹ • v →
      (toReal (coxPow hU (-1)))ᵀ *ᵥ v = sd.ρ • v := by
    intro v hv
    rw [mulVec_transpose, vecMul_coxInv hU (inv_ne_zero hρ0) hv, inv_inv]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact eq_smul_of_eigvec hs1 (by rw [mulVec_transpose]; exact hvp) hvp0
      (by rw [mulVec_transpose]; exact hw)
  · exact eq_smul_of_eigvec hs2 (hi vm hvm) hvm0 (hi w hw)

variable (hsel : SageSelected (companionAt B σ))

include hskew0 hup0 hconn0 hwild0 hks hσ hsel

/-- **No stopping rule fires** at a visited family of the best-class run at Sage's `s`, for every eigen choice. -/
theorem allRules_sage_noFire (lp lm : ℝ) (vp vm : Fin n → ℝ) (he : EigenOK (companionAt B σ) lp lm vp vm)
    (ep : IsEchelon vp) (em : IsEchelon vm) :
    ∀ C, Visited (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C →
      ¬ AllRules (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C := by
  obtain ⟨-, hheights, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  have hU : IsUnitri (companionAt B σ) := companion_isUnitri _
  intro C hv hr
  obtain ⟨CT, hvT, hgT, hobT⟩ := exists_final_of_true hU hret
  exact allRules_contra hU hv hr hvT hgT hobT (hheights CT hvT)
    (QuiverMutation.ST.prefix_silent_of_visited hU hv hvT hgT hobT (hheights CT hvT))

/-- **The full loop returns `True`** at Sage's `s`, for every eigen choice, at the window `adjWindow`. -/
theorem adjFull_sage_run (lp lm : ℝ) (vp vm : Fin n → ℝ) (he : EigenOK (companionAt B σ) lp lm vp vm)
    (ep : IsEchelon vp) (em : IsEchelon vm) :
    AdjGRunsTo (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) none
      (adjWindow (sageS n) lp vp vm) (AllRules (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm))
      true := by
  obtain ⟨-, -, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  exact (adjG_iff_of_noFire (allRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em)
    true).2 hret

/-- **The full program returns `True` at the best class** (Sage's `s`, all rules, no cap). -/
theorem adjFullRunsWith_sage_true : AdjFullRunsWith (companionAt B σ) (sageS n) true := by
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  have hsel' : SageSelected (companionAt B σ) := ⟨lp, lm, vp, vm, he, ep, em, htest⟩
  obtain ⟨hw, -, -⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em
  exact ⟨sageS_pos n, lp, lm, vp, vm, he, ep, em, eigenCheck_sage hskew0 hup0 hconn0 hwild0 hks hσ he, hw,
    adjFull_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em⟩

/-- **The full program never answers `False` at the best class.** -/
theorem adjFullRunsWith_sage_not_false : ¬ AdjFullRunsWith (companionAt B σ) (sageS n) false := by
  rintro ⟨-, lp, lm, vp, vm, he, ep, em, -, -, hr⟩
  obtain ⟨-, -, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  have hr' := (adjG_iff_of_noFire (allRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em)
    false).1 hr
  exact absurd (AdjRunsTo.unique hr' hret) (by decide)

/-- **The answers of the full program at the best class**: exactly `True`. -/
theorem adjFullRunsWith_sage_iff (b : Bool) : AdjFullRunsWith (companionAt B σ) (sageS n) b ↔ b = true := by
  constructor
  · intro h
    cases b with
    | true => rfl
    | false => exact absurd h (adjFullRunsWith_sage_not_false hskew0 hup0 hconn0 hwild0 hks hσ hsel)
  · rintro rfl; exact adjFullRunsWith_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel

/-- **The full program agrees with the program as written** at the best class (Sage's `s`; the latter without
rules and without cap). -/
theorem adjFullRunsWith_sage_iff_adj (b : Bool) :
    AdjFullRunsWith (companionAt B σ) (sageS n) b ↔ is_mutation_acyclic_adj (companionAt B σ) none b := by
  rw [adjFullRunsWith_sage_iff hskew0 hup0 hconn0 hwild0 hks hσ hsel]
  constructor
  · rintro rfl; exact is_mutation_acyclic_adj_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel
  · intro h
    cases b with
    | true => rfl
    | false => exact absurd h (is_mutation_acyclic_adj_sage_not_false hskew0 hup0 hconn0 hwild0 hks hσ hsel)

/-- **The full program agrees with the rule-augmented capped program** at the best class (Sage's `s`, cap
`capE n β`, `β = maxAbs B`). -/
theorem adjFullRunsWith_sage_iff_capE (b : Bool) :
    AdjFullRunsWith (companionAt B σ) (sageS n) b ↔
      AdjRunsWithRules (companionAt B σ) (sageS n) (some (capE n (maxAbs B))) b := by
  rw [adjFullRunsWith_sage_iff hskew0 hup0 hconn0 hwild0 hks hσ hsel]
  constructor
  · rintro rfl; exact adjRunsWithRules_sage_capE_true hskew0 hup0 hconn0 hwild0 hks hσ hsel
  · intro h
    cases b with
    | true => rfl
    | false => exact absurd h (adjRunsWithRules_sage_capE_not_false hskew0 hup0 hconn0 hwild0 hks hσ hsel)

/-- **End to end at the best class**: the input is mutation-acyclic, and the full program (Sage's `s`, all rules,
no cap) halts with the answer `True` and never answers `False`. -/
theorem adjFull_correct_best :
    MutationAcyclic ((companionAt B σ)ᵀ - companionAt B σ) ∧
      AdjFullRunsWith (companionAt B σ) (sageS n) true ∧ ¬ AdjFullRunsWith (companionAt B σ) (sageS n) false :=
  ⟨adjFullRunsWith_yes (companion_isUnitri _) (adjFullRunsWith_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel),
    adjFullRunsWith_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel,
    adjFullRunsWith_sage_not_false hskew0 hup0 hconn0 hwild0 hks hσ hsel⟩

end Best

end QuiverMutation.UserImpl
