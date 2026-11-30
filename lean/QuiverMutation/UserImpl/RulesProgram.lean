import QuiverMutation.UserImpl.RulesTri
import QuiverMutation.UserImpl.RulesPair
import QuiverMutation.UserImpl.AdjNo

/-!
# The adjacent program with the stopping rules R1 and Tri

`TERMINATION-PROOF.md` §6 (Theorem 6.2(a)) and §10 (Theorem 10.4(a)). The rule-augmented program checks R1 and Tri
on the current family at the top of every iteration of the main loop (after the cap test, before
`descend_adjacent`), and returns `False` when a rule fires (`loopBodyR`, `AdjRulesRunsTo`, `AdjRunsWithRules`).

* `rules_sim`: along the run, the augmented loop agrees with the original loop, or it has returned `False` because a
  rule fired at a visited family.
* **YES soundness** `adjRules_true`, `adjRunsWithRules_yes`: an augmented `True` is an original `True`, hence correct.
* **Same answers** `adjRules_of_adjRunsTo`: if the original program (capped or not) returns `b` and the visited
  families have nonzero heights, the augmented program returns `b`. A rule firing at a visited family makes
  `PsiFinite` fail (`not_psiFinite_of_ruleFires`: R1 by the rank-2 orbit, Tri by Lemma 10.1), while an original
  `True` ends at an obtuse visited family with positive heights, where Lemma 6.1(a) gives `PsiFinite`.
  `adjRules_of_adjRunsTo_generic`: the same under `ψ(β) ≠ 0` for all real roots `β`.
* **NO soundness at the best class** `adjRules_no_best_class` (and `_capped`): in the setting of
  `adj_no_best_class` (input mutation equivalent to a connected wild acyclic quiver, order of the best class), among
  any `n + 1` positive rationals some `s` has: for every beacon Sage can return, no rule fires at any visited family
  and the augmented program returns `True` for every window `mmax ≥ sageWindow s λ₊ v₊ v₋` (capped: for every cap
  bounding the visited entries). So at such `s`, an augmented `False` (in particular one caused by a rule) means that
  the input is not of that kind. The proof needs positive heights at the visited families, which `theoremB_at_adj`
  provides; `adj_no_at_heights` and `adj_no_best_class_heights` are `adj_no_at` and `adj_no_best_class` with that
  extra conclusion (same proofs).
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **A Tier 1 stopping rule fires** at the family `C`: R1 (isotropic pair) or Tri (rank-one triple). -/
def RuleFires1 (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop := R1Fires U ψ C ∨ TriFires U C

/-- **A stopping rule fires** at the family `C`: R1, Tri (Tier 1) or Pair (Tier 2). -/
def RuleFires (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop := RuleFires1 U ψ C ∨ PairFires U ψ C

lemma two_le_of_ruleFires {U : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} (h : RuleFires U ψ C) : 2 ≤ n := by
  have hne : ∃ i j : Fin n, i ≠ j := by
    rcases h with (⟨i, j, hij, -⟩ | ⟨i, j, -, hij, -⟩) | ⟨i, j, hij, -⟩
    · exact ⟨i, j, hij⟩
    · exact ⟨i, j, hij⟩
    · exact ⟨i, j, hij⟩
  obtain ⟨i, j, hij⟩ := hne
  by_contra hn
  push Not at hn
  exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))

/-- **A firing Tier 1 rule rules out Lemma 6.1(a)'s conclusion** at every visited family. -/
theorem not_psiFinite_of_ruleFires {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hv : Visited U ψ C) (h : RuleFires1 U ψ C) : ¬ PsiFinite (U + Uᵀ) ψ := by
  obtain ⟨hreach, hgram⟩ := hv.reach hU
  rcases h with h | h
  · exact not_psiFinite_of_r1Fires hU hreach h
  · exact not_psiFinite_of_triFires hU hreach hgram h

/-- **No rule fires on a run that reaches an obtuse visited family with positive heights.** -/
theorem ruleFires_contra {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C CT : Fin n → Vec n}
    (hv : Visited U ψ C) (h : RuleFires U ψ C) (hvT : Visited U ψ CT) (hgT : IsUnitri (gram U CT))
    (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0) (hposT : ∀ a, 0 < ev ψ (CT a)) : False := by
  rcases h with h1 | hp
  · exact not_psiFinite_of_ruleFires hU hv h1
      (psiFinite_of_astep_obtuse hU (two_le_of_ruleFires (Or.inl h1)) (hvT.reach hU).1 hgT hobT hposT)
  · exact pairFires_contra hU hv hp hvT hgT hobT hposT

/-! ### The augmented program -/

open Classical in
/-- One iteration of the main loop with the rules: after the cap test, `return False` if R1 or Tri fires. -/
noncomputable def loopBodyR (U : Mat n) (ψ : Fin n → ℝ) (cap : Option ℕ) (mmax : ℕ) :
    LoopState n → LoopState n
  | .run C =>
    if CapHit cap C then .done false
    else if RuleFires U ψ C then .done false
    else match adjStep U ψ C with
      | none => .done (adjFinal U C mmax)
      | some r => .run r.2
  | .done b => .done b

/-- The rule-augmented program (beacon `ψ`, cap `cap`, window `mmax`) returns `b`. -/
def AdjRulesRunsTo (U : Mat n) (ψ : Fin n → ℝ) (cap : Option ℕ) (mmax : ℕ) (b : Bool) : Prop :=
  ∃ k, (loopBodyR U ψ cap mmax)^[k] (.run (initFamily ψ)) = .done b

/-- The whole rule-augmented program at the parameter `s` (as `AdjRunsWith`). -/
def AdjRunsWithRules (U : Mat n) (s : ℝ) (cap : Option ℕ) (b : Bool) : Prop :=
  0 < s ∧ ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK U lp lm vp vm ∧ IsEchelon vp ∧
    IsEchelon vm ∧ AdjWindowReturns s lp vp vm ∧
    AdjRulesRunsTo U (beaconOfR U s vp vm) cap (adjWindow s lp vp vm) b

section Sim

variable {U : Mat n} {ψ : Fin n → ℝ} {cap : Option ℕ} {mmax : ℕ}

/-- The families held by the original loop are visited. -/
lemma run_visited {k : ℕ} {C : Fin n → Vec n}
    (h : (loopBody U ψ cap mmax)^[k] (.run (initFamily ψ)) = .run C) : Visited U ψ C := by
  cases cap with
  | none => exact ⟨k, (iterate_none_run k _ C).1 h⟩
  | some E =>
    rcases capped_sim (U := U) (ψ := ψ) E mmax k with h' | h'
    · rw [h'] at h; exact ⟨k, (iterate_none_run k _ C).1 h⟩
    · rw [h'] at h; cases h

/-- **The augmented loop follows the original one**, or has returned `False` because a rule fired at a visited
family. -/
lemma rules_sim : ∀ k,
    (loopBodyR U ψ cap mmax)^[k] (.run (initFamily ψ)) = (loopBody U ψ cap mmax)^[k] (.run (initFamily ψ)) ∨
      ((loopBodyR U ψ cap mmax)^[k] (.run (initFamily ψ)) = .done false ∧
        ∃ C, Visited U ψ C ∧ RuleFires U ψ C)
  | 0 => Or.inl rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases rules_sim k with h | ⟨h, hC⟩
    · rw [h]
      cases h' : (loopBody U ψ cap mmax)^[k] (.run (initFamily ψ)) with
      | done b => exact Or.inl rfl
      | run C =>
        have hv := run_visited h'
        by_cases hc : CapHit cap C
        · left; simp only [loopBodyR, loopBody, if_pos hc]
        · by_cases hr : RuleFires U ψ C
          · right
            exact ⟨by simp only [loopBodyR, if_neg hc, if_pos hr], C, hv, hr⟩
          · left
            simp only [loopBodyR, loopBody, if_neg hc, if_neg hr]
            cases adjStep U ψ C <;> rfl
    · rw [h]; exact Or.inr ⟨rfl, hC⟩

/-- **YES soundness of the augmented loop**: an augmented `True` is an original `True`. -/
theorem adjRules_true (h : AdjRulesRunsTo U ψ cap mmax true) : AdjRunsTo U ψ cap mmax true := by
  obtain ⟨k, hk⟩ := h
  rcases rules_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) k with h' | ⟨h', -⟩
  · exact ⟨k, h'.symm.trans hk⟩
  · rw [h'] at hk; cases hk

/-- An original `True` ends at a visited obtuse family. -/
lemma exists_final_of_true (hU : IsUnitri U) (h : AdjRunsTo U ψ cap mmax true) :
    ∃ C, Visited U ψ C ∧ IsUnitri (gram U C) ∧ ∀ a b, a < b → bil U (C a) (C b) ≤ 0 := by
  have h' : AdjReturns U ψ mmax true := by
    cases cap with
    | none => exact h
    | some E => exact adjReturns_of_capped_true h
  obtain ⟨C, hv, -, hfin⟩ := adjReturns_iff.1 h'
  simp only [adjFinal, Bool.and_eq_true, decide_eq_true_eq] at hfin
  refine ⟨C, hv, (hv.reach hU).2, fun a b hab => ?_⟩
  rw [← adjGram_apply]; exact hfin.1 a b hab

/-- **Same answers.** If the original program returns `b` and no visited vector has height `0`, the augmented
program returns `b`: a rule never fires on a run that ends with `True`. -/
theorem adjRules_of_adjRunsTo (hU : IsUnitri U) {b : Bool} (h : AdjRunsTo U ψ cap mmax b)
    (hpos : ∀ C, Visited U ψ C → ∀ i, ev ψ (C i) ≠ 0) : AdjRulesRunsTo U ψ cap mmax b := by
  obtain ⟨k, hk⟩ := h
  rcases rules_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) k with h' | ⟨h', C, hv, hr⟩
  · exact ⟨k, h'.trans hk⟩
  · cases b with
    | false => exact ⟨k, h'⟩
    | true =>
      exfalso
      obtain ⟨CT, hvT, hgT, hobT⟩ := exists_final_of_true hU ⟨k, hk⟩
      have hhT := hvT.heightInv
      exact ruleFires_contra hU hv hr hvT hgT hobT
        (fun i => lt_of_le_of_ne (hhT i).1 (hpos CT hvT i).symm)

/-- **Same answers** for a beacon that vanishes on no real root of `U + Uᵀ`. -/
theorem adjRules_of_adjRunsTo_generic (hU : IsUnitri U) {b : Bool} (h : AdjRunsTo U ψ cap mmax b)
    (hgen : ∀ β, IsRealRoot (U + Uᵀ) β → ev ψ β ≠ 0) : AdjRulesRunsTo U ψ cap mmax b := by
  obtain ⟨k, hk⟩ := h
  rcases rules_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) k with h' | ⟨h', C, hv, hr⟩
  · exact ⟨k, h'.trans hk⟩
  · cases b with
    | false => exact ⟨k, h'⟩
    | true =>
      exfalso
      have hn := two_le_of_ruleFires hr
      obtain ⟨CT, hvT, hgT, hobT⟩ := exists_final_of_true hU ⟨k, hk⟩
      have hhT := hvT.heightInv
      exact ruleFires_contra hU hv hr hvT hgT hobT
        (fun i => lt_of_le_of_ne (hhT i).1
          (hgen _ (isRealRoot_of_astep hU hn (hvT.reach hU).1 i)).symm)

/-- When no rule fires at a visited family, the augmented program is the original one. -/
theorem adjRules_iff_of_noFire (hno : ∀ C, Visited U ψ C → ¬ RuleFires U ψ C) (b : Bool) :
    AdjRulesRunsTo U ψ cap mmax b ↔ AdjRunsTo U ψ cap mmax b := by
  constructor
  · rintro ⟨k, hk⟩
    rcases rules_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) k with h' | ⟨-, C, hv, hr⟩
    · exact ⟨k, h'.symm.trans hk⟩
    · exact absurd hr (hno C hv)
  · rintro ⟨k, hk⟩
    rcases rules_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) k with h' | ⟨-, C, hv, hr⟩
    · exact ⟨k, h'.trans hk⟩
    · exact absurd hr (hno C hv)

end Sim

/-- **YES soundness of the whole augmented program**, capped or not, at every `s`. -/
theorem adjRunsWithRules_yes {U : Mat n} (hU : IsUnitri U) {s : ℝ} {cap : Option ℕ}
    (h : AdjRunsWithRules U s cap true) : MutationAcyclic (Uᵀ - U) := by
  obtain ⟨hs, lp, lm, vp, vm, he, ep, em, hw, hr⟩ := h
  exact adjRunsWith_yes hU ⟨hs, lp, lm, vp, vm, he, ep, em, hw, adjRules_true hr⟩

/-- **Same answers for the whole program**: at a parameter `s` where every beacon Sage can return vanishes on no
real root, the augmented program returns whatever the original one returns (capped or not). -/
theorem adjRunsWithRules_of_adjRunsWith {U : Mat n} (hU : IsUnitri U) {s : ℝ} {cap : Option ℕ} {b : Bool}
    (h : AdjRunsWith U s cap b)
    (hgen : ∀ ψ, AdjBeaconOK U s ψ → ∀ β, IsRealRoot (U + Uᵀ) β → ev ψ β ≠ 0) :
    AdjRunsWithRules U s cap b := by
  obtain ⟨hs, lp, lm, vp, vm, he, ep, em, hw, hr⟩ := h
  exact ⟨hs, lp, lm, vp, vm, he, ep, em, hw, adjRules_of_adjRunsTo_generic hU hr
    (hgen _ ⟨hs, lp, lm, vp, vm, he, ep, em, rfl⟩)⟩

/-! ### The best class -/

/-- `adj_no_at` with one more conclusion: positive heights at every visited family (the same proof). -/
theorem adj_no_at_heights {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (σ : Equiv.Perm (Fin n))
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L) :
    ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm →
      SignTest (companionAt B σ) vp ∨ SignTest (companionAt B σ) vm →
      ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
        NoInfiniteAdjDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        (∀ C, Visited (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) C →
          ∀ i, 0 < ev (beaconOf (companionAt B σ) s vp vm) (C i)) ∧
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjReturns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨hcp, hB⟩ := theoremB_at_adj hskew0 hup0 hconn0 hwild0 sd σ hL
  intro lp lm vp vm h htest S hS hSpos
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri _
  obtain ⟨hlpρ, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h
  obtain ⟨hp0, hm0, hrest⟩ := hB vp (sageVm U vp vm) x0 hvp hvm hx0 hpos
  have htest' : SignTest U vp ∨ SignTest U (sageVm U vp vm) :=
    htest.imp id signTest_sageVm
  obtain ⟨s, hsS, hterm, hout⟩ := hrest S hS hSpos
  have hψ : beaconOf U s vp vm = (s : ℝ) • vp + (s : ℝ)⁻¹ • sageVm U vp vm := beaconOf_eq U s vp vm
  have hnoinf : NoInfiniteAdjDescent U (beaconOf U s vp vm) := by
    rw [hψ]; exact hterm
  have hhalt := adj_halts_of_noInf hU hnoinf
  have hheights : ∀ C, Visited U (beaconOf U s vp vm) C → ∀ i, 0 < ev (beaconOf U s vp vm) (C i) := by
    intro C hv
    obtain ⟨hreach, -⟩ := hv.reach hU
    rw [hψ] at hreach ⊢
    exact (hout C hreach).1
  refine ⟨s, hsS, hnoinf, hheights, fun mmax hm => ?_⟩
  obtain ⟨b, hb⟩ := hhalt mmax
  obtain ⟨C, hv, hnone, hfin⟩ := adjReturns_iff.1 hb
  obtain ⟨hreach, hgram⟩ := hv.reach hU
  have hterminal : ∀ Γ', ¬ AStep U (beaconOf U s vp vm) C Γ' := (adjStep_none_iff hgram).1 hnone
  rw [hψ] at hreach hterminal
  obtain ⟨hheights', hfinal⟩ := hout C hreach
  obtain ⟨-, hob, hcert⟩ := hfinal hterminal
  obtain ⟨m, g, r, hg, hr, hne, hsc, hst⟩ := hcert htest'
  obtain ⟨Q, hQ⟩ := reach_dstep hreach
  have hS := isCartanLike_symm_of_unitri hU
  have hreachQ : Reachable (U + Uᵀ) (C ∘ Q) :=
    reachable_of_chain hS hQ (reachable_initFamily hS (two_le_of_wild hskew0 hup0 hwild0) _)
  have hCQ : (C ∘ ⇑Q) ∘ ⇑Q.symm = C := by funext a; simp
  have hG1 : IsUnitri ((colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm))ᵀ * U * colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm)) := by
    rw [hCQ, colMat_gram]; exact hgram
  have hG2 : ∀ a b, a < b →
      ((colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm))ᵀ * U * colMat ((C ∘ ⇑Q) ∘ ⇑Q.symm)) a b ≤ 0 := by
    intro a b hab; rw [hCQ, colMat_gram, gram_apply]; exact hob a b hab
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
  have hθpos : ∀ i, 0 < (s : ℝ) ^ 2 * (vp ⬝ᵥ vR ((C ∘ Q) i)) +
      sageVm U vp vm ⬝ᵥ vR ((C ∘ Q) i) := by
    intro i
    have h1 := hheights' (Q i)
    rw [ev_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 := mul_pos hs0 h1
    have e : (s : ℝ) * ((s : ℝ) * (vp ⬝ᵥ vR (C (Q i))) +
        (s : ℝ)⁻¹ * (sageVm U vp vm ⬝ᵥ vR (C (Q i)))) =
        (s : ℝ) ^ 2 * (vp ⬝ᵥ vR (C (Q i))) + sageVm U vp vm ⬝ᵥ vR (C (Q i)) := by
      field_simp
    simp only [Function.comp_apply]
    linarith
  have hm0' : ∀ k, vm k ≠ 0 := fun k h0 => hm0 k (by
    rw [← abs_eq_zero, abs_sageVm, h0, abs_zero])
  have hwin : WindowOK ((s : ℝ) ^ 2) sd.ρ vp (sageVm U vp vm) (sageWindow s lp vp vm) := by
    rw [windowOK_abs (abs_sageVm U vp vm), sageWindow, hlpρ]
    exact window_spec (exists_windowOK (by positivity) sd.one_lt hp0 hm0')
  have hcertQ : CertifyAt B σ Q.symm (C ∘ Q) m := ⟨g, r, hg, by rw [hCQ]; exact hr, hne, hsc, hst⟩
  have hcQ := certify_window σ hreachQ Q.symm hG1 hG2 sd.one_lt hvp hvm (by positivity) hθpos
    hwin hm hcertQ
  have hc := certify_isSome_of_comp hU Q hcQ (isUnit_det_of_gram hU hG1)
  have htrue : adjFinal U C mmax = true := by
    simp only [adjFinal, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun a b hab => by rw [adjGram_apply]; exact hob a b hab, hc⟩
  rw [htrue] at hfin
  subst hfin
  exact hb

/-- `adj_no_best_class` with positive heights at every visited family (the same proof). -/
theorem adj_no_best_class_heights {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)
    (hsel : SageSelected (companionAt B σ)) :
    ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm →
        NoInfiniteAdjDescent (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) ∧
        (∀ C, Visited (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) C →
          ∀ i, 0 < ev (beaconOf (companionAt B σ) s vp vm) (C i)) ∧
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjReturns (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) mmax true := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  have hcp := (theoremB_at_adj hskew0 hup0 hconn0 hwild0 sd σ hL).1
  have h := adj_no_at_heights hskew0 hup0 hconn0 hwild0 sd σ hL
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  intro S hS hSpos
  obtain ⟨s, hsS, hnoinf, hheights, hret⟩ := h lp lm vp vm he htest S hS hSpos
  refine ⟨s, hsS, beaconOK_exists hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp (hSpos s hsS),
    fun lp' lm' vp' vm' he' ep' em' => ?_⟩
  obtain ⟨rfl, rfl⟩ :=
    eigenOK_unique hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he he' ep em ep' em'
  obtain ⟨hlp, -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he
  obtain ⟨hlp', -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he'
  rw [show lp' = lp by rw [hlp, hlp']]
  exact ⟨hnoinf, hheights, hret⟩

/-- **NO soundness of the rules at the best class.** Let `B` be mutation equivalent to a connected wild acyclic
upper labelled `B⁰` and `σ ∈ Λ(B)` with `SageSelected`. Among any `n + 1` distinct positive rationals some `s`
has: `beacon_vector(c, s, U)` returns, and for every beacon it can return, **no rule fires at any visited family**
and the augmented program returns `True` for every window `mmax ≥ sageWindow s λ₊ v₊ v₋`. -/
theorem adjRules_no_best_class {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)
    (hsel : SageSelected (companionAt B σ)) :
    ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm →
        (∀ C, Visited (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) C →
          ¬ RuleFires (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) C) ∧
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjRulesRunsTo (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) none mmax true := by
  intro S hS hSpos
  obtain ⟨s, hsS, hex, h⟩ := adj_no_best_class_heights hskew0 hup0 hconn0 hwild0 hks hσ hsel S hS hSpos
  refine ⟨s, hsS, hex, fun lp lm vp vm he ep em => ?_⟩
  obtain ⟨-, hheights, hret⟩ := h lp lm vp vm he ep em
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri _
  have hnofire : ∀ C, Visited U (beaconOf U s vp vm) C → ¬ RuleFires U (beaconOf U s vp vm) C := by
    intro C hv hr
    obtain ⟨CT, hvT, hgT, hobT⟩ := exists_final_of_true hU (hret _ le_rfl)
    exact ruleFires_contra hU hv hr hvT hgT hobT (hheights CT hvT)
  exact ⟨hnofire, fun mmax hm => (adjRules_iff_of_noFire hnofire true).2 (hret mmax hm)⟩

/-- **NO soundness of the rules at the best class, capped program**: the same `s` works for the augmented capped
program, for every cap `E` that bounds the entries of all visited families. -/
theorem adjRules_no_best_class_capped {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)
    (hsel : SageSelected (companionAt B σ)) :
    ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
      (∃ ψ, BeaconOK (companionAt B σ) s ψ) ∧
      ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm → ∀ E : ℕ,
        VisitedBounded (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) E →
        ∀ mmax, sageWindow s lp vp vm ≤ mmax →
          AdjRulesRunsTo (companionAt B σ) (beaconOf (companionAt B σ) s vp vm) (some E) mmax true := by
  intro S hS hSpos
  obtain ⟨s, hsS, hex, h⟩ := adjRules_no_best_class hskew0 hup0 hconn0 hwild0 hks hσ hsel S hS hSpos
  refine ⟨s, hsS, hex, fun lp lm vp vm he ep em E hE mmax hm => ?_⟩
  obtain ⟨hnofire, hret⟩ := h lp lm vp vm he ep em
  refine (adjRules_iff_of_noFire hnofire true).2 ?_
  exact adjReturnsCapped_of_adjReturns ((adjRules_iff_of_noFire hnofire true).1 (hret mmax hm)) hE

end QuiverMutation.UserImpl
