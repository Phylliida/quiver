import QuiverMutation.UserImpl.CapGenericB

/-!
# The adjacent program at Sage's default parameter `s = sageS n`

* `sage_rows_mem`: Sage's rows `v₊` and `v₋' = ±v₋` have entries in `ℚ⟮ρ⟯` (M0.1, `eigvec_mem_adjoin`, for `c` and `c⁻¹`).
* `sage_hgen`: at `s = sageS n` no integer `β` with `v₊(β) ≠ 0` has `s² v₊(β) + v₋'(β) = 0`, since otherwise
  `s² ∈ ℚ⟮ρ⟯` (M0.2, `sageS_sq_not_mem`). This is M0.3 in the form `theoremB_at_adj_s` uses.
* `adj_no_at_sage`, `adj_no_best_class_sage`: `adj_no_at` / `adj_no_best_class` (with positive heights) at
  `s = sageS n` instead of a selected rational `s`.
* `is_mutation_acyclic_adj_sage`: at every order of the best class, the uncapped program **as written** (Sage's
  default `s`) returns `True` and never `False`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

lemma beaconOfR_eq (U : Mat n) (s : ℝ) (vp vm : Fin n → ℝ) :
    beaconOfR U s vp vm = s • vp + s⁻¹ • sageVm U vp vm := by
  rw [beaconOfR, sageVm, one_div]

/-- **M0.1 for Sage's rows**: `v₊` and `v₋' = sageVm` have entries in `ℚ⟮ρ⟯`. -/
theorem sage_rows_mem {B0 : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
    (hwild0 : IsWild B0) (sd : SpectralData B0) (B' : Mat n)
    (hcp : (reflProd (companion B' + (companion B')ᵀ) simple).charpoly = (coxeter B0).charpoly)
    {lp lm : ℝ} {vp vm : Fin n → ℝ} (h : EigenOK (companion B') lp lm vp vm) (ep : IsEchelon vp)
    (em : IsEchelon vm) :
    ∀ k, vp k ∈ IntermediateField.adjoin ℚ ({sd.ρ} : Set ℝ) ∧
      sageVm (companion B') vp vm k ∈ IntermediateField.adjoin ℚ ({sd.ρ} : Set ℝ) := by
  obtain ⟨hlp, hlm⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd B' hcp h
  obtain ⟨-, hvp, -, hvm, -⟩ := h
  have hU : IsUnitri (companion B') := companion_isUnitri B'
  rw [coxQ_real hU] at hvp hvm
  subst hlp hlm
  set c := reflProd (companion B' + (companion B')ᵀ) simple
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hs1 : ((toReal c)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, hcp]; exact sd.simple
  have hs2 : ((toReal (coxPow hU (-1)))ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, charpoly_coxInv' B', hcp]
    exact sd.simple
  have hvmT : (toReal (coxPow hU (-1)))ᵀ *ᵥ vm = sd.ρ • vm := by
    rw [mulVec_transpose, vecMul_coxInv hU (inv_ne_zero hρ0) hvm, inv_inv]
  intro k
  refine ⟨eigvec_mem_adjoin c hs1 (by rw [mulVec_transpose, hvp]) ep k, ?_⟩
  have hm := eigvec_mem_adjoin (coxPow hU (-1)) hs2 hvmT em k
  unfold sageVm
  split_ifs
  · exact neg_mem hm
  · exact hm

/-- **M0.3 at Sage's `s`.** -/
theorem sage_hgen {B0 : Mat n} (sd : SpectralData B0) {lp lm : Fin n → ℝ}
    (hlp : ∀ k, lp k ∈ IntermediateField.adjoin ℚ ({sd.ρ} : Set ℝ))
    (hlm : ∀ k, lm k ∈ IntermediateField.adjoin ℚ ({sd.ρ} : Set ℝ)) :
    ∀ β : Vec n, lp ⬝ᵥ vR β ≠ 0 → sageS n ^ 2 * (lp ⬝ᵥ vR β) + lm ⬝ᵥ vR β ≠ 0 := by
  intro β hne h
  set K := IntermediateField.adjoin ℚ ({sd.ρ} : Set ℝ)
  have hdot : ∀ l : Fin n → ℝ, (∀ k, l k ∈ K) → l ⬝ᵥ vR β ∈ K := fun l hl => by
    simp only [dotProduct, vR]
    exact sum_mem fun k _ => mul_mem (hl k) (intCast_mem K (β k))
  have hs : sageS n ^ 2 = -(lm ⬝ᵥ vR β) / (lp ⬝ᵥ vR β) := by
    field_simp; linarith
  have hρ : aeval sd.ρ (coxeter B0).charpoly = 0 := by
    have := sd.isRoot
    rw [IsRoot, coxPoly, eval_map] at this
    rwa [aeval_def]
  apply sageS_sq_not_mem (coxeter B0) hρ
  rw [hs]
  exact div_mem (neg_mem (hdot lm hlm)) (hdot lp hlp)

theorem adj_no_at_sage {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (σ : Equiv.Perm (Fin n))
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L) :
    ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
      IsEchelon vm → SignTest (companionAt B σ) vp ∨ SignTest (companionAt B σ) vm →
        (∀ k, vp k ≠ 0) ∧ (∀ k, vm k ≠ 0) ∧
        NoInfiniteAdjDescent (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) ∧
        (∀ C, Visited (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C →
          ∀ i, 0 < ev (beaconOfR (companionAt B σ) (sageS n) vp vm) (C i)) ∧
        ∀ mmax, window (sageS n ^ 2) lp vp vm ≤ mmax →
          AdjReturns (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) mmax true := by
  obtain ⟨hcp, hB⟩ := theoremB_at_adj_s hskew0 hup0 hconn0 hwild0 sd σ hL
  intro lp lm vp vm h ep em htest
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri _
  obtain ⟨hlpρ, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h
  obtain ⟨hp0, hm0, hrest⟩ := hB vp (sageVm U vp vm) x0 hvp hvm hx0 hpos
  have htest' : SignTest U vp ∨ SignTest U (sageVm U vp vm) :=
    htest.imp id signTest_sageVm
  set s : ℝ := sageS n with hsdef
  have hrows := sage_rows_mem hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp h ep em
  obtain ⟨hterm, hout⟩ := hrest s (sageS_pos n)
    (sage_hgen sd (fun k => (hrows k).1) (fun k => (hrows k).2))
  have hψ : beaconOfR U s vp vm = s • vp + s⁻¹ • sageVm U vp vm := beaconOfR_eq U s vp vm
  have hnoinf : NoInfiniteAdjDescent U (beaconOfR U s vp vm) := by
    rw [hψ]; exact hterm
  have hhalt := adj_halts_of_noInf hU hnoinf
  have hheights : ∀ C, Visited U (beaconOfR U s vp vm) C → ∀ i, 0 < ev (beaconOfR U s vp vm) (C i) := by
    intro C hv
    obtain ⟨hreach, -⟩ := hv.reach hU
    rw [hψ] at hreach ⊢
    exact (hout C hreach).1
  have hm0v : ∀ k, vm k ≠ 0 := fun k h0 => hm0 k (by
    rw [← abs_eq_zero, abs_sageVm, h0, abs_zero])
  refine ⟨hp0, hm0v, hnoinf, hheights, fun mmax hm => ?_⟩
  obtain ⟨b, hb⟩ := hhalt mmax
  obtain ⟨C, hv, hnone, hfin⟩ := adjReturns_iff.1 hb
  obtain ⟨hreach, hgram⟩ := hv.reach hU
  have hterminal : ∀ Γ', ¬ AStep U (beaconOfR U s vp vm) C Γ' := (adjStep_none_iff hgram).1 hnone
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
  have hs0 : (0 : ℝ) < s := sageS_pos n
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
  have hwin : WindowOK ((s : ℝ) ^ 2) sd.ρ vp (sageVm U vp vm) (window (s ^ 2) lp vp vm) := by
    rw [windowOK_abs (abs_sageVm U vp vm), hlpρ]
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


theorem adj_no_best_class_sage {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ)
    (hsel : SageSelected (companionAt B σ)) :
    ∀ (lp lm : ℝ) (vp vm : Fin n → ℝ), EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp →
        IsEchelon vm →
        (∀ k, vp k ≠ 0) ∧ (∀ k, vm k ≠ 0) ∧
        NoInfiniteAdjDescent (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) ∧
        (∀ C, Visited (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C →
          ∀ i, 0 < ev (beaconOfR (companionAt B σ) (sageS n) vp vm) (C i)) ∧
        ∀ mmax, window (sageS n ^ 2) lp vp vm ≤ mmax →
          AdjReturns (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) mmax true := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  have hcp := (theoremB_at_adj hskew0 hup0 hconn0 hwild0 sd σ hL).1
  have h := adj_no_at_sage hskew0 hup0 hconn0 hwild0 sd σ hL
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  intro lp' lm' vp' vm' he' ep' em'
  obtain ⟨rfl, rfl⟩ :=
    eigenOK_unique hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he he' ep em ep' em'
  obtain ⟨hlp, -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he
  obtain ⟨hlp', -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he'
  rw [show lp' = lp by rw [hlp, hlp']]
  exact h lp lm _ _ he ep em htest


/-! ### The whole program at Sage's default `s` -/

section Whole

variable {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B)
  {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ) (hsel : SageSelected (companionAt B σ))
include hskew0 hup0 hconn0 hwild0 hks hσ hsel

/-- At Sage's `s`, for every eigen choice Sage can make: the window loop stops, the beacon is a Sage beacon, and the
uncapped loop returns `True` at the window `adjWindow`, with positive heights along the run. -/
theorem adj_sage_run (lp lm : ℝ) (vp vm : Fin n → ℝ) (he : EigenOK (companionAt B σ) lp lm vp vm)
    (ep : IsEchelon vp) (em : IsEchelon vm) :
    AdjWindowReturns (sageS n) lp vp vm ∧
    (∀ C, Visited (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C →
      ∀ i, 0 < ev (beaconOfR (companionAt B σ) (sageS n) vp vm) (C i)) ∧
    AdjReturns (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm)
      (adjWindow (sageS n) lp vp vm) true := by
  obtain ⟨hp0, hm0, -, hheights, hret⟩ := adj_no_best_class_sage hskew0 hup0 hconn0 hwild0 hks hσ hsel
    lp lm vp vm he ep em
  have hnz : ¬ ((∃ k, vp k = 0) ∨ (∃ k, vm k = 0)) := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact hp0 k hk
    · exact hm0 k hk
  have hwin : adjWindow (sageS n) lp vp vm = window (sageS n ^ 2) lp vp vm := by
    unfold adjWindow; rw [if_neg hnz]
  -- `λ₊ = ρ > 1`
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  have hcp := (theoremB_at_adj hskew0 hup0 hconn0 hwild0 sd σ hL).1
  obtain ⟨hlp, -⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he
  refine ⟨Or.inr (Or.inr (exists_windowOK (by have := sageS_pos (m + 1); positivity)
    (by rw [hlp]; exact sd.one_lt) hp0 hm0)), hheights, ?_⟩
  rw [hwin]; exact hret _ le_rfl

/-- **The program as written, at the best class**: `is_mutation_acyclic_adj` with Sage's default `s` and no cap
returns `True`. -/
theorem is_mutation_acyclic_adj_sage_true : is_mutation_acyclic_adj (companionAt B σ) none true := by
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  obtain ⟨hw, -, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ ⟨lp, lm, vp, vm, he, ep, em,
    htest⟩ lp lm vp vm he ep em
  exact ⟨sageS_pos n, lp, lm, vp, vm, he, ep, em, hw, hret⟩

/-- **The program as written never answers `False` at the best class** (Sage's default `s`, no cap). -/
theorem is_mutation_acyclic_adj_sage_not_false : ¬ is_mutation_acyclic_adj (companionAt B σ) none false := by
  rintro ⟨-, lp, lm, vp, vm, he, ep, em, -, hr⟩
  obtain ⟨-, -, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  exact absurd (AdjRunsTo.unique hr hret) (by decide)

/-- **No stopping rule fires at Sage's `s`** on any visited family of the best-class run. -/
theorem adjRules_sage_noFire (lp lm : ℝ) (vp vm : Fin n → ℝ) (he : EigenOK (companionAt B σ) lp lm vp vm)
    (ep : IsEchelon vp) (em : IsEchelon vm) :
    ∀ C, Visited (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C →
      ¬ RuleFires (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C := by
  obtain ⟨-, hheights, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  have hU : IsUnitri (companionAt B σ) := companion_isUnitri _
  intro C hv hr
  obtain ⟨CT, hvT, hgT, hobT⟩ := exists_final_of_true hU hret
  exact not_psiFinite_of_ruleFires hU hv hr
    (psiFinite_of_astep_obtuse hU (two_le_of_ruleFires hr) (hvT.reach hU).1 hgT hobT (hheights CT hvT))

/-- **The rule-augmented program at Sage's `s` returns `True` at the best class** (no cap). -/
theorem adjRunsWithRules_sage_true : AdjRunsWithRules (companionAt B σ) (sageS n) none true := by
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  have hsel' : SageSelected (companionAt B σ) := ⟨lp, lm, vp, vm, he, ep, em, htest⟩
  obtain ⟨hw, -, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em
  exact ⟨sageS_pos n, lp, lm, vp, vm, he, ep, em, hw,
    (adjRules_iff_of_noFire (adjRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em)
      true).2 hret⟩

/-- **The rule-augmented program at Sage's `s` never answers `False` at the best class** (no cap): neither a rule
nor the final test can produce `False` there. -/
theorem adjRunsWithRules_sage_not_false : ¬ AdjRunsWithRules (companionAt B σ) (sageS n) none false := by
  rintro ⟨-, lp, lm, vp, vm, he, ep, em, -, hr⟩
  obtain ⟨-, -, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  have hr' := (adjRules_iff_of_noFire (adjRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm
    he ep em) false).1 hr
  exact absurd (AdjRunsTo.unique hr' hret) (by decide)

end Whole

end QuiverMutation.UserImpl
