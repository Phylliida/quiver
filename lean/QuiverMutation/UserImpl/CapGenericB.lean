import QuiverMutation.UserImpl.CapGeneric

/-!
# Theorem B for the adjacent descent at a fixed real `s` (no rational selection)

`theoremB_at_adj_s` is `theoremB_at_adj` (AdjNo.lean) with the selection of a generic rational `s`
(`TF.exists_generic_s`) replaced by a hypothesis on a fixed real `s > 0`: no integer vector `β` with
`λ₊(β) ≠ 0` has `s² λ₊(β) + λ₋(β) = 0`. It gives the genericity `tu x ≠ A/s²` through `β = L⁻¹ tclass x`
(`ev_phiU_tclass`, `pq_ne`). The rest of the proof is that of `theoremB_at_adj`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

lemma ev_sub_fun (φ χ : Fin n → ℝ) (v : Vec n) : ev (φ - χ) v = ev φ v - ev χ v := by
  simp only [ev, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma ev_smul_fun' (c : ℝ) (φ : Fin n → ℝ) (v : Vec n) : ev (c • φ) v = c * ev φ v := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem theoremB_at_adj_s {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) (sd : SpectralData B0) (σ : Equiv.Perm (Fin n))
    {L : Mat n} (hL : IsTransport B0 (companionAt B σ) L) :
    (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
    ∀ (lp lm x0 : Fin n → ℝ),
      (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
        sd.ρ * (lp ⬝ᵥ x)) →
      (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
        sd.ρ⁻¹ * (lm ⬝ᵥ x)) →
      (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B σ) x0 z) → 0 < chiR (companionAt B σ) x0 x0 →
      (∀ k, lp k ≠ 0) ∧ (∀ k, lm k ≠ 0) ∧
      ∀ s : ℝ, 0 < s → (∀ β : Vec n, lp ⬝ᵥ vR β ≠ 0 → s ^ 2 * (lp ⬝ᵥ vR β) + lm ⬝ᵥ vR β ≠ 0) →
        (∀ chain : ℕ → (Fin n → Vec n),
          chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
          ¬ ∀ k, AStep (companionAt B σ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
            (chain k) (chain (k + 1))) ∧
        ∀ Γ, Relation.ReflTransGen (AStep (companionAt B σ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
            (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ →
          (∀ i, 0 < ev ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (Γ i)) ∧
          ((∀ Γ', ¬ AStep (companionAt B σ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ Γ') →
            IsUnitri (gram (companionAt B σ) Γ) ∧
            (∀ a b, a < b → bil (companionAt B σ) (Γ a) (Γ b) ≤ 0) ∧
            (SignTest (companionAt B σ) lp ∨ SignTest (companionAt B σ) lm →
              CertifyOK B σ 1 Γ)) := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd⟩⟩
  have hF := axisFacts hskew0 hup0 hconn0 hwild0 sd
  obtain ⟨hgram, hroots, hgenL⟩ := hL
  set U := companionAt B σ
  have hUunit : IsUnitri U := companion_isUnitri _
  have hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hUunit hgram
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew0 hup0]
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter B0).charpoly :=
    (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨hcharp, fun lp lm x0 hlp hlm hx0 hpos => ?_⟩
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    TF.transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have hκm : κm ≠ 0 := fun h => by rw [h, mul_zero] at hκ; exact lt_irrefl _ hκ
  have hLe : ∀ k, toReal L *ᵥ (Pi.single k 1 : Fin n → ℝ) = vR (L *ᵥ simple k) := by
    intro k
    rw [show (Pi.single k 1 : Fin n → ℝ) = vR (simple k) by
      ext j; simp [vR, simple, Pi.single_apply], toReal_mulVec]
  have hlpk : ∀ k, lp k = -κp * ev (pF sd) (L *ᵥ simple k) := by
    intro k
    have := hlp' (Pi.single k 1)
    rw [dotProduct_single, mul_one, hLe] at this
    rw [this, ev_eq_dotProduct, pF, neg_dotProduct]; ring
  have hlmk : ∀ k, lm k = -κm * ev (qF sd) (L *ᵥ simple k) := by
    intro k
    have := hlm' (Pi.single k 1)
    rw [dotProduct_single, mul_one, hLe] at this
    rw [this, ev_eq_dotProduct, qF, neg_dotProduct]; ring
  have hlp0 : ∀ k, lp k ≠ 0 := fun k => by
    rw [hlpk]; exact mul_ne_zero (neg_ne_zero.2 hκp) (hF.pq_ne (hroots k)).1
  have hlm0 : ∀ k, lm k ≠ 0 := fun k => by
    rw [hlmk]; exact mul_ne_zero (neg_ne_zero.2 hκm) (hF.pq_ne (hroots k)).2
  refine ⟨hlp0, hlm0, fun s hs0 hgen => ?_⟩
  -- a generic value of `s`
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  obtain ⟨hu, hψ⟩ := DerivedModel.transport_axis sd hκ hlp' hlm' hs0
  have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
    simp only [A]; field_simp
  rw [huA] at hu hψ
  -- genericity from `hgen` (in place of `TF.exists_generic_s`)
  have hsgen : ∀ x : ℤ × Fin n, tu sd x ≠ A / s ^ 2 := by
    intro x hx
    set t := tclass B0 x.1 x.2 with htdef
    have htroot : IsRealRoot (cartan B0) t := tclass_isRealRoot hskew0 hup0 x.1 x.2
    obtain ⟨hpt, hqt⟩ := hF.pq_ne htroot
    have hφ : ev (phiU sd (A / s ^ 2)) t = 0 := by
      rw [htdef, ev_phiU_tclass hskew0 hup0 sd, ← hx]; ring
    set β : Vec n := L⁻¹ *ᵥ t with hβdef
    have hLβ : L *ᵥ β = t := by
      rw [hβdef, mulVec_mulVec, mul_nonsing_inv _ hdetL, one_mulVec]
    have hlpβ : lp ⬝ᵥ vR β = -κp * ev (pF sd) t := by
      rw [hlp', toReal_mulVec, hLβ, ev_eq_dotProduct, pF, neg_dotProduct]; ring
    have hlmβ : lm ⬝ᵥ vR β = -κm * ev (qF sd) t := by
      rw [hlm', toReal_mulVec, hLβ, ev_eq_dotProduct, qF, neg_dotProduct]; ring
    have hne : lp ⬝ᵥ vR β ≠ 0 := by rw [hlpβ]; exact mul_ne_zero (neg_ne_zero.2 hκp) hpt
    apply hgen β hne
    rw [hlpβ, hlmβ]
    have hφ' : A / s ^ 2 * ev (qF sd) t - ev (pF sd) t = 0 := by
      rw [← hφ, phiU, ev_sub_fun, ev_smul_fun']
    simp only [A] at hφ'
    field_simp at hφ'
    linear_combination hφ'
  set ψ := (s : ℝ) • lp + (s : ℝ)⁻¹ • lm
  set u := A / (s : ℝ) ^ 2
  have hψv : ∀ v : Vec n, ev ψ v = ((s : ℝ) * κp) * ev (phiU sd u) (L *ᵥ v) := by
    intro v; rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
  have hφgen := phiU_generic' hskew0 hup0 hconn0 hwild0 sd hu hsgen
  have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
    intro a; rw [hψv]
    exact mul_ne_zero (mul_ne_zero hs0.ne' hκp) (hφgen _ (hroots a))
  -- the final step: certificates at the output
  have hfinish : ∀ (Γ : Fin n → Vec n) (π' : Equiv.Perm (Fin n)),
      IsUnitri (gramOf U Γ π') → (∀ a b, a < b → gramOf U Γ π' a b ≤ 0) →
      (∃ (ks' : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
        mutateSeq ks' B0 = relabel π0 (quiverOfGram (gramOf U Γ π'))) →
      (SignTest U lp ∨ SignTest U lm) → CertifyOK B σ π' Γ := by
    intro Γ π' hG1 hG2 ⟨ks', π0, hmut⟩ htest
    set G := gramOf U Γ π'
    have hconnQ : IsConnected (quiverOfGram G) := isConnected_of_mutateSeq_eq hconn0 hmut
    have hQskew := quiverOfGram_isSkew G
    have hQup := quiverOfGram_upper hG2
    have hcoxQ : reflProd (U + Uᵀ) simple * colMat (Γ ∘ π') =
        colMat (Γ ∘ π') * coxeter (quiverOfGram G) := by
      have := coxeter_conj_of_gram hUunit hG1 rfl
      rwa [coxeter, cartan_eq_companion_add hQskew hQup, companion_quiverOfGram hG1]
    have hdetP := det_isUnit_of_gram hUunit hG1 rfl
    have hcpQ : (coxeter (quiverOfGram G)).charpoly = (coxeter B0).charpoly := by
      rw [← charpoly_eq_of_conj hdetP hcoxQ, hcharp]
    have hpolyQ : coxPoly ℂ B0 = coxPoly ℂ (quiverOfGram G) :=
      coxPoly_eq_of_charpoly hcpQ.symm ℂ
    have hwildQ := isWild_of_coxPoly_eq hpolyQ hwild0
    obtain ⟨sdQ⟩ := spectralData_nonempty hQskew hQup hconnQ hwildQ
    have hρ : sd.ρ = sdQ.ρ := rho_eq_of_coxPoly_eq hpolyQ sd sdQ
    rcases htest with ⟨hne, g, hg, hst⟩ | ⟨hne, g, hg, hst⟩
    · exact certexists_plus σ π' rfl hG1 hG2 hconnQ hwildQ sdQ (lam := lp)
        (fun x => by rw [hlp x, hρ]) hne hg hst
    · exact certexists_minus σ π' rfl hG1 hG2 hconnQ hwildQ sdQ (lam := lm)
        (fun x => by rw [hlm x, hρ]) hne hg hst
  have hg1 : ∀ Γ : Fin n → Vec n, gramOf U Γ 1 = gram U Γ := fun Γ => by
    rw [gramOf, comp_one_perm, colMat_gram]
  have hob1 : ∀ Γ : Fin n → Vec n, (∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0) →
      ∀ a b, a < b → gramOf U Γ 1 a b ≤ 0 := fun Γ h a b hab => by
    rw [hg1, gram_apply]; exact h a b hab
  rcases lt_or_gt_of_ne hκp with hneg | hposκ
  · -- `η < 0`: run the adjacent descent for `-ψ` and negate
    have hψ' : ∀ v : Vec n, ev (-ψ) v = (-((s : ℝ) * κp)) * ev (phiU sd u) (L *ᵥ v) := by
      intro v; rw [ev_neg_fun, hψv]; ring
    have hη' : 0 < -((s : ℝ) * κp) := by nlinarith
    obtain ⟨hterm, hout⟩ := adj_descent_correct hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit
      hroots hgenL hη' hu hsgen hψ'
    have hht := heights_pos_of_transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη' hu hsgen hψ'
    have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
      funext a
      unfold normPos
      rw [ev_neg_fun]
      rcases lt_or_gt_of_ne (hψe a) with h | h
      · rw [if_pos h, if_neg (by linarith), neg_neg]
      · rw [if_neg (by linarith), if_pos (by linarith)]
    have hneg_reach : ∀ Γ, Relation.ReflTransGen (AStep U ψ) (fun a => normPos ψ (simple a)) Γ →
        Relation.ReflTransGen (AStep U (-ψ)) (fun a => normPos (-ψ) (simple a))
          (fun i => -Γ i) := by
      intro Γ hreach
      rw [← hΓ0]
      induction hreach with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (astep_neg hstep)
    refine ⟨fun chain h0 hchain => ?_, fun Γ hreach => ?_⟩
    · refine hterm (fun k i => -chain k i) ?_ (fun k => astep_neg (hchain k))
      rw [← hΓ0]; funext a; simp [h0]
    · have hreach' := hneg_reach Γ hreach
      refine ⟨fun i => ?_, fun hΓterm => ?_⟩
      · obtain ⟨Q, hQ⟩ := reach_dstep hreach'
        have := hht _ hQ (Q.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        rwa [ev_neg_neg] at this
      have hterm' : ∀ Γ', ¬ AStep U (-ψ) (fun i => -Γ i) Γ' := by
        intro Γ' h
        have := astep_neg h
        simp only [neg_neg] at this
        exact hΓterm _ this
      obtain ⟨hG1, hG2, -, -, ks', π0, hmut⟩ := hout _ hreach' hterm'
      rw [gram_neg] at hG1 hmut
      simp only [bil_negs] at hG2
      exact ⟨hG1, hG2, fun htest => hfinish Γ 1 (by rw [hg1]; exact hG1) (hob1 Γ hG2)
        ⟨ks', π0, by rw [hg1]; exact hmut⟩ htest⟩
  · have hη : 0 < (s : ℝ) * κp := mul_pos hs0 hposκ
    obtain ⟨hterm, hout⟩ := adj_descent_correct hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit
      hroots hgenL hη hu hsgen hψv
    have hht := heights_pos_of_transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hroots
      hgenL hη hu hsgen hψv
    refine ⟨hterm, fun Γ hreach => ⟨fun i => ?_, fun hΓterm => ?_⟩⟩
    · obtain ⟨Q, hQ⟩ := reach_dstep hreach
      have := hht _ hQ (Q.symm i)
      simpa using this
    · obtain ⟨hG1, hG2, -, -, ks', π0, hmut⟩ := hout Γ hreach hΓterm
      exact ⟨hG1, hG2, fun htest => hfinish Γ 1 (by rw [hg1]; exact hG1) (hob1 Γ hG2)
        ⟨ks', π0, by rw [hg1]; exact hmut⟩ htest⟩

end QuiverMutation.UserImpl
