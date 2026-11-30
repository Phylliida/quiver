import QuiverMutation.UserImpl.SearchHalt
import QuiverMutation.UserImpl.TermCorrect

/-!
# Soundness of the search rule (SEARCH-RULE-BLUEPRINT §1, S2)

**Theorem S** (`cand_of_obtuse`): if the run reaches an obtuse visited family `CT` with unitriangular Gram matrix and
positive heights, then `(1 − gram U CT, (colMat CT)⁻¹)` is a candidate compatible with every visited family (by
Route A's `visited_lift`, every visited vector is `colMat CT` applied to a dimension vector). So the search rule never
fires on such a run.

At the best class (the hypotheses of `TermCorrect.lean`) the program with the search rule, alone or together with all
structural rules, answers `True` and never `False`.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **Theorem S.** -/
theorem cand_of_obtuse {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {CT : Fin n → Vec n}
    (hvT : Visited U ψ CT) (hgT : IsUnitri (gram U CT)) (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0)
    (hposT : ∀ a, 0 < ev ψ (CT a)) :
    IsCand U ψ (1 - gram U CT) (colMat CT)⁻¹ ∧ ∀ C, Visited U ψ C → CandOK (colMat CT)⁻¹ C := by
  set P := colMat CT
  have hP : IsUnit P.det := isUnit_det_colMat hU hgT
  have hG : Pᵀ * U * P = gram U CT := colMat_gram U CT
  have hdiag : ∀ i, bil U (CT i) (CT i) = 1 := fun i => by have := hgT.diag i; rwa [gram_apply] at this
  have hlow : ∀ i j, j < i → bil U (CT i) (CT j) = 0 := fun i j h => by
    have := hgT.lower i j h; rwa [gram_apply] at this
  refine ⟨⟨fun i j => ?_, fun i j hji => ?_, isUnit_nonsing_inv_det P hP, ?_, fun i => ?_⟩, fun C hv k i => ?_⟩
  · rcases lt_trichotomy i j with h | rfl | h
    · have := hobT i j h
      simp only [Matrix.sub_apply, Matrix.one_apply, if_neg (ne_of_lt h), gram_apply]; linarith
    · simp [hdiag i]
    · simp [ne_of_gt h, hlow i j h]
  · rcases hji.lt_or_eq with h | rfl
    · simp [ne_of_gt h, hlow i j h]
    · simp [hdiag j]
  · rw [sub_sub_cancel, ← hG]
    have hPT : P⁻¹ᵀ * Pᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv P hP, transpose_one]
    calc P⁻¹ᵀ * (Pᵀ * U * P) * P⁻¹ = (P⁻¹ᵀ * Pᵀ) * U * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = U := by rw [hPT, mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv P hP, ← ev_eq_vecMul_colMat]; exact hposT i
  · obtain ⟨E, -, hE⟩ := QuiverMutation.ST.visited_lift ℚ hU hv hvT hgT hobT hposT
    have hPP : P⁻¹ * QuiverMutation.ST.colMat CT = 1 := nonsing_inv_mul P hP
    rw [hE k, mulVec_mulVec, hPP, one_mulVec]
    simp only [QuiverMutation.ST.Rep.dimv]
    positivity

/-- A run that returns `True` with positive heights at its visited families has a candidate that survives every
visited family. -/
theorem cand_of_true {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {mmax : ℕ}
    (hret : AdjReturns U ψ mmax true) (hpos : ∀ C, Visited U ψ C → ∀ i, 0 < ev ψ (C i)) :
    ∃ p₀ ∈ candSet U ψ, ∀ C, Visited U ψ C → CandOK p₀.2 C := by
  obtain ⟨CT, hvT, hgT, hobT⟩ := exists_final_of_true hU hret
  obtain ⟨h1, h2⟩ := cand_of_obtuse hU hvT hgT hobT (hpos CT hvT)
  exact ⟨(1 - gram U CT, (colMat CT)⁻¹), h1, h2⟩

/-! ### The best class -/

section Best

variable {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B)
  {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ) (hsel : SageSelected (companionAt B σ))

include hskew0 hup0 hconn0 hwild0 hks hσ hsel

/-- At the best class the loop with the search rule and an extra rule `R` that never fires at visited families
returns `True`, for every eigen choice. -/
theorem sRunsTo_sage_true {R : (Fin n → ℝ) → (Fin n → Vec n) → Prop}
    (hR : ∀ lp lm vp vm, EigenOK (companionAt B σ) lp lm vp vm → IsEchelon vp → IsEchelon vm →
      ∀ C, Visited (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) C →
        ¬ R (beaconOfR (companionAt B σ) (sageS n) vp vm) C)
    (lp lm : ℝ) (vp vm : Fin n → ℝ) (he : EigenOK (companionAt B σ) lp lm vp vm)
    (ep : IsEchelon vp) (em : IsEchelon vm) :
    SRunsTo (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) (adjWindow (sageS n) lp vp vm)
      (R (beaconOfR (companionAt B σ) (sageS n) vp vm)) true ∧
    ¬ SRunsTo (companionAt B σ) (beaconOfR (companionAt B σ) (sageS n) vp vm) (adjWindow (sageS n) lp vp vm)
      (R (beaconOfR (companionAt B σ) (sageS n) vp vm)) false := by
  obtain ⟨-, hheights, hret⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em
  have hU : IsUnitri (companionAt B σ) := companion_isUnitri _
  obtain ⟨p₀, hp₀, hok⟩ := cand_of_true hU hret hheights
  refine ⟨sRunsTo_of_noFire hp₀ hok (hR lp lm vp vm he ep em) hret, fun hf => ?_⟩
  have := adjReturns_of_sRunsTo_noFire hp₀ hok (hR lp lm vp vm he ep em) hf
  exact absurd (AdjRunsTo.unique this hret) (by decide)

/-- **The program with the search rule alone returns `True` at the best class.** -/
theorem adjSRunsWith_sage_true : AdjSRunsWith (companionAt B σ) (sageS n) (fun _ _ => False) true := by
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  have hsel' : SageSelected (companionAt B σ) := ⟨lp, lm, vp, vm, he, ep, em, htest⟩
  obtain ⟨hw, -, -⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em
  exact ⟨sageS_pos n, lp, lm, vp, vm, he, ep, em, eigenCheck_sage hskew0 hup0 hconn0 hwild0 hks hσ he, hw,
    (sRunsTo_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel' (R := fun _ _ => False)
      (fun _ _ _ _ _ _ _ _ _ => id) lp lm vp vm he ep em).1⟩

/-- **The program with the search rule alone never answers `False` at the best class.** -/
theorem adjSRunsWith_sage_not_false : ¬ AdjSRunsWith (companionAt B σ) (sageS n) (fun _ _ => False) false := by
  rintro ⟨-, lp, lm, vp, vm, he, ep, em, -, -, hr⟩
  exact (sRunsTo_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel (R := fun _ _ => False)
    (fun _ _ _ _ _ _ _ _ _ => id) lp lm vp vm he ep em).2 hr

/-- **The program with the search rule and all structural rules returns `True` at the best class.** -/
theorem adjSRunsWith_all_sage_true : AdjSRunsWith (companionAt B σ) (sageS n) (AllRules (companionAt B σ)) true := by
  obtain ⟨lp, lm, vp, vm, he, ep, em, htest⟩ := hsel
  have hsel' : SageSelected (companionAt B σ) := ⟨lp, lm, vp, vm, he, ep, em, htest⟩
  obtain ⟨hw, -, -⟩ := adj_sage_run hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em
  exact ⟨sageS_pos n, lp, lm, vp, vm, he, ep, em, eigenCheck_sage hskew0 hup0 hconn0 hwild0 hks hσ he, hw,
    (sRunsTo_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel'
      (fun lp lm vp vm he ep em => allRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel' lp lm vp vm he ep em)
      lp lm vp vm he ep em).1⟩

/-- **The program with the search rule and all structural rules never answers `False` at the best class.** -/
theorem adjSRunsWith_all_sage_not_false :
    ¬ AdjSRunsWith (companionAt B σ) (sageS n) (AllRules (companionAt B σ)) false := by
  rintro ⟨-, lp, lm, vp, vm, he, ep, em, -, -, hr⟩
  exact (sRunsTo_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel
    (fun lp lm vp vm he ep em => allRules_sage_noFire hskew0 hup0 hconn0 hwild0 hks hσ hsel lp lm vp vm he ep em)
    lp lm vp vm he ep em).2 hr

end Best

section BestEnd

variable {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B)
  {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ) (hsel : SageSelected (companionAt B σ))

include hskew0 hup0 hconn0 hwild0 hks hσ hsel

/-- **End to end at the best class** (search rule alone): the input is mutation-acyclic, and the program halts with
`True` and never answers `False`. -/
theorem adjS_correct_best :
    MutationAcyclic ((companionAt B σ)ᵀ - companionAt B σ) ∧
      AdjSRunsWith (companionAt B σ) (sageS n) (fun _ _ => False) true ∧
      ¬ AdjSRunsWith (companionAt B σ) (sageS n) (fun _ _ => False) false :=
  ⟨adjSRunsWith_yes (companion_isUnitri _) (adjSRunsWith_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel),
    adjSRunsWith_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel,
    adjSRunsWith_sage_not_false hskew0 hup0 hconn0 hwild0 hks hσ hsel⟩

end BestEnd

end QuiverMutation.UserImpl
