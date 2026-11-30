import QuiverMutation.UserImpl.AdjYes

/-!
# Lemma 6.1(a): an obtuse state makes bounded-height real roots finite

`docs/adjacent-descent/TERMINATION-PROOF.md` §6. Let `U` be upper unitriangular, `S = U + Uᵀ`, and `ψ` any real
functional. `PsiFinite S ψ`: `ψ(β) ≠ 0` for every real root `β` of `S` (`W_S · {e_i}`), and for every `H` the set
`R_H = {β real root : |ψ(β)| ≤ H}` is finite.

* `psiFinite_of_obtuse`: if a family `γ` reachable by moves has, in some order, an upper unitriangular obtuse
  Gram matrix and positive heights, then `PsiFinite S ψ`. As in `theoremA`: the reflections in `γ` generate `W_S`
  (`Reachable.moveInv`), so every real root `β` of `S` has coordinates `P⁻¹β` (in the basis `γ`) forming a real
  root of the generalized Cartan matrix `G + Gᵀ`, hence of one sign by Kac (`realRoot_nonneg_or_nonpos`); then
  `|ψ(β)| ≥ min_a ψ(γ_a) · ‖P⁻¹β‖₁`.
* `psiFinite_of_astep_obtuse`: the same for a state reached from the normalized simple family by steps of the
  adjacent descent (`AStep`), obtuse in its own order; `isRealRoot_of_astep`: the vectors of such states are real
  roots.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **The conclusion of Lemma 6.1(a)**: `ψ` vanishes on no real root of `S`, and each `R_H` is finite. -/
def PsiFinite (S : Mat n) (ψ : Fin n → ℝ) : Prop :=
  (∀ β, IsRealRoot S β → ev ψ β ≠ 0) ∧ ∀ H : ℝ, {β | IsRealRoot S β ∧ |ev ψ β| ≤ H}.Finite

lemma colMat_mulVec_eq_sum (Γ : Fin n → Vec n) (w : Vec n) : colMat Γ *ᵥ w = ∑ a, w a • Γ a := by
  ext i
  simp only [colMat, mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma ev_sum_smul (ψ : Fin n → ℝ) (Γ : Fin n → Vec n) (w : Vec n) :
    ev ψ (∑ a, w a • Γ a) = ∑ a, (w a : ℝ) * ev ψ (Γ a) := by
  simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Lemma 6.1(a).** A reachable family which, in the order `π`, has an upper unitriangular obtuse Gram matrix
and positive heights makes `ψ` nonvanishing on real roots and every `R_H` finite. -/
theorem psiFinite_of_obtuse {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n}
    (hγ : Reachable (U + Uᵀ) γ) (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri (gram U (γ ∘ π))) (hG2 : ∀ a b, a < b → gram U (γ ∘ π) a b ≤ 0)
    {ψ : Fin n → ℝ} (hpos : ∀ a, 0 < ev ψ (γ a)) : PsiFinite (U + Uᵀ) ψ := by
  classical
  set S := U + Uᵀ with hSdef
  have hS : IsCartanLike S := isCartanLike_symm_of_unitri hU
  set P := colMat (γ ∘ π) with hPdef
  set G := Pᵀ * U * P with hGdef
  have hGg : G = gram U (γ ∘ π) := colMat_gram U (γ ∘ π)
  rw [← hGg] at hG1 hG2
  set B0 := quiverOfGram G
  have hB0skew : IsSkew B0 := quiverOfGram_isSkew G
  have hB0up : UpperLabelled B0 := quiverOfGram_upper hG2
  have hcompB0 : companion B0 = G := companion_quiverOfGram hG1
  have hS0 : cartan B0 = G + Gᵀ := by rw [cartan_eq_companion_add hB0skew hB0up, hcompB0]
  have hiso : Pᵀ * S * P = cartan B0 := by
    rw [hS0]; simp only [S, Matrix.mul_add, Matrix.add_mul, G, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    have h2 : U.det = 1 := det_eq_one_of_unitri hU
    simp only [G, det_mul, det_transpose, h2, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pinv := P⁻¹
  have hPP : P * Pinv = 1 := mul_nonsing_inv P hdetP
  have hPinvP : Pinv * P = 1 := nonsing_inv_mul P hdetP
  have hPe : ∀ a, P *ᵥ simple a = γ (π a) := fun a => colMat_mulVec_simple _ a
  -- real roots of `S` become real roots of the Gram form (as in `theoremA`)
  have hinv := hγ.moveInv hS
  have htransW : ∀ N, IsWgen S γ N → IsW (cartan B0) (Pinv * N * P) := by
    intro N hN
    refine hN.induction_mem (P := fun N => IsW (cartan B0) (Pinv * N * P)) ?_ ?_ ?_
    · show IsW (cartan B0) (Pinv * 1 * P); rw [Matrix.mul_one, hPinvP]; exact .one
    · intro X Y hX hY
      simp only at hX hY ⊢
      have : Pinv * (X * Y) * P = (Pinv * X * P) * (Pinv * Y * P) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P Pinv, hPP, Matrix.one_mul]
      rw [this]; exact hX.comp hY
    · intro l
      show IsW (cartan B0) (Pinv * reflMat S (γ l) * P)
      have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
      rw [hl, reflMat_transport hiso hPP]
      exact isW_simple _
  have hroot_transport : ∀ v, IsRealRoot S v → IsRealRoot (cartan B0) (Pinv *ᵥ v) := by
    intro v hv
    obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
    obtain ⟨M', l, ε, hM', hε, hk⟩ := hinv.simple_eq i
    have hN : IsWgen S γ (M * M') := (hγ.isWgen_iff hS).2 (hM.comp (hinv.gen_isW M' hM'))
    have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
    have : Pinv *ᵥ (M *ᵥ simple i) =
        ε • ((Pinv * (M * M') * P) *ᵥ simple (π.symm l)) := by
      rw [hk, hl, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [this]
    exact smul_pm_isRealRoot (isCartanLike_cartan hB0skew) hε ((htransW _ hN).isRealRoot (.simple _))
  -- the minimal height
  obtain ⟨h0, hh0, hmin⟩ : ∃ h0 : ℝ, 0 < h0 ∧ ∀ a, h0 ≤ ev ψ (γ (π a)) := by
    rcases isEmpty_or_nonempty (Fin n) with hE | hNE
    · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
    · obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ (fun a => ev ψ (γ (π a)))
        Finset.univ_nonempty
      exact ⟨_, hpos _, fun a => ha0 a (Finset.mem_univ a)⟩
  -- the key estimate `|ψ(β)| ≥ h₀ ‖P⁻¹ β‖₁`
  have key : ∀ β, IsRealRoot S β → h0 * ∑ a, |((Pinv *ᵥ β) a : ℝ)| ≤ |ev ψ β| ∧ Pinv *ᵥ β ≠ 0 := by
    intro β hβ
    set w := Pinv *ᵥ β with hw
    have hβw : β = P *ᵥ w := by rw [hw, mulVec_mulVec, hPP, one_mulVec]
    have hev : ev ψ β = ∑ a, (w a : ℝ) * ev ψ (γ (π a)) := by
      rw [hβw, colMat_mulVec_eq_sum, ev_sum_smul]; rfl
    have hw0 : w ≠ 0 := by
      intro h
      have := hβ.bil_self hS
      rw [hβw, h, mulVec_zero] at this
      simp [bil] at this
    refine ⟨?_, hw0⟩
    rcases realRoot_nonneg_or_nonpos B0 hB0skew (hroot_transport β hβ) with hn | hn
    · have : h0 * ∑ a, |(w a : ℝ)| ≤ ev ψ β := by
        rw [hev, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hwa : (0 : ℝ) ≤ w a := by exact_mod_cast hn a
        rw [abs_of_nonneg hwa]; nlinarith [hmin a]
      exact this.trans (le_abs_self _)
    · have : h0 * ∑ a, |(w a : ℝ)| ≤ -ev ψ β := by
        rw [hev, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hwa : (w a : ℝ) ≤ 0 := by exact_mod_cast hn a
        rw [abs_of_nonpos hwa]; nlinarith [hmin a]
      exact this.trans (neg_le_abs _)
  have hsum1 : ∀ w : Vec n, w ≠ 0 → (1 : ℝ) ≤ ∑ a, |(w a : ℝ)| := by
    intro w hw
    obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    have h1 : (1 : ℝ) ≤ |(w a : ℝ)| := by
      have : (1 : ℤ) ≤ |w a| := Int.one_le_abs ha
      rw [← Int.cast_abs]; exact_mod_cast this
    exact h1.trans (Finset.single_le_sum (f := fun a => |(w a : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a))
  refine ⟨fun β hβ h0' => ?_, fun H => ?_⟩
  · obtain ⟨h1, h2⟩ := key β hβ
    have := hsum1 _ h2
    rw [h0', abs_zero] at h1
    nlinarith
  · set N : ℕ := ⌈H / h0⌉₊
    have hfin : {w : Vec n | ∀ a, |w a| ≤ N}.Finite := by
      have : {w : Vec n | ∀ a, |w a| ≤ N} = Set.pi Set.univ (fun _ => Set.Icc (-(N : ℤ)) N) := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
      rw [this]; exact Set.Finite.pi (fun _ => Set.finite_Icc _ _)
    refine (hfin.image (fun w => P *ᵥ w)).subset ?_
    rintro β ⟨hβ, hH⟩
    refine ⟨Pinv *ᵥ β, fun a => ?_, by simp only; rw [mulVec_mulVec, hPP, one_mulVec]⟩
    obtain ⟨h1, -⟩ := key β hβ
    have ha : |((Pinv *ᵥ β) a : ℝ)| ≤ ∑ b, |((Pinv *ᵥ β) b : ℝ)| :=
      Finset.single_le_sum (f := fun b => |((Pinv *ᵥ β) b : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 : |((Pinv *ᵥ β) a : ℝ)| ≤ H / h0 := by rw [le_div_iff₀ hh0]; nlinarith
    have h3 : H / h0 ≤ N := Nat.le_ceil _
    have h4 : |((Pinv *ᵥ β) a : ℝ)| ≤ (N : ℝ) := h2.trans h3
    rw [← Int.cast_abs] at h4
    exact_mod_cast h4

/-- The reindexed state of an `AStep` run is reachable by moves. -/
lemma reachable_of_astep {U : Mat n} (hU : IsUnitri U) (hn : 2 ≤ n) {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (AStep U ψ) (initFamily ψ) C) :
    ∃ Q : Equiv.Perm (Fin n), Reachable (U + Uᵀ) (C ∘ Q) := by
  obtain ⟨Q, hQ⟩ := reach_dstep hreach
  have hS := isCartanLike_symm_of_unitri hU
  exact ⟨Q, reachable_of_chain hS hQ (reachable_initFamily hS hn ψ)⟩

/-- The vectors of a state of an `AStep` run are real roots of `U + Uᵀ`. -/
lemma isRealRoot_of_astep {U : Mat n} (hU : IsUnitri U) (hn : 2 ≤ n) {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (AStep U ψ) (initFamily ψ) C) (i : Fin n) :
    IsRealRoot (U + Uᵀ) (C i) := by
  obtain ⟨Q, hQ⟩ := reachable_of_astep hU hn hreach
  have := (hQ.moveInv (isCartanLike_symm_of_unitri hU)).root (Q.symm i)
  simpa using this

/-- **Lemma 6.1(a) for the adjacent descent**: a state reached by `AStep`s from the normalized simple family,
obtuse in its own order and with positive heights, gives `PsiFinite (U + Uᵀ) ψ`. -/
theorem psiFinite_of_astep_obtuse {U : Mat n} (hU : IsUnitri U) (hn : 2 ≤ n) {ψ : Fin n → ℝ}
    {C : Fin n → Vec n} (hreach : Relation.ReflTransGen (AStep U ψ) (initFamily ψ) C)
    (hgram : IsUnitri (gram U C)) (hob : ∀ a b, a < b → bil U (C a) (C b) ≤ 0)
    (hpos : ∀ a, 0 < ev ψ (C a)) : PsiFinite (U + Uᵀ) ψ := by
  obtain ⟨Q, hQ⟩ := reachable_of_astep hU hn hreach
  have hCQ : (C ∘ ⇑Q) ∘ ⇑Q.symm = C := by funext a; simp
  exact psiFinite_of_obtuse hU hQ Q.symm (by rw [hCQ]; exact hgram)
    (by rw [hCQ]; intro a b hab; rw [gram_apply]; exact hob a b hab) (fun a => hpos (Q a))

end QuiverMutation.UserImpl
