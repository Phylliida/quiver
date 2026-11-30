import QuiverMutation.UserImpl.ZEmptyGerm
import QuiverMutation.UserImpl.AdjNo

/-!
# Frames, automorphisms and the pencil (WP7, Theorem C⁺ steps 1, 6)

* `frame_aut`: two families with the same unitriangular Gram matrix differ by an automorphism of `χ`.
* `covec_eq_of_basis`: two covectors that agree on a basis are equal.
* `adjResult_update`: the new family of a move is the old family reordered, with one vector replaced.
* `pen_aut` (Lemma P on the pencil): an automorphism maps `pen v₊ v₋' σ` to `pen v₊ v₋' (σ κ)`.
* `pen_inj`: `σ ↦ pen v₊ v₋' σ` is injective on `σ ≠ 0` (since `λ₊ ≠ λ₋`).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### Gram matrices, heights and automorphisms -/

lemma gram_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) : gram U (act M C) = gram U C := by
  ext a b; simp only [gram_apply, act_apply, bil_aut hM]

lemma totalHeight_act (ψ : Fin n → ℝ) (M : Mat n) (C : Fin n → Vec n) :
    totalHeight ψ (act M C) = totalHeight (precomp ψ M) C := by
  simp only [totalHeight, act_apply, ev_precomp]

lemma isUnit_det_colMat {U : Mat n} (hU : IsUnitri U) {C : Fin n → Vec n} (hC : IsUnitri (gram U C)) :
    IsUnit (colMat C).det :=
  isUnit_det_of_gram hU (π := 1) (by
    have e : C ∘ ⇑(1 : Equiv.Perm (Fin n)) = C := rfl
    rw [e, colMat_gram]; exact hC)

/-- **Same Gram matrix ⇒ an automorphism.** -/
theorem frame_aut {U : Mat n} (hU : IsUnitri U) {C C' : Fin n → Vec n} (hC : IsUnitri (gram U C))
    (h : gram U C' = gram U C) : ∃ M, IsAut U M ∧ C' = act M C := by
  set P := colMat C
  set P' := colMat C'
  have hP : IsUnit P.det := isUnit_det_colMat hU hC
  refine ⟨P' * P⁻¹, ?_, ?_⟩
  · have hg : P'ᵀ * U * P' = Pᵀ * U * P := by rw [colMat_gram, colMat_gram, h]
    have hPT : P⁻¹ᵀ * Pᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv P hP, transpose_one]
    unfold IsAut
    calc (P' * P⁻¹)ᵀ * U * (P' * P⁻¹) = P⁻¹ᵀ * (P'ᵀ * U * P') * P⁻¹ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (P⁻¹ᵀ * Pᵀ) * U * (P * P⁻¹) := by rw [hg]; simp only [Matrix.mul_assoc]
      _ = U := by rw [hPT, mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_one]
  · funext a
    rw [act_apply, ← colMat_mulVec_simple C a, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul P hP,
      Matrix.mul_one, colMat_mulVec_simple]

lemma ev_eq_vecMul_colMat (φ : Fin n → ℝ) (C : Fin n → Vec n) (i : Fin n) :
    ev φ (C i) = (φ ᵥ* toReal (colMat C)) i := by
  simp only [ev, vecMul, dotProduct, toReal, colMat, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom]

/-- **Covectors agreeing on a basis are equal.** -/
theorem covec_eq_of_basis {C : Fin n → Vec n} (hC : IsUnit (colMat C).det) {φ φ' : Fin n → ℝ}
    (h : ∀ i, ev φ (C i) = ev φ' (C i)) : φ = φ' := by
  set P := toReal (colMat C)
  have hdet : IsUnit P.det := by
    rw [det_toReal']
    rcases Int.isUnit_iff.1 hC with h1 | h1 <;> rw [h1] <;> simp
  have hv : φ ᵥ* P = φ' ᵥ* P := by
    funext i; rw [← ev_eq_vecMul_colMat, ← ev_eq_vecMul_colMat, h]
  calc φ = φ ᵥ* (P * P⁻¹) := by rw [mul_nonsing_inv P hdet, vecMul_one]
    _ = φ' ᵥ* (P * P⁻¹) := by rw [← vecMul_vecMul, hv, vecMul_vecMul]
    _ = φ' := by rw [mul_nonsing_inv P hdet, vecMul_one]

/-! ### The shape of a move -/

/-- **A move reorders the family and replaces the mover.** -/
theorem adjResult_update {U : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} {m : Fin n × Fin n × Bool}
    (hw : WiggleAdj (adjRel U C) m.1 m.2.1) :
    ∃ (ρ : Equiv.Perm (Fin n)) (k k' : Fin n), k ≠ k' ∧ ρ k = movedOf m ∧ ρ k' = pivotOf m ∧
      adjResult U ψ C m = Function.update (C ∘ ρ) k (normalize ψ (hurVec U C m)) := by
  obtain ⟨a, b, d⟩ := m
  dsimp only at hw ⊢
  obtain ⟨π, hp, hπ, hpa, hpb, -⟩ := wigOrd_perm hw
  set p : Fin n := ⟨wigPos U C a b, by omega⟩
  set p' : Fin n := ⟨wigPos U C a b + 1, hp⟩
  have hpp : p ≠ p' := fun h => by simp [p, p', Fin.ext_iff] at h
  set ρ : Equiv.Perm (Fin n) := (Equiv.swap p p').trans π
  have hρ : (C ∘ π) ∘ Equiv.swap p p' = C ∘ ρ := by funext x; simp [ρ]
  cases d with
  | true =>
    refine ⟨ρ, p, p', hpp, ?_, ?_, ?_⟩
    · simp [ρ, movedOf, hpb, p']
    · simp [ρ, pivotOf, hpa, p]
    · rw [adjResult_true hπ hp hpa, hρ]; rfl
  | false =>
    refine ⟨ρ, p', p, hpp.symm, ?_, ?_, ?_⟩
    · simp [ρ, movedOf, hpa, p]
    · simp [ρ, pivotOf, hpb, p']
    · rw [adjResult_false hπ hp hpb, hρ]; rfl

lemma totalHeight_update_perm (θ : Fin n → ℝ) (C : Fin n → Vec n) (ρ : Equiv.Perm (Fin n)) (k : Fin n)
    (y : Vec n) :
    totalHeight θ (Function.update (C ∘ ρ) k y) = totalHeight θ C - ev θ (C (ρ k)) + ev θ y := by
  set F : Fin n → ℝ := fun x => ev θ (C (ρ x)) with hF
  have h1 : ∀ x, ev θ (Function.update (C ∘ ρ) k y x) = Function.update F k (ev θ y) x := fun x =>
    Function.apply_update (fun _ w => ev θ w) _ k y x
  have h2 : ∑ x, F x = totalHeight θ C := by
    simp only [hF, totalHeight]
    exact Equiv.sum_comp ρ (fun x => ev θ (C x))
  have h3 := Finset.sum_update_of_mem (Finset.mem_univ k) F (ev θ y)
  have h4 := Finset.sum_eq_sum_diff_singleton_add (Finset.mem_univ k) F
  unfold totalHeight at h2 ⊢
  simp only [h1]
  rw [h3]
  have h5 : F k = ev θ (C (ρ k)) := rfl
  linarith

lemma hts_update_perm (θ : Fin n → ℝ) (C : Fin n → Vec n) (ρ : Equiv.Perm (Fin n)) (k : Fin n)
    (y : Vec n) (h : ev θ y = ev θ (C (ρ k))) :
    (fun i => ev θ (Function.update (C ∘ ρ) k y i)) = (fun i => ev θ (C i)) ∘ ρ := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [h]
  · simp [Function.update_of_ne hi]

/-! ### The pencil under automorphisms -/

/-- The signed `v₋` of `beaconOf`. -/
noncomputable def vmS (U : Mat n) (vp vm : Fin n → ℝ) : Fin n → ℝ :=
  if signForm U (vp + vm) < 0 then -vm else vm

lemma beaconOf_eq_pen (U : Mat n) (s : ℚ) (vp vm : Fin n → ℝ) :
    beaconOf U s vp vm = pen vp (vmS U vp vm) (s : ℝ) := by
  rw [beaconOf, pen, vmS, one_div]

lemma beaconOfR_eq_pen (U : Mat n) (s : ℝ) (vp vm : Fin n → ℝ) :
    beaconOfR U s vp vm = pen vp (vmS U vp vm) s := by
  rw [beaconOfR, pen, vmS, one_div]

lemma vmS_cases (U : Mat n) (vp vm : Fin n → ℝ) : vmS U vp vm = vm ∨ vmS U vp vm = -vm := by
  unfold vmS; split_ifs <;> simp

/-- **Lemma P on the pencil.** -/
theorem pen_aut {U M : Mat n} (hU : IsUnitri U) (hM : IsAut U M) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm)
    (hsp : ∀ w, w ᵥ* coxR U = lp • w → ∃ a : ℝ, w = a • vp)
    (hsm : ∀ w, w ᵥ* coxR U = lm • w → ∃ a : ℝ, w = a • vm)
    (hlp : lp ^ 2 ≠ 1) (hlm : lm ^ 2 ≠ 1) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ σ, precomp (pen vp (vmS U vp vm) σ) M = pen vp (vmS U vp vm) (σ * κ) := by
  obtain ⟨κ, hκ0, hp, hm⟩ := lemmaP hU hM he hsp hsm hlp hlm
  have hm' : vmS U vp vm ᵥ* toReal M = κ⁻¹ • vmS U vp vm := by
    rcases vmS_cases U vp vm with h | h <;> rw [h]
    · exact hm
    · rw [neg_vecMul, hm, smul_neg]
  refine ⟨κ, hκ0, fun σ => ?_⟩
  rw [precomp_eq_vecMul, pen, pen, add_vecMul, smul_vecMul, smul_vecMul, hp, hm', smul_smul, smul_smul,
    mul_inv]

lemma lp_ne_lm {U : Mat n} {lp lm : ℝ} {vp vm : Fin n → ℝ} (he : EigenOK U lp lm vp vm) : lp ≠ lm := by
  obtain ⟨-, -, -, -, ⟨μ, hμ, hμne⟩, hdom, hmin, -, -⟩ := he
  intro h
  have h1 := hdom μ hμ hμne
  have h2 := hmin μ hμ
  rw [← h] at h2
  linarith

/-- **The pencil is injective** on `σ ≠ 0`. -/
theorem pen_inj {U : Mat n} {lp lm : ℝ} {vp vm : Fin n → ℝ} (he : EigenOK U lp lm vp vm) {σ τ : ℝ}
    (h : pen vp (vmS U vp vm) σ = pen vp (vmS U vp vm) τ) : σ = τ := by
  have hne := lp_ne_lm he
  obtain ⟨hvp0, hvp, -, hvm, -⟩ := he
  set Cq := (coxQ U).map (Rat.cast : ℚ → ℝ)
  set w := vmS U vp vm
  have hw : w ᵥ* Cq = lm • w := by
    rcases vmS_cases U vp vm with h' | h' <;> simp only [w, h']
    · exact hvm
    · rw [neg_vecMul, hvm, smul_neg]
  have hd : (σ - τ) • vp + (σ⁻¹ - τ⁻¹) • w = 0 := by
    have := sub_eq_zero.2 h
    rw [← this, pen, pen]; module
  have hd' : (σ - τ) • (lp • vp) + (σ⁻¹ - τ⁻¹) • (lm • w) = 0 := by
    have := congrArg (· ᵥ* Cq) hd
    simpa only [add_vecMul, smul_vecMul, hvp, hw, zero_vecMul] using this
  have hpt : ∀ i, ((σ - τ) * (lp - lm)) * vp i = 0 := by
    intro i
    have e1 := congrFun hd i
    have e2 := congrFun hd' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
    linear_combination e2 - lm * e1
  obtain ⟨i, hi⟩ : ∃ i, vp i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hvp0 (funext hcon)
  have := hpt i
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd (by linarith) hne
  · exact absurd h1 hi

end QuiverMutation.UserImpl
