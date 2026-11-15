import QuiverMutation.Descent
import QuiverMutation.Transport

/-!
# Proposition `descent`: the descent at a seed order

Let `L` be the transport map of a seed order (`Lᵀ U₀ L = U`, columns are real roots generating `W`),
and let the algorithm's functional be `ψ = η (φ_u ∘ L)` with `η > 0` and `u ∉ u(T)` (Lemma
`transport`). Then every run of `Descent(U, ψ)` from the sign-normalized standard basis terminates,
and every terminal basis `Γ` has, in a suitable order, an upper unitriangular Euler Gram matrix
with nonpositive off-diagonal entries, whose quiver `Q_Γ` is mutation equivalent to `Q₀`: `LΓ` is
the simple system of the slice chamber of `φ_u` (Corollary `slicechamber`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A descent step from `L ∘ Γ` on the side of `B⁰` lifts to a descent step from `Γ`. -/
lemma dstep_lift {S S0 L : Mat n} (hL : Lᵀ * S0 * L = S) {φ0 ψ : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hψ : ∀ v, ev ψ v = c * ev φ0 (L *ᵥ v)) {Γ : Fin n → Vec n} {Γ'' : Fin n → Vec n}
    (h : DStep S0 φ0 (fun i => L *ᵥ Γ i) Γ'') : ∃ Γ', DStep S ψ Γ Γ' := by
  have hbil : ∀ x y, bil S x y = bil S0 (L *ᵥ x) (L *ᵥ y) := by
    intro x y; rw [bil_mulVec_mulVec, hL]
  cases h with
  | step i j hij hα hdec =>
    refine ⟨_, .step Γ i j hij (by rw [hbil]; exact hα) ?_⟩
    rw [hψ, hψ, hbil]
    have h1 : |c * ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * (c * ev φ0 (L *ᵥ Γ j))| =
        c * |ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j)| := by
      rw [show c * |ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j)| =
          |c * (ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j))| by
        rw [abs_mul, abs_of_pos hc]]
      congr 1; ring
    rw [h1]
    exact mul_lt_mul_of_pos_left hdec hc

/-- From "every `w e_i` is some `w' e_j`" to a permutation. -/
lemma exists_perm_of_simple {B : Mat n} (hB : IsSkew B) {w w' : Mat n} (hw : IsW (cartan B) w)
    (h : ∀ i, ∃ j, w *ᵥ simple i = w' *ᵥ simple j) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, w *ᵥ simple i = w' *ᵥ simple (τ i) := by
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j hij
    have := (hf i).trans ((congrArg (fun k => w' *ᵥ simple k) hij).trans (hf j).symm)
    obtain ⟨N, -, hNw, -⟩ := hw.exists_inv (isCartanLike_cartan hB)
    have := congrArg (N *ᵥ ·) this
    simp only [mulVec_mulVec, hNw, one_mulVec] at this
    by_contra hne
    have := congrFun this i
    simp [simple, Pi.single_apply, hne] at this
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, hf⟩

namespace DerivedModel

variable {B : Mat n} (D : DerivedModel B)

/-- The start of the descent satisfies the invariant on the side of `B⁰`. -/
theorem descent_start_inv [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, D.uT sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    DInv B (phiU sd u) (fun a => L *ᵥ normPos ψ (simple a)) := by
  have hS := isCartanLike_cartan hskew
  have hφgen := D.phiU_generic hskew hup hconn hwild sd hu i0 hugen
  set Γ0 : Fin n → Vec n := fun a => normPos ψ (simple a)
  -- `L ∘ Γ₀ = (normalized columns of L)`
  have hLnorm : ∀ v, L *ᵥ normPos ψ v = normPos (phiU sd u) (L *ᵥ v) := by
    intro v; unfold normPos
    have : ev ψ v < 0 ↔ ev (phiU sd u) (L *ᵥ v) < 0 := by
      rw [hψ]; constructor
      · intro h'; by_contra h''; push Not at h''; nlinarith
      · intro h'; nlinarith
    by_cases h1 : ev (phiU sd u) (L *ᵥ v) < 0
    · rw [if_pos (this.2 h1), if_pos h1, mulVec_neg]
    · rw [if_neg (fun h2 => h1 (this.1 h2)), if_neg h1]
  show DInv B (phiU sd u) (fun a => L *ᵥ Γ0 a)
  refine ⟨fun a => ?_, ?_, fun k => ?_⟩
  · simp only [Γ0, hLnorm]
    obtain ⟨ε, hε, he⟩ := normPos_eq (phiU sd u) (L *ᵥ simple a)
    refine ⟨by rw [he]; exact smul_pm_isRealRoot hS hε (hroots a), ?_⟩
    rw [ev_normPos]; exact abs_pos.2 (hφgen _ (hroots a))
  · have hdetL : IsUnit L.det := by
      have h1 : U.det = 1 := det_eq_one_of_unitri hU
      rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
        mul_one] at h1
      exact IsUnit.of_mul_eq_one _ h1
    have hcol : colMat (fun a => L *ᵥ Γ0 a) = L * colMat Γ0 := by
      ext r c; simp [colMat, mulVec, dotProduct, mul_apply]
    have hdiag : colMat Γ0 = diagonal fun a => (if ev ψ (simple a) < 0 then -1 else 1 : ℤ) := by
      ext r c
      by_cases h : r = c
      · subst h; simp only [colMat, Γ0, normPos, diagonal_apply_eq, Matrix.of_apply]
        split_ifs <;> simp [simple]
      · rw [diagonal_apply_ne _ h]
        simp only [colMat, Γ0, normPos, Matrix.of_apply]
        split_ifs <;> simp [simple, Pi.single_apply, h]
    rw [hcol, det_mul, hdiag, det_diagonal]
    refine hdetL.mul (isUnit_iff_exists_inv.2 ⟨∏ a, (if ev ψ (simple a) < 0 then -1 else 1 : ℤ), ?_⟩)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => by split_ifs <;> norm_num
  · refine (hgen k).induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun a => ?_
    have : reflMat (cartan B) (L *ᵥ simple a) = reflMat (cartan B) (L *ᵥ Γ0 a) := by
      simp only [Γ0, hLnorm]
      obtain ⟨ε, hε, he⟩ := normPos_eq (phiU sd u) (L *ᵥ simple a)
      rw [he]; rcases hε with rfl | rfl
      · rw [one_smul]
      · rw [neg_one_smul, reflMat_neg]
    rw [this]; exact IsWgen.gen a

/-- **Proposition `descent`.** -/
theorem prop_descent [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, D.uT sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    (∀ chain : ℕ → (Fin n → Vec n), chain 0 = (fun a => normPos ψ (simple a)) →
        ¬ ∀ k, DStep (U + Uᵀ) ψ (chain k) (chain (k + 1))) ∧
    ∀ Γ, Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ →
      (∀ Γ', ¬ DStep (U + Uᵀ) ψ Γ Γ') →
      ∃ π : Equiv.Perm (Fin n),
        IsUnitri ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) ∧
        (∀ a b, a < b → ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) a b ≤ 0) ∧
        ∃ (ks : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
          mutateSeq ks B = relabel π0 (quiverOfGram ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π))) := by
  have hS := isCartanLike_cartan hskew
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := D.phiU_generic hskew hup hconn hwild sd hu i0 hugen
  have hφfin := D.invSet_phiU_finite hskew hup hconn hwild sd hu i0
  set Γ0 : Fin n → Vec n := fun a => normPos ψ (simple a)
  have hinv0 : DInv B (phiU sd u) (fun a => L *ᵥ Γ0 a) :=
    D.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hterm => ?_⟩
  · -- termination
    exact descent_terminates hskew hφgen hφfin (fun k i => L *ᵥ chain k i)
      (by show DInv B (phiU sd u) (fun i => L *ᵥ chain 0 i); rw [h0]; exact hinv0)
      (fun k => dstep_transport hiso hη hψ (hchain k))
  · -- the image of a reachable state satisfies the invariant
    have hreachInv : ∀ Γ1, Relation.ReflTransGen (DStep (U + Uᵀ) ψ) Γ0 Γ1 →
        DInv B (phiU sd u) (fun a => L *ᵥ Γ1 a) := by
      intro Γ1 h1
      induction h1 with
      | refl => exact hinv0
      | tail _ hstep ih => exact (dstep_transport hiso hη hψ hstep).inv hskew hφgen ih
    have hinvΓ := hreachInv Γ hreach
    have htermB : ∀ Γ'', ¬ DStep (cartan B) (phiU sd u) (fun a => L *ᵥ Γ a) Γ'' := by
      intro Γ'' h
      obtain ⟨Γ', h'⟩ := dstep_lift hiso hη hψ h
      exact hterm Γ' h'
    obtain ⟨w, π, hw, hP, hπ⟩ := descent_terminal hskew hφgen hφfin hinvΓ htermB
    obtain ⟨k, -, -, w', σ', hw', hP', hG1, hG2, hmut⟩ :=
      D.slicechamber hskew hup hconn hwild sd hu i0 hugen
    obtain ⟨τ, hτ⟩ := exists_perm_of_simple hskew hw
      (simple_system_unique hskew hw hw' (hP.symm.trans hP'))
    -- `L Γ_{π⁻¹ (τ⁻¹ (σ' a))} = w' e_{σ' a}`
    set π' : Equiv.Perm (Fin n) := σ'.trans (τ.symm.trans π.symm)
    have hLΓ : ∀ a, L *ᵥ Γ (π' a) = w' *ᵥ simple (σ' a) := by
      intro a
      have := hπ (π' a)
      simp only [π', Equiv.trans_apply, Equiv.apply_symm_apply] at this ⊢
      rw [this, hτ, Equiv.apply_symm_apply]
    have hGram : (colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π') =
        (colMat fun a => w' *ᵥ simple (σ' a))ᵀ * companion B * colMat fun a => w' *ᵥ simple (σ' a) := by
      ext a b
      rw [transpose_colMat_mul_mul_apply, transpose_colMat_mul_mul_apply, ← hgram,
        ← bil_mulVec_mulVec]
      simp only [Function.comp_apply, hLΓ]
    exact ⟨π', hGram ▸ hG1, fun a b hab => hGram ▸ hG2 a b hab, hGram ▸ hmut⟩

/-- **Proposition `descent`, terminal form**: a terminal basis `Γ` of the descent is mapped by `L`
to the simple system (in some order) of the chamber of `φ_u`. -/
theorem prop_descent_terminal [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, D.uT sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) {Γ : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ)
    (hterm : ∀ Γ', ¬ DStep (U + Uᵀ) ψ Γ Γ') :
    ∃ (w : Mat n) (π : Equiv.Perm (Fin n)), IsW (cartan B) w ∧ PosSys B (phiU sd u) = WPos B w ∧
      ∀ i, L *ᵥ Γ i = w *ᵥ simple (π i) := by
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := D.phiU_generic hskew hup hconn hwild sd hu i0 hugen
  have hφfin := D.invSet_phiU_finite hskew hup hconn hwild sd hu i0
  have hinv0 := D.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  have hreachInv : ∀ Γ1, Relation.ReflTransGen (DStep (U + Uᵀ) ψ)
      (fun a => normPos ψ (simple a)) Γ1 → DInv B (phiU sd u) (fun a => L *ᵥ Γ1 a) := by
    intro Γ1 h1
    induction h1 with
    | refl => exact hinv0
    | tail _ hstep ih => exact (dstep_transport hiso hη hψ hstep).inv hskew hφgen ih
  have htermB : ∀ Γ'', ¬ DStep (cartan B) (phiU sd u) (fun a => L *ᵥ Γ a) Γ'' := by
    intro Γ'' h
    obtain ⟨Γ', h'⟩ := dstep_lift hiso hη hψ h
    exact hterm Γ' h'
  exact descent_terminal hskew hφgen hφfin (hreachInv Γ hreach) htermB

end DerivedModel

end QuiverMutation
