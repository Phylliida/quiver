import QuiverMutation.Bounds
import QuiverMutation.CoxInv

/-!
# Lemma `gset`: which exponents certify

Let `Γ` be a basis reached from `(e_a)` by moves, with triangular Euler Gram matrix (in the order
`π`), and let `λ±` be left eigenvectors of `c = c_U` for `ρ^{±1}`. If `θ > 0` makes
`φ = θλ₊ + λ₋` positive on `Γ`, then for every `m` the `Γ`-coordinates of `c^m e_k` are
sign-coherent with the sign of `θρ^{2m}λ₊(e_k) + λ₋(e_k)`, and `Certify` succeeds at `m` iff
`StOk` holds for that sign pattern up to a global sign (writeup Lemma `gset`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- For a basis reached by moves with triangular Gram matrix, the coordinate map sends real roots
of `U + Uᵀ` to real roots of the Gram quiver (as in the proof of Theorem A). -/
theorem reachable_isRealRoot {B : Mat n} (σ : Equiv.Perm (Fin n)) {γ : Fin n → Vec n}
    (hγ : Reachable (companionAt B σ + (companionAt B σ)ᵀ) γ) (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)) a b ≤ 0)
    {v : Vec n} (hv : IsRealRoot (companionAt B σ + (companionAt B σ)ᵀ) v) :
    IsRealRoot (cartan (quiverOfGram ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π))))
      ((colMat (γ ∘ π))⁻¹ *ᵥ v) := by
  set U := companionAt B σ with hUdef
  have hU : IsUnitri U := companion_isUnitri (relabel σ B)
  set S := U + Uᵀ
  have hS : IsCartanLike S := isCartanLike_symm_of_unitri hU
  set P := colMat (γ ∘ π)
  set G := Pᵀ * U * P
  set B0 := quiverOfGram G
  have hB0skew : IsSkew B0 := quiverOfGram_isSkew G
  have hB0up : UpperLabelled B0 := quiverOfGram_upper hG2
  have hcompB0 : companion B0 = G := companion_quiverOfGram hG1
  have hS0 : cartan B0 = G + Gᵀ := by rw [cartan_eq_companion_add hB0skew hB0up, hcompB0]
  have hS0' : IsCartanLike (cartan B0) := isCartanLike_cartan hB0skew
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
  obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
  obtain ⟨M', l, ε, hM', hε, hk⟩ := hinv.simple_eq i
  have hN : IsWgen S γ (M * M') := (hγ.isWgen_iff hS).2 (hM.comp (hinv.gen_isW M' hM'))
  have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
  have : Pinv *ᵥ (M *ᵥ simple i) =
      ε • ((Pinv * (M * M') * P) *ᵥ simple (π.symm l)) := by
    rw [hk, hl, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [this]
  exact smul_pm_isRealRoot hS0' hε ((htransW _ hN).isRealRoot (.simple _))

/-- Left eigenvectors of `c` are eigenvectors of all powers. -/
lemma dot_coxPow {U : Mat n} (hU : IsUnitri U) {ρ : ℝ} (hρ : 0 < ρ) {l : Fin n → ℝ}
    (hl : ∀ x, l ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = ρ * (l ⬝ᵥ x)) (m : ℤ) (x : Fin n → ℝ) :
    l ⬝ᵥ (toReal (coxPow hU m) *ᵥ x) = ρ ^ m * (l ⬝ᵥ x) := by
  have h1 : ∀ x, l ⬝ᵥ (toReal (coxPow hU 1) *ᵥ x) = ρ * (l ⬝ᵥ x) := by
    intro x; rw [coxPow_one']; exact hl x
  have hm1 : ∀ x, l ⬝ᵥ (toReal (coxPow hU (-1)) *ᵥ x) = ρ⁻¹ * (l ⬝ᵥ x) := by
    intro x
    have := h1 (toReal (coxPow hU (-1)) *ᵥ x)
    rw [mulVec_mulVec, ← toReal_mul, (coxPow_inv hU 1).2, toReal_one, one_mulVec] at this
    rw [this]; field_simp
  induction m using Int.induction_on generalizing x with
  | zero => rw [show coxPow hU 0 = 1 by simp [coxPow], toReal_one, one_mulVec, zpow_zero, one_mul]
  | succ k ih =>
    have e : coxPow hU ((k : ℤ) + 1) = coxPow hU 1 * coxPow hU k := by
      simp only [coxPow]; rw [← Units.val_mul, ← _root_.zpow_add, add_comm]
    rw [e, toReal_mul, ← mulVec_mulVec, h1, ih, zpow_add_one₀ hρ.ne']; ring
  | pred k ih =>
    have e : coxPow hU (-(k : ℤ) - 1) = coxPow hU (-1) * coxPow hU (-k) := by
      simp only [coxPow]; rw [← Units.val_mul, ← _root_.zpow_add]; congr 2; ring
    rw [e, toReal_mul, ← mulVec_mulVec, hm1, ih, zpow_sub_one₀ hρ.ne']; ring

lemma pattern_smul {x : Vec n} (hne : x ≠ 0) (hsc : Nonneg x ∨ Nonpos x) {g' : ℤ}
    (hg : g' = 1 ∨ g' = -1) {t : ℝ} (ht : Nonneg x ↔ 0 < t) :
    (if Nonneg (g' • x) then (1 : ℤ) else -1) = g' * if 0 < t then 1 else -1 := by
  have hnp : Nonpos x → ¬ Nonneg x := fun h1 h2 => hne (funext fun i => le_antisymm (h1 i) (h2 i))
  by_cases h : 0 < t
  · have hx := ht.2 h
    rcases hg with rfl | rfl
    · simp [hx, h]
    · have : ¬ Nonneg (-x) := fun h' =>
        hne (funext fun i => le_antisymm (by have := h' i; simp at this; omega) (hx i))
      simp [this, h]
  · have hx : ¬ Nonneg x := fun h' => h (ht.1 h')
    have hxp : Nonpos x := hsc.resolve_left hx
    rcases hg with rfl | rfl
    · simp [hx, h]
    · have : Nonneg (-x) := fun i => by simp; exact hxp i
      simp [this, h]

/-- **Lemma `gset`.** -/
theorem gset {B : Mat n} (σ : Equiv.Perm (Fin n)) {γ : Fin n → Vec n}
    (hγ : Reachable (companionAt B σ + (companionAt B σ)ᵀ) γ) (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)) a b ≤ 0)
    {ρ : ℝ} (hρ : 0 < ρ) {lp lm : Fin n → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      ρ⁻¹ * (lm ⬝ᵥ x))
    {θ : ℝ} (hpos : ∀ i, 0 < θ * (lp ⬝ᵥ vR (γ i)) + lm ⬝ᵥ vR (γ i)) (m : ℤ) :
    (∀ k, θ * ρ ^ (2 * m) * lp k + lm k ≠ 0 ∧
      (Nonneg ((colMat (γ ∘ π))⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) ↔
        0 < θ * ρ ^ (2 * m) * lp k + lm k)) ∧
    (CertifyAt B σ π γ m ↔ ∃ g' : ℤ, (g' = 1 ∨ g' = -1) ∧ StOk (companionAt B σ)
      (fun k => g' * if 0 < θ * ρ ^ (2 * m) * lp k + lm k then 1 else -1)) := by
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri (relabel σ B)
  set P := colMat (γ ∘ π)
  set G := Pᵀ * U * P
  have hB0skew : IsSkew (quiverOfGram G) := quiverOfGram_isSkew G
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    have h2 : U.det = 1 := det_eq_one_of_unitri hU
    simp only [G, det_mul, det_transpose, h2, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  set x : Fin n → Vec n := fun k => P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)
  have hPx : ∀ k, P *ᵥ x k = coxPow hU m *ᵥ simple k := fun k => by
    simp only [x]; rw [mulVec_mulVec, hPP, one_mulVec]
  have hxr : ∀ k, IsRealRoot (cartan (quiverOfGram G)) (x k) := fun k =>
    reachable_isRealRoot σ hγ π hG1 hG2 ((isW_coxPow hU m).isRealRoot (.simple k))
  -- the functional
  set ψ : Fin n → ℝ := θ • lp + lm
  have hψγ : ∀ a, 0 < ψ ⬝ᵥ vR (P *ᵥ simple a) := by
    intro a
    rw [colMat_mulVec_simple]
    simp only [ψ, add_dotProduct, smul_dotProduct, smul_eq_mul, Function.comp_apply]
    exact hpos _
  have hψx : ∀ k, ψ ⬝ᵥ vR (P *ᵥ x k) = ρ ^ (-m) * (θ * ρ ^ (2 * m) * lp k + lm k) := by
    intro k
    rw [hPx, vR_mulVec]
    have hs : vR (simple k : Vec n) = Pi.single k 1 := by ext i; simp [vR, simple, Pi.single_apply]
    simp only [ψ, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dot_coxPow hU hρ hlp, dot_coxPow hU (inv_pos.2 hρ) (l := lm) hlm, hs,
      dotProduct_single, dotProduct_single, mul_one, mul_one, _root_.inv_zpow']
    have e : ρ ^ (2 * m) = ρ ^ m * ρ ^ m := by rw [← zpow_add₀ hρ.ne']; ring_nf
    rw [e, _root_.zpow_neg]
    field_simp
  -- `ψ(P x) = Σ x_i ψ(P e_i)`
  have hexp : ∀ z : Vec n, ψ ⬝ᵥ vR (P *ᵥ z) = ∑ i, (z i : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) := by
    intro z
    have hcol : ∀ i, vR (P *ᵥ simple i) = fun j => (P j i : ℝ) := by
      intro i; ext j; simp [vR, mulVec, dotProduct, simple, Pi.single_apply]
    simp_rw [hcol]
    simp only [dotProduct, vR, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsign : ∀ k, (Nonneg (x k) → 0 < ψ ⬝ᵥ vR (P *ᵥ x k)) ∧
      (Nonpos (x k) → ψ ⬝ᵥ vR (P *ᵥ x k) < 0) := by
    intro k
    have hne := realRoot_ne_zero hB0skew (hxr k)
    obtain ⟨i0, hi0⟩ : ∃ i, x k i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
    constructor
    · intro hnn
      rw [hexp]
      have hterm : ∀ i ∈ Finset.univ, 0 ≤ ((x k i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) := fun i _ =>
        mul_nonneg (by exact_mod_cast hnn i) (hψγ i).le
      have hpos' : 0 < ((x k i0 : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i0)) :=
        mul_pos (by exact_mod_cast lt_of_le_of_ne (hnn i0) (Ne.symm hi0)) (hψγ i0)
      exact lt_of_lt_of_le hpos' (Finset.single_le_sum hterm (Finset.mem_univ i0))
    · intro hnp
      rw [hexp]
      have hterm : ∀ i ∈ Finset.univ, ((x k i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) ≤ 0 := fun i _ =>
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnp i) (hψγ i).le
      have hneg : ((x k i0 : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i0)) < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (hnp i0) hi0) (hψγ i0)
      calc ∑ i, ((x k i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i))
          ≤ ((x k i0 : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i0)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hs : ∑ i ∈ Finset.univ.erase i0, ((x k i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) ≤ 0 :=
              Finset.sum_nonpos fun i hi => hterm i (Finset.mem_of_mem_erase hi)
            linarith
        _ < 0 := hneg
  have hρm : 0 < ρ ^ (-m) := zpow_pos hρ _
  have hkey : ∀ k, θ * ρ ^ (2 * m) * lp k + lm k ≠ 0 ∧
      (Nonneg (x k) ↔ 0 < θ * ρ ^ (2 * m) * lp k + lm k) := by
    intro k
    have hsc := realRoot_nonneg_or_nonpos _ hB0skew (hxr k)
    have hne := realRoot_ne_zero hB0skew (hxr k)
    obtain ⟨h1, h2⟩ := hsign k
    rw [hψx] at h1 h2
    rcases hsc with hnn | hnp
    · have := h1 hnn
      have hp : 0 < θ * ρ ^ (2 * m) * lp k + lm k := pos_of_mul_pos_right this hρm.le
      exact ⟨hp.ne', iff_of_true hnn hp⟩
    · have := h2 hnp
      have hn : θ * ρ ^ (2 * m) * lp k + lm k < 0 := by
        by_contra h; push Not at h; nlinarith
      refine ⟨hn.ne, iff_of_false (fun hnn => hne (funext fun i => le_antisymm (hnp i) (hnn i)))
        (not_lt.2 hn.le)⟩
  refine ⟨hkey, ?_, ?_⟩
  · rintro ⟨g', r, hg', hr, hr0, hsc, hst⟩
    refine ⟨g', hg', ?_⟩
    have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hdetP
    have hrk : ∀ k, r k = g' • x k := by
      intro k
      have h1 : P *ᵥ r k = g' • (coxPow hU m *ᵥ simple k) := hr k
      have := congrArg (P⁻¹ *ᵥ ·) h1
      simp only at this
      rw [mulVec_mulVec, hPinvP, one_mulVec, mulVec_smul] at this
      exact this
    have hpat : (fun k => if Nonneg (r k) then (1 : ℤ) else -1) =
        fun k => g' * if 0 < θ * ρ ^ (2 * m) * lp k + lm k then 1 else -1 := by
      funext k
      rw [hrk k]
      exact pattern_smul (realRoot_ne_zero hB0skew (hxr k))
        (realRoot_nonneg_or_nonpos _ hB0skew (hxr k)) hg' (hkey k).2
    rw [hpat] at hst; exact hst
  · rintro ⟨g', hg', hst⟩
    refine ⟨g', fun k => g' • x k, hg', fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
    · rw [mulVec_smul, hPx]; rfl
    · have hne := realRoot_ne_zero hB0skew (hxr k)
      intro h; apply hne
      have := congrArg (g' • ·) h
      rcases hg' with rfl | rfl <;> simpa using this
    · rcases realRoot_nonneg_or_nonpos _ hB0skew (hxr k) with hnn | hnp <;>
        rcases hg' with rfl | rfl
      · left; simpa using hnn
      · right; intro i; simp; exact hnn i
      · right; simpa using hnp
      · left; intro i; simp; exact hnp i
    · have hpat : (fun k => if Nonneg (g' • x k) then (1 : ℤ) else -1) =
          fun k => g' * if 0 < θ * ρ ^ (2 * m) * lp k + lm k then 1 else -1 := by
        funext k
        exact pattern_smul (realRoot_ne_zero hB0skew (hxr k))
          (realRoot_nonneg_or_nonpos _ hB0skew (hxr k)) hg' (hkey k).2
      rw [hpat]; exact hst

end QuiverMutation
