import QuiverMutation.ST.Prelim

/-!
# The matrix lemma behind "no Hom-pairs means signed-simple" (descent.md §3.5, Lemma 6)

Let `U` be upper unitriangular, and let `w_0, …, w_{n-1} ≥ 0` be integer vectors whose Gram matrix
`G = Dᵀ U D` (`D = colMat w`) is upper unitriangular with `G a b ≤ 0` for `a < b`. Then every `w a`
is a standard unit vector (`exists_simple_of_gram`).

Proof (descent.md §3.5): induction on `n`. With `v` the last vertex, `det D = ±1`, so
`α = D⁻¹ e_v` is integral; `αᵀ G = e_vᵀ U D = (w_b v)_b ≥ 0` and `G` is unitriangular with
nonpositive entries above the diagonal, so `α ≥ 0` by forward substitution. From
`e_v = Σ α_b w_b` some `w_{b₀}` is `e_v`, and every other `w_b` vanishes at `v`. Deleting the vertex
`v` and the vector `w_{b₀}` (via `Fin.castSucc` and `b₀.succAbove`) preserves the hypotheses.

This file imports only `ST/Prelim`. Its helpers live in the namespace
`QuiverMutation.ST.SignedSimple`.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ}

namespace SignedSimple

/-- Deleting the last vertex: `U` restricted along `Fin.castSucc`. -/
def restrict (U : Mat (n + 1)) : Mat n := fun i j => U i.castSucc j.castSucc

lemma restrict_isUnitri {U : Mat (n + 1)} (hU : IsUnitri U) : IsUnitri (restrict U) where
  diag _ := hU.diag _
  lower _ _ h := hU.lower _ _ (Fin.castSucc_lt_castSucc_iff.2 h)

/-- For vectors vanishing at the last vertex, the form only sees the restricted matrix. -/
lemma bil_restrict (U : Mat (n + 1)) {x y : Vec (n + 1)} (hx : x (Fin.last n) = 0)
    (hy : y (Fin.last n) = 0) :
    bil (restrict U) (fun j => x j.castSucc) (fun j => y j.castSucc) = bil U x y := by
  simp only [bil, dotProduct, mulVec, Fin.sum_univ_castSucc, hx, hy, restrict, zero_mul, mul_zero,
    add_zero]

/-- Lemma 6 in terms of the form: nonnegative `w a` with `χ(w a, w a) = 1`, `χ(w a, w b) = 0` for
`b < a` and `χ(w a, w b) ≤ 0` for `a < b` are standard unit vectors. -/
theorem eq_simple_aux : ∀ (n : ℕ) (U : Mat n) (w : Fin n → Vec n), IsUnitri U →
    (∀ a, Nonneg (w a)) → (∀ a, bil U (w a) (w a) = 1) →
    (∀ a b, b < a → bil U (w a) (w b) = 0) → (∀ a b, a < b → bil U (w a) (w b) ≤ 0) →
    ∀ a, ∃ i, w a = simple i := by
  intro n
  induction n with
  | zero => intro U w _ _ _ _ _ a; exact a.elim0
  | succ n ih =>
    intro U w hU hw hdiag hlow hup
    set v : Fin (n + 1) := Fin.last n with hv
    set D : Mat (n + 1) := colMat w with hD
    have hGe : ∀ a b, (Dᵀ * U * D) a b = bil U (w a) (w b) := transpose_colMat_mul_mul_apply U w
    have hGu : IsUnitri (Dᵀ * U * D) :=
      ⟨fun a => by rw [hGe]; exact hdiag a, fun a b h => by rw [hGe]; exact hlow a b h⟩
    -- row `v` of `U` is `e_v`
    have hrow : ∀ j, U v j = if j = v then 1 else 0 := by
      intro j; split_ifs with hj
      · rw [hj]; exact hU.diag v
      · exact hU.lower v j (Fin.lt_last_iff_ne_last.2 hj)
    have hUv : ∀ x : Vec (n + 1), bil U (simple v) x = x v := by
      intro x; rw [bil_simple_left]; simp [mulVec, dotProduct, hrow]
    -- `det D` is a unit, so `α = D⁻¹ e_v` solves `D α = e_v`
    have hdet : IsUnit D.det := by
      have h1 : (Dᵀ * U * D).det = 1 := det_of_isUnitri hGu
      rw [det_mul, det_mul, det_transpose, det_of_isUnitri hU, mul_one] at h1
      exact IsUnit.of_mul_eq_one _ h1
    set α : Vec (n + 1) := D⁻¹ *ᵥ simple v with hα
    have hDα : D *ᵥ α = simple v := by
      rw [hα, mulVec_mulVec, mul_nonsing_inv D hdet, one_mulVec]
    -- `αᵀ G = (w_b v)_b`
    have hαG : ∀ b, ∑ a, α a * bil U (w a) (w b) = w b v := by
      intro b
      have h1 : α ᵥ* (Dᵀ * U * D) = (simple v ᵥ* U) ᵥ* D := by
        rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, hDα]
      have h2 := congrFun h1 b
      simp only [vecMul, dotProduct, hGe] at h2
      rw [h2]
      simp [simple, Pi.single_apply, hrow, hD, colMat]
    -- `α ≥ 0` by forward substitution
    have hαnn : ∀ b, 0 ≤ α b := by
      intro b
      induction b using WellFoundedLT.induction with
      | ind b ihb =>
        have hs := hαG b
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hdiag b, mul_one] at hs
        have hle : ∑ a ∈ Finset.univ.erase b, α a * bil U (w a) (w b) ≤ 0 := by
          refine Finset.sum_nonpos fun a ha => ?_
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ha) with hab | hab
          · exact mul_nonpos_of_nonneg_of_nonpos (ihb a hab) (hup a b hab)
          · rw [hlow a b hab, mul_zero]
        linarith [hw b v]
    -- some `α b₀ > 0`
    have hsum : ∀ j, ∑ b, w b j * α b = simple v j := by
      intro j
      rw [← hDα]
      simp [mulVec, dotProduct, hD, colMat]
    obtain ⟨b0, hb0⟩ : ∃ b0, 0 < α b0 := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have h1 := hsum v
      simp only [simple, Pi.single_eq_same] at h1
      have : ∑ b, w b v * α b = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [le_antisymm (hcon b) (hαnn b), mul_zero]
      omega
    -- `w b₀ = e_v`
    have hz : ∀ j, j ≠ v → w b0 j = 0 := by
      intro j hj
      have h1 := hsum j
      simp only [simple, Pi.single_apply, if_neg hj] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => mul_nonneg (hw b j) (hαnn b))).1 h1 b0 (Finset.mem_univ _)
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (ne_of_gt hb0)
    have hb0v : w b0 = simple v := by
      have hvi : w b0 = w b0 v • simple v := by
        ext j; by_cases hj : j = v
        · rw [hj]; simp [simple]
        · simp [simple, hj, hz j hj]
      have h2 := hdiag b0
      rw [hvi] at h2
      simp only [bil, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
      have h22 := hUv (simple v)
      unfold bil at h22
      rw [h22] at h2
      simp only [simple, Pi.single_eq_same, mul_one] at h2
      have h1 : w b0 v = 1 := by nlinarith [hw b0 v]
      rw [hvi, h1, one_smul]
    -- the other `w b` vanish at `v`
    have hzero : ∀ b, b ≠ b0 → w b v = 0 := by
      intro b hb
      have h1 := hUv (w b)
      rw [← hb0v] at h1
      rcases lt_or_gt_of_ne hb with h | h
      · rw [hlow b0 b h] at h1; exact h1.symm
      · have := hup b0 b h; rw [h1] at this; exact le_antisymm this (hw b v)
    -- delete the vertex `v` and the vector `w b₀`
    set w' : Fin n → Vec n := fun a j => w (b0.succAbove a) j.castSucc with hw'
    have hbil' : ∀ a b, bil (restrict U) (w' a) (w' b) =
        bil U (w (b0.succAbove a)) (w (b0.succAbove b)) := fun a b =>
      bil_restrict U (hzero _ (Fin.succAbove_ne b0 a)) (hzero _ (Fin.succAbove_ne b0 b))
    have hmono := Fin.strictMono_succAbove b0
    have ih' := ih (restrict U) w' (restrict_isUnitri hU) (fun a j => hw _ _)
      (fun a => by rw [hbil']; exact hdiag _)
      (fun a b h => by rw [hbil']; exact hlow _ _ (hmono h))
      (fun a b h => by rw [hbil']; exact hup _ _ (hmono h))
    intro b
    by_cases hb : b = b0
    · exact ⟨v, hb ▸ hb0v⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨i, hi⟩ := ih' a
    refine ⟨i.castSucc, ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [hzero _ (Fin.succAbove_ne b0 a)]
      simp [simple, (Fin.castSucc_lt_last i).ne]
    · have := congrFun hi j
      simp only [hw'] at this
      rw [this]
      simp [simple, Pi.single_apply, Fin.castSucc_inj]

end SignedSimple

/-- **Lemma 6** (descent.md §3.5). Let `U` be upper unitriangular and `w : Fin n → Vec n` a family
of nonnegative vectors whose Gram matrix `(colMat w)ᵀ U (colMat w)` is upper unitriangular, with
nonpositive entries `χ_U(w a, w b)` above the diagonal. Then every `w a` is a standard unit
vector. -/
theorem exists_simple_of_gram {U : Mat n} (hU : IsUnitri U) {w : Fin n → Vec n}
    (hw : ∀ a, Nonneg (w a)) (hG : IsUnitri ((colMat w)ᵀ * U * colMat w))
    (hle : ∀ a b, a < b → bil U (w a) (w b) ≤ 0) : ∀ a, ∃ i, w a = simple i :=
  SignedSimple.eq_simple_aux n U w hU hw
    (fun a => by rw [← transpose_colMat_mul_mul_apply]; exact hG.diag a)
    (fun a b h => by rw [← transpose_colMat_mul_mul_apply]; exact hG.lower a b h) hle

end QuiverMutation.ST
