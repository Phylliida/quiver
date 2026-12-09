import QuiverMutation.ST.SignedSimple

/-!
# The matrix lemma behind "no Hom-pairs means signed-simple", symmetrizable version

Species version of `ST.exists_simple_of_gram` (descent.md §3.5, Lemma 6). Let `U` be upper triangular with
positive diagonal (for species: `companionS d B⁰`, diagonal `d`), and let `w_0, …, w_{n-1} ≥ 0` be
**primitive** integer vectors whose Gram matrix `G = Dᵀ U D` (`D = colMat w`) is upper triangular with
positive diagonal and `G a b ≤ 0` for `a < b`. Then every `w a` is a standard unit vector
(`exists_simple_of_gramS`).

Proof: as in the quiver case, by induction on `n`, but with the integral vector `β = det D • adj D e_v`
(`D β = (det D)² e_v`) instead of `D⁻¹ e_v`; primitivity replaces `G_{b₀b₀} = 1` in showing `w_{b₀} = e_v`.
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.ST

variable {n : ℕ}

namespace SignedSimpleS

/-- A vector is primitive if only the units `±1` divide all its coordinates. -/
def Primitive (v : Vec n) : Prop := ∀ m : ℤ, (∀ i, m ∣ v i) → m = 1 ∨ m = -1

theorem eq_simple_aux : ∀ (n : ℕ) (U : Mat n) (w : Fin n → Vec n),
    (∀ a b, b < a → U a b = 0) → (∀ i, 0 < U i i) →
    (∀ a, Nonneg (w a)) → (∀ a, Primitive (w a)) → (∀ a, 0 < bil U (w a) (w a)) →
    (∀ a b, b < a → bil U (w a) (w b) = 0) → (∀ a b, a < b → bil U (w a) (w b) ≤ 0) →
    ∀ a, ∃ i, w a = simple i := by
  intro n
  induction n with
  | zero => intro U w _ _ _ _ _ _ _ a; exact a.elim0
  | succ n ih =>
    intro U w hUl hUd hw hprim hdiag hlow hup
    set v : Fin (n + 1) := Fin.last n with hv
    set D : Mat (n + 1) := colMat w with hD
    have hGe : ∀ a b, (Dᵀ * U * D) a b = bil U (w a) (w b) := transpose_colMat_mul_mul_apply U w
    -- row `v` of `U` is `U_vv e_v`
    have hrow : ∀ j, U v j = if j = v then U v v else 0 := by
      intro j; split_ifs with hj
      · rw [hj]
      · exact hUl v j (Fin.lt_last_iff_ne_last.2 hj)
    have hUv : ∀ x : Vec (n + 1), bil U (simple v) x = U v v * x v := by
      intro x; rw [bil_simple_left]; simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single v]
      · intro j _ hj; rw [hUl v j (Fin.lt_last_iff_ne_last.2 hj), zero_mul]
      · simp
    -- `det D ≠ 0`
    have hdetD : D.det ≠ 0 := by
      have hG : (Dᵀ * U * D).det ≠ 0 := by
        rw [Matrix.det_of_upperTriangular (fun i j (hji : j < i) => by rw [hGe]; exact hlow i j hji)]
        exact Finset.prod_ne_zero_iff.2 fun a _ => by rw [hGe]; exact (hdiag a).ne'
      intro h0; rw [det_mul, det_mul, h0, mul_zero] at hG; exact hG rfl
    set N : ℤ := D.det * D.det with hN
    have hNpos : 0 < N := mul_self_pos.2 hdetD
    set β : Vec (n + 1) := D.det • (D.adjugate *ᵥ simple v) with hβ
    have hDβ : D *ᵥ β = N • simple v := by
      rw [hβ, mulVec_smul, mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec, smul_smul]
    -- `βᵀ G = N U_vv (w_b v)_b`
    have hβG : ∀ b, ∑ a, β a * bil U (w a) (w b) = N * U v v * w b v := by
      intro b
      have h1 : β ᵥ* (Dᵀ * U * D) = ((N • simple v) ᵥ* U) ᵥ* D := by
        rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, hDβ]
      have hrowvec : simple v ᵥ* U = U v v • simple v := by
        ext j
        simp only [vecMul, dotProduct, simple, Pi.single_apply, Pi.smul_apply, smul_eq_mul, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        by_cases hj : j = v
        · subst hj; simp
        · rw [if_neg hj, hUl v j (Fin.lt_last_iff_ne_last.2 hj), mul_zero]
      have h3 : (((N • simple v) ᵥ* U) ᵥ* D) b = N * U v v * w b v := by
        rw [Matrix.smul_vecMul, hrowvec, smul_smul, Matrix.smul_vecMul]
        simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, simple, Pi.single_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hD, colMat, Matrix.of_apply]
      have h2 := congrFun h1 b
      rw [h3] at h2
      rw [← h2]
      simp only [vecMul, dotProduct, hGe]
    -- `β ≥ 0` by forward substitution
    have hβnn : ∀ b, 0 ≤ β b := by
      intro b
      induction b using WellFoundedLT.induction with
      | ind b ihb =>
        have hs := hβG b
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hs
        have hle : ∑ a ∈ Finset.univ.erase b, β a * bil U (w a) (w b) ≤ 0 := by
          refine Finset.sum_nonpos fun a ha => ?_
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ha) with hab | hab
          · exact mul_nonpos_of_nonneg_of_nonpos (ihb a hab) (hup a b hab)
          · rw [hlow a b hab, mul_zero]
        have hr : 0 ≤ N * U v v * w b v :=
          mul_nonneg (mul_nonneg hNpos.le (hUd v).le) (hw b v)
        by_contra hneg
        push Not at hneg
        have := mul_neg_of_neg_of_pos hneg (hdiag b)
        linarith
    -- some `β b₀ > 0`
    have hsum : ∀ j, ∑ b, w b j * β b = N * simple v j := by
      intro j
      have := congrFun hDβ j
      simp only [mulVec, dotProduct, hD, colMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    obtain ⟨b0, hb0⟩ : ∃ b0, 0 < β b0 := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have h1 := hsum v
      simp only [simple, Pi.single_eq_same, mul_one] at h1
      have : ∑ b, w b v * β b = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [le_antisymm (hcon b) (hβnn b), mul_zero]
      omega
    -- `w b₀ = e_v`
    have hz : ∀ j, j ≠ v → w b0 j = 0 := by
      intro j hj
      have h1 := hsum j
      simp only [simple, Pi.single_apply, if_neg hj, mul_zero] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => mul_nonneg (hw b j) (hβnn b))).1 h1 b0 (Finset.mem_univ _)
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (ne_of_gt hb0)
    have hb0v : w b0 = simple v := by
      have hvi : w b0 = w b0 v • simple v := by
        ext j; by_cases hj : j = v
        · rw [hj]; simp [simple]
        · simp [simple, hj, hz j hj]
      have h1 : w b0 v = 1 := by
        rcases hprim b0 (w b0 v) (fun j => by
          by_cases hj : j = v
          · rw [hj]
          · rw [hz j hj]; exact dvd_zero _) with h | h
        · exact h
        · have := hw b0 v; omega
      rw [hvi, h1, one_smul]
    -- the other `w b` vanish at `v`
    have hzero : ∀ b, b ≠ b0 → w b v = 0 := by
      intro b hb
      have h1 := hUv (w b)
      rw [← hb0v] at h1
      have hUvv := hUd v
      rcases lt_or_gt_of_ne hb with h | h
      · rw [hlow b0 b h] at h1
        rcases mul_eq_zero.1 h1.symm with h2 | h2
        · omega
        · exact h2
      · have := hup b0 b h; rw [h1] at this
        have h3 : w b v ≤ 0 := by
          by_contra h4; push Not at h4; have := mul_pos hUvv h4; omega
        exact le_antisymm h3 (hw b v)
    -- delete the vertex `v` and the vector `w b₀`
    set w' : Fin n → Vec n := fun a j => w (b0.succAbove a) j.castSucc with hw'
    have hbil' : ∀ a b, bil (SignedSimple.restrict U) (w' a) (w' b) =
        bil U (w (b0.succAbove a)) (w (b0.succAbove b)) := fun a b =>
      SignedSimple.bil_restrict U (hzero _ (Fin.succAbove_ne b0 a)) (hzero _ (Fin.succAbove_ne b0 b))
    have hmono := Fin.strictMono_succAbove b0
    have ih' := ih (SignedSimple.restrict U) w'
      (fun a b h => hUl _ _ (Fin.castSucc_lt_castSucc_iff.2 h)) (fun i => hUd _)
      (fun a j => hw _ _)
      (fun a m hm => hprim _ m fun j => by
        refine Fin.lastCases ?_ (fun j => hm j) j
        rw [hzero _ (Fin.succAbove_ne b0 a)]; exact dvd_zero _)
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

end SignedSimpleS

/-- **Lemma 6, symmetrizable version.** Let `U` be upper triangular with positive diagonal and
`w : Fin n → Vec n` a family of nonnegative primitive vectors whose Gram matrix `(χ_U(w a, w b))` is upper
triangular with positive diagonal and nonpositive entries above the diagonal. Then every `w a` is a
standard unit vector. -/
theorem exists_simple_of_gramS {U : Mat n} (hUl : ∀ a b, b < a → U a b = 0) (hUd : ∀ i, 0 < U i i)
    {w : Fin n → Vec n} (hw : ∀ a, Nonneg (w a)) (hprim : ∀ a, SignedSimpleS.Primitive (w a))
    (hGd : ∀ a, 0 < bil U (w a) (w a)) (hGl : ∀ a b, b < a → bil U (w a) (w b) = 0)
    (hle : ∀ a b, a < b → bil U (w a) (w b) ≤ 0) : ∀ a, ∃ i, w a = simple i :=
  SignedSimpleS.eq_simple_aux n U w hUl hUd hw hprim hGd hGl hle

end QuiverMutation.Skew
