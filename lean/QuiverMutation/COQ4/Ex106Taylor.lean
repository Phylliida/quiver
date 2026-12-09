import QuiverMutation.COQ4.Ex106

/-!
# [FN, Example 10.6]: the reformulation by the substitution `t ← t + 1`

"(Equivalently, substitute `t ← t+1` into every polynomial in the spanning set of `𝐝₇(Q, t)` and
verify that the coefficient of `t³` vanishes modulo 3.)"

**`fn_ex_10_6_taylor`**: for every `8 × 8` matrix `U`, all `c₀ + ⋯ + c₇t⁷ ∈ 𝐝₇` satisfy
`c₃ + c₄ + c₅ - c₆ - c₇ ≡ 0 mod 3` iff for every `7 × 7` minor `g` of `t U - Uᵀ` (the spanning set),
the coefficient of `t³` in `g(t + 1)` is divisible by `3`. **`fn_ex_10_6_taylor_left`**: for the
left quiver of (10.1), the latter holds.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial QuiverMutation.COQ3

lemma natDegree_paramComp_minor_le {n k : ℕ} (U : Mat n) (f g : Fin k → Fin n) :
    ((paramComp U).submatrix f g).det.natDegree ≤ k := by
  have h : (paramComp U).submatrix f g =
      (X : ℤ[X]) • (U.submatrix f g).map C + (-(Uᵀ.submatrix f g)).map C := by
    ext i j
    simp [paramComp, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, sub_eq_add_neg]
  rw [h]
  simpa using natDegree_det_X_add_C_le (U.submatrix f g) (-(Uᵀ.submatrix f g))

lemma natDegree_le_of_mem_alexLattice {m : ℕ} (U : Mat (m + 1)) :
    ∀ f ∈ alexLattice U m, f.natDegree ≤ m := by
  intro f hf
  unfold alexLattice minorSpan at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g1, g2, rfl⟩ := hx
    exact natDegree_paramComp_minor_le U g1 g2
  | zero => simp
  | add x y _ _ hx hy => exact (natDegree_add_le x y).trans (max_le hx hy)
  | smul a x _ hx => exact (natDegree_smul_le a x).trans hx

lemma coeff3_comp (f : ℤ[X]) (hf : f.natDegree ≤ 7) :
    (f.comp (X + 1)).coeff 3 =
      f.coeff 3 + 4 * f.coeff 4 + 10 * f.coeff 5 + 20 * f.coeff 6 + 35 * f.coeff 7 := by
  conv_lhs => rw [f.as_sum_range' 8 (by omega)]
  rw [sum_comp, finset_sum_coeff]
  simp only [monomial_comp, coeff_C_mul, coeff_X_add_one_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  ring

lemma taylor_key (f : ℤ[X]) (hf : f.natDegree ≤ 7) :
    (f.comp (X + 1)).coeff 3 ≡ 0 [ZMOD 3] ↔
      f.coeff 3 + f.coeff 4 + f.coeff 5 - f.coeff 6 - f.coeff 7 ≡ 0 [ZMOD 3] := by
  rw [coeff3_comp f hf, Int.ModEq, Int.ModEq]
  omega

/-- **[FN, Example 10.6]** The congruence `c₃ + c₄ + c₅ - c₆ - c₇ ≡ 0 mod 3` holds on `𝐝₇` iff the
coefficient of `t³` of `g(t + 1)` vanishes mod 3 for every polynomial `g` of the spanning set
(the `7 × 7` minors of `t U - Uᵀ`). -/
theorem fn_ex_10_6_taylor (U : Mat 8) :
    (∀ f ∈ alexLattice U 7, f.coeff 3 + f.coeff 4 + f.coeff 5 - f.coeff 6 - f.coeff 7 ≡ 0 [ZMOD 3]) ↔
    (∀ g₁ g₂ : Fin 7 ↪o Fin 8,
      ((((paramComp U).submatrix g₁ g₂).det).comp (X + 1)).coeff 3 ≡ 0 [ZMOD 3]) := by
  constructor
  · intro h g₁ g₂
    have hmem : ((paramComp U).submatrix g₁ g₂).det ∈ alexLattice U 7 :=
      Submodule.subset_span ⟨g₁, g₂, rfl⟩
    exact (taylor_key _ (natDegree_le_of_mem_alexLattice U _ hmem)).2 (h _ hmem)
  · intro h f hf
    refine (taylor_key f (natDegree_le_of_mem_alexLattice U f hf)).1 ?_
    unfold alexLattice minorSpan at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g1, g2, hx⟩ := hx
      rw [hx]
      exact h g1 g2
    | zero => rw [zero_comp, coeff_zero]
    | add x y _ _ hx hy =>
      rw [add_comp, coeff_add]
      simpa using hx.add hy
    | smul a x _ hx =>
      rw [zsmul_eq_mul, mul_comp, ← C_eq_intCast, C_comp, coeff_C_mul]
      simpa using hx.mul_left a

/-- **[FN, Example 10.6]** For the left quiver of (10.1) (any cyclic ordering), the coefficient of
`t³` of `g(t + 1)` vanishes mod 3 for every polynomial `g` of the spanning set of `𝐝₇(Q, t)`. -/
theorem fn_ex_10_6_taylor_left (o : Equiv.Perm (Fin 8)) (g₁ g₂ : Fin 7 ↪o Fin 8) :
    ((((paramComp (companionAt treeL o)).submatrix g₁ g₂).det).comp (X + 1)).coeff 3 ≡ 0 [ZMOD 3] :=
  (fn_ex_10_6_taylor _).1 (fn_ex_10_6_lattice.1 o) g₁ g₂

end QuiverMutation.COQ4
