import QuiverMutation.SkewUG.RootTestS

/-!
# The norm test fails in finite type `C_4` (SKEWUG, M4)

`C_4` with simple roots `α_1, α_2, α_3` short and `α_4` long (`e = (1,1,1,2)`), and `x = α_1 + 2α_2 + 3α_3 + 2α_4`.
Then `x ≥ 0` has connected support, `D_e C` is positive definite, `Q(x,x) = 4 = 2 e_4`, `x` is coroot-integral
(`(D_e C x)/2 = (0,0,0,1)`), `C x = (0,0,0,1) ≥ 0` (so the root test's small set is the whole support), but `x`
is **not** a real root (`not_isRR_x`, by greedy descent: `x → r_4 x → r_3 → r_2` reaches `(1,0,1,1)`, whose
reflection at node `1` is not sign-coherent). So the skew-symmetric terminal acceptance ("nonnegative of
norm `2d` on a connected PSD support") must be replaced by the descent criterion `isRR_iff_desc`.
-/

namespace QuiverMutation

namespace SkewUG

/-- The Cartan matrix of `C_4` (node `3` long). -/
def C4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -2; 0, 0, -1, 2]

/-- Its symmetrizer. -/
def e4 : Fin 4 → ℤ := ![1, 1, 1, 2]

lemma sgcm_C4 : SGCM C4 e4 where
  diag := by decide
  off := by decide
  pos := by decide
  sym := by decide

/-- The vector `(1,2,3,2)`. -/
def x4 : Fin 4 → ℤ := ![1, 2, 3, 2]

lemma x4_norm : UGFinite.Q (DA C4 e4) x4 x4 = 2 * e4 3 := by decide

lemma x4_pairing : ∀ i, (∑ j, C4 i j * x4 j) = ![0, 0, 0, 1] i := by decide

lemma x4_coroot_int : ∀ i, (∑ j, DA C4 e4 i j * x4 j) = 2 * ![0, 0, 0, 1] i := by decide

lemma x4_pairing_nonneg : ∀ i, 0 ≤ ∑ j, C4 i j * x4 j := by decide

/-- **`(1,2,3,2)` is not a real root of `C_4`.** -/
theorem not_isRR_x : ¬ IsRR C4 x4 := by
  intro hx
  have h := sgcm_C4
  have hx0 : ∀ k, 0 ≤ x4 k := by decide
  -- step 1: node 3
  have s1 : rr C4 3 x4 = ![1, 2, 3, 1] := by funext k; fin_cases k <;> decide
  obtain ⟨r1, n1, -⟩ := desc_step h hx hx0 (i := 3) (by decide) (by decide)
  rw [s1] at r1 n1
  -- step 2: node 2
  have s2 : rr C4 2 ![1, 2, 3, 1] = ![1, 2, 1, 1] := by funext k; fin_cases k <;> decide
  obtain ⟨r2, n2, -⟩ := desc_step h r1 n1 (i := 2) (by decide) (by decide)
  rw [s2] at r2 n2
  -- step 3: node 1
  have s3 : rr C4 1 ![1, 2, 1, 1] = ![1, 0, 1, 1] := by funext k; fin_cases k <;> decide
  obtain ⟨r3, n3, -⟩ := desc_step h r2 n2 (i := 1) (by decide) (by decide)
  rw [s3] at r3 n3
  -- step 4: node 0 gives a vector with a negative coordinate
  obtain ⟨-, n4, -⟩ := desc_step h r3 n3 (i := 0) (by decide) (by decide)
  have := n4 0
  revert this
  decide

end SkewUG

end QuiverMutation
