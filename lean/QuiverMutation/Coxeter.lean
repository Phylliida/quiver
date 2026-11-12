import QuiverMutation.Roots

/-!
# The Coxeter matrix (writeup Lemma `coxeter`)

For an upper unitriangular `V`, the product of the simple reflections of the form `V + Vᵀ`, in the
order `s_1 s_2 ⋯ s_n`, is `c_V = -V⁻¹Vᵀ`. We state this without inverses:
`V * (s_1 ⋯ s_n) = -Vᵀ` (`mul_reflProd_simple`). Consequences:
* `c_V` preserves `χ_V` (`coxeter_preserves`);
* for an upper labelled quiver `B⁰`, the Coxeter element of Speyer–Thomas is
  `Φ = -U₀⁻¹U₀ᵀ`, `U₀ = U(B⁰, id)` (`companion_mul_coxeter`).

The proof follows the writeup: row `a` of `V` times `s_k ⋯ s_n` is `-(row a of Vᵀ)` for `a ≥ k`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Upper unitriangular. -/
structure IsUnitri (V : Mat n) : Prop where
  diag : ∀ a, V a a = 1
  lower : ∀ a b, b < a → V a b = 0

/-- `s_k s_{k+1} ⋯ s_{n-1}` (0-indexed), the simple reflections of `S`. -/
def partialProd (S : Mat n) (k : ℕ) : Mat n :=
  (((List.finRange n).drop k).map fun a => reflMat S (simple a)).prod

lemma partialProd_zero (S : Mat n) : partialProd S 0 = reflProd S simple := rfl

lemma partialProd_of_lt (S : Mat n) {k : ℕ} (hk : k < n) :
    partialProd S k = reflMat S (simple ⟨k, hk⟩) * partialProd S (k + 1) := by
  unfold partialProd
  rw [List.drop_eq_getElem_cons (by simpa using hk)]
  simp

lemma partialProd_of_le (S : Mat n) {k : ℕ} (hk : n ≤ k) : partialProd S k = 1 := by
  unfold partialProd
  rw [List.drop_eq_nil_of_le (by simpa using hk)]
  rfl

lemma vecMul_reflMat_simple (S : Mat n) (v : Vec n) (i : Fin n) :
    v ᵥ* reflMat S (simple i) = v - v i • (fun j => S i j) := by
  rw [reflMat, vecMul_sub, vecMul_one, vecMul_vecMulVec]
  ext j
  simp [simple, dotProduct, Pi.single_apply]

/-- Vectors supported on coordinates `< k` are fixed by `s_k ⋯ s_{n-1}`. -/
lemma vecMul_partialProd_of_support (S : Mat n) :
    ∀ (d k : ℕ), n - k = d → ∀ v : Vec n, (∀ j : Fin n, k ≤ j.val → v j = 0) →
      v ᵥ* partialProd S k = v
  | 0, k, hd, v, _ => by rw [partialProd_of_le S (by omega), vecMul_one]
  | d + 1, k, hd, v, hv => by
    have hk : k < n := by omega
    rw [partialProd_of_lt S hk, ← vecMul_vecMul, vecMul_reflMat_simple, hv ⟨k, hk⟩ le_rfl,
      zero_smul, sub_zero]
    exact vecMul_partialProd_of_support S d (k + 1) (by omega) v
      (fun j hj => hv j (by omega))

/-- The main invariant: row `a ≥ k` of `V` times `s_k ⋯ s_{n-1}` is `-(row a of Vᵀ)`. -/
lemma row_vecMul_partialProd {V : Mat n} (hV : IsUnitri V) :
    ∀ (d k : ℕ), n - k = d → ∀ a : Fin n, k ≤ a.val →
      V a ᵥ* partialProd (V + Vᵀ) k = fun j => -V j a
  | 0, k, hd, a, ha => by omega
  | d + 1, k, hd, a, ha => by
    have hk : k < n := by omega
    rw [partialProd_of_lt _ hk, ← vecMul_vecMul, vecMul_reflMat_simple]
    by_cases hak : a.val = k
    · -- row `k`: `V k - (row k of V + Vᵀ) = -(row k of Vᵀ)`, supported on coordinates `≤ k`
      have ha' : a = ⟨k, hk⟩ := Fin.ext hak
      subst ha'
      have hrow : (V ⟨k, hk⟩ - V ⟨k, hk⟩ ⟨k, hk⟩ • fun j => (V + Vᵀ) ⟨k, hk⟩ j) =
          fun j => -V j ⟨k, hk⟩ := by
        ext j; simp [hV.diag]
      rw [hrow]
      refine vecMul_partialProd_of_support _ d (k + 1) (by omega) _ fun j hj => ?_
      simp [hV.lower j ⟨k, hk⟩ (by simp [Fin.lt_def]; omega)]
    · -- rows `a > k`: `V a k = 0`, so `s_k` fixes row `a`
      have hlt : (⟨k, hk⟩ : Fin n) < a := by simp [Fin.lt_def]; omega
      rw [hV.lower a ⟨k, hk⟩ hlt, zero_smul, sub_zero]
      exact row_vecMul_partialProd hV d (k + 1) (by omega) a (by omega)

/-- **Writeup Lemma `coxeter`(b)**: `V (s_1 ⋯ s_n) = -Vᵀ`, i.e. `s_1 ⋯ s_n = -V⁻¹Vᵀ`. -/
theorem mul_reflProd_simple {V : Mat n} (hV : IsUnitri V) :
    V * reflProd (V + Vᵀ) simple = -Vᵀ := by
  ext a j
  have := congrFun (row_vecMul_partialProd hV n 0 (by omega) a (Nat.zero_le _)) j
  rw [partialProd_zero] at this
  simpa [mul_apply, vecMul, dotProduct] using this

/-- **Writeup Lemma `coxeter`(a)**: a matrix with `V c = -Vᵀ` preserves `χ_V`: `cᵀ V c = V`. -/
theorem coxeter_preserves {V c : Mat n} (h : V * c = -Vᵀ) : cᵀ * V * c = V := by
  rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← transpose_mul, h, transpose_neg,
    transpose_transpose, neg_neg]

lemma companion_isUnitri (B : Mat n) : IsUnitri (companion B) where
  diag a := by simp [companion]
  lower a b hba := by
    simp [companion, ne_of_gt hba, not_lt_of_gt hba]

/-- For an upper labelled skew `B⁰`, `cartan B⁰ = U₀ + U₀ᵀ` with `U₀ = U(B⁰, id)`. -/
lemma cartan_eq_companion_add {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) :
    cartan B = companion B + (companion B)ᵀ := by
  ext i j
  simp only [cartan, companion, add_apply, transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg (ne_of_lt h), if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_gt h),
      if_neg (not_lt_of_gt h), abs_of_nonneg (hup i j h)]
    ring
  · simp
  · rw [if_neg (ne_of_gt h), if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_lt h),
      if_pos h, hskew j i, abs_neg, abs_of_nonneg (hup j i h)]
    ring

/-- The Speyer–Thomas Coxeter element is `Φ = -U₀⁻¹U₀ᵀ`: `U₀ Φ = -U₀ᵀ`. -/
theorem companion_mul_coxeter {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) :
    companion B * coxeter B = -(companion B)ᵀ := by
  unfold coxeter
  rw [cartan_eq_companion_add hskew hup]
  exact mul_reflProd_simple (companion_isUnitri B)

end QuiverMutation
