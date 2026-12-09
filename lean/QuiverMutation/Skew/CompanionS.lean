import QuiverMutation.Skew.RootsS
import QuiverMutation.Coxeter
import QuiverMutation.SignCohSym.Facet

/-!
# The companion with `D` on the diagonal, the integral Coxeter element, and the NZ formula (SKEW, M0)

`docs/formalization-survey/skew/BLUEPRINT.md` §1.

* `companionS d B`: `d_a` on the diagonal, `-d_a b_ab` above it, `0` below (Neville–Thomas's `U_B`; for `d ≡ 1`
  this is the library's `companion`). For `IsSymz d B`: `Uᵀ - U = D B` (`transpose_sub_companionS`), and for
  upper labelled `B`, `U + Uᵀ = D · cartan B` (`symz_eq_companionS_add`).
* `mul_reflProd_simple_gen`: if `V` is upper triangular and `V_aa · S_aj = V_aj + V_ja`, then
  `V · (s_1 ⋯ s_n) = -Vᵀ` for the simple reflections `x ↦ x - (S x)_i e_i` of `S`. This is the library's
  `mul_reflProd_simple` (`V_aa = 1`) for a general diagonal.
* **`companionS_mul_coxeter`**: for upper labelled skew-symmetrizable `B⁰`, the Coxeter element
  `coxeter B⁰ = s_1 ⋯ s_n` of the (non-symmetric) GCM `cartan B⁰` satisfies `U₀ Φ = -U₀ᵀ`, i.e.
  `Φ = -U₀⁻¹U₀ᵀ`; it is integral by definition. Hence `Φᵀ U₀ Φ = U₀` (`coxeterS_preserves`).
* **`exchange_eq_cT_mul_mul_cS`** (Nakanishi–Zelevinsky for skew-symmetrizable `B⁰`): `D B_t = C_tᵀ (D B⁰) C_t`
  for every seed of the principal-coefficient pattern, unconditionally (sign-coherence is
  `SignCohSym.rootSC_of_isSymz`).
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The companion `U(B, id)` with symmetrizer `d`: `d_a` on the diagonal, `-d_a b_ab` above, `0` below. -/
def companionS (d : Fin n → ℤ) (B : Mat n) : Mat n := fun a b =>
  if a = b then d a else if a < b then -(d a * B a b) else 0

/-- The companion at a linear order `σ`. -/
def companionAtS (d : Fin n → ℤ) (B : Mat n) (σ : Equiv.Perm (Fin n)) : Mat n :=
  companionS (d ∘ σ) (relabel σ B)

lemma companionS_one (B : Mat n) : companionS (fun _ => 1) B = companion B := by
  ext a b; simp [companionS, companion]

lemma companionS_lower (d : Fin n → ℤ) (B : Mat n) (a b : Fin n) (hba : b < a) : companionS d B a b = 0 := by
  simp [companionS, ne_of_gt hba, not_lt_of_gt hba]

lemma companionS_diag (d : Fin n → ℤ) (B : Mat n) (a : Fin n) : companionS d B a a = d a := by
  simp [companionS]

/-- `Uᵀ - U = D B`. -/
theorem transpose_sub_companionS (h : IsSymz d B) : (companionS d B)ᵀ - companionS d B = Om d B := by
  ext a b
  simp only [companionS, sub_apply, transpose_apply, Om_apply]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg (ne_of_gt hab), if_neg (not_lt_of_gt hab), if_neg (ne_of_lt hab), if_pos hab]; ring
  · simp [h.diag]
  · rw [if_neg (ne_of_lt hab), if_pos hab, if_neg (ne_of_gt hab), if_neg (not_lt_of_gt hab), h.2 a b]
    ring

/-- For upper labelled `B`: `U + Uᵀ = D · cartan B`. -/
theorem symz_eq_companionS_add (h : IsSymz d B) (hup : UpperLabelled B) :
    symz d B = companionS d B + (companionS d B)ᵀ := by
  ext i j
  simp only [symz, cartan, companionS, add_apply, transpose_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [if_neg (ne_of_lt hij), if_neg (ne_of_lt hij), if_pos hij, if_neg (ne_of_gt hij),
      if_neg (not_lt_of_gt hij), abs_of_nonneg (hup i j hij)]
    ring
  · simp; ring
  · have hji : 0 ≤ B j i := hup j i hij
    have hBij : B i j ≤ 0 := by
      have := h.2 j i
      have hdj := h.pos j
      have hdi := h.pos i
      nlinarith [mul_nonneg hdj.le hji]
    rw [if_neg (ne_of_gt hij), if_neg (ne_of_gt hij), if_neg (not_lt_of_gt hij), if_neg (ne_of_lt hij),
      if_pos hij, abs_of_nonpos hBij, h.2 j i]
    ring

/-! ### The Coxeter element for a general diagonal -/

/-- The main invariant: row `a ≥ k` of `V` times `s_k ⋯ s_{n-1}` is `-(row a of Vᵀ)`, for `V` upper triangular
with `V_aa S_aj = V_aj + V_ja`. -/
lemma row_vecMul_partialProd_gen {V S : Mat n} (hlow : ∀ a b, b < a → V a b = 0)
    (hS : ∀ a j, V a a * S a j = V a j + V j a) :
    ∀ (m k : ℕ), n - k = m → ∀ a : Fin n, k ≤ a.val →
      V a ᵥ* partialProd S k = fun j => -V j a
  | 0, k, hd, a, ha => by omega
  | m + 1, k, hd, a, ha => by
    have hk : k < n := by omega
    rw [partialProd_of_lt _ hk, ← vecMul_vecMul, vecMul_reflMat_simple]
    by_cases hak : a.val = k
    · have ha' : a = ⟨k, hk⟩ := Fin.ext hak
      subst ha'
      have hrow : (V ⟨k, hk⟩ - V ⟨k, hk⟩ ⟨k, hk⟩ • fun j => S ⟨k, hk⟩ j) = fun j => -V j ⟨k, hk⟩ := by
        ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hS]; ring
      rw [hrow]
      refine vecMul_partialProd_of_support _ m (k + 1) (by omega) _ fun j hj => ?_
      simp [hlow j ⟨k, hk⟩ (by simp [Fin.lt_def]; omega)]
    · have hlt : (⟨k, hk⟩ : Fin n) < a := by simp [Fin.lt_def]; omega
      rw [hlow a ⟨k, hk⟩ hlt, zero_smul, sub_zero]
      exact row_vecMul_partialProd_gen hlow hS m (k + 1) (by omega) a (by omega)

/-- `V (s_1 ⋯ s_n) = -Vᵀ` for `V` upper triangular with `V_aa S_aj = V_aj + V_ja`. -/
theorem mul_reflProd_simple_gen {V S : Mat n} (hlow : ∀ a b, b < a → V a b = 0)
    (hS : ∀ a j, V a a * S a j = V a j + V j a) : V * reflProd S simple = -Vᵀ := by
  ext a j
  have := congrFun (row_vecMul_partialProd_gen hlow hS n 0 (by omega) a (Nat.zero_le _)) j
  rw [partialProd_zero] at this
  simpa [mul_apply, vecMul, dotProduct] using this

/-- **The Coxeter element of an upper labelled skew-symmetrizable `B⁰`** is `Φ = -U₀⁻¹U₀ᵀ`: `U₀ Φ = -U₀ᵀ`, where
`Φ = coxeter B⁰` is the product of the simple reflections of `cartan B⁰` (integral by definition). -/
theorem companionS_mul_coxeter (h : IsSymz d B) (hup : UpperLabelled B) :
    companionS d B * coxeter B = -(companionS d B)ᵀ := by
  unfold coxeter
  refine mul_reflProd_simple_gen (companionS_lower d B) fun a j => ?_
  rw [companionS_diag]
  have := congrFun (congrFun (symz_eq_companionS_add h hup) a) j
  simpa [symz] using this

/-- `Φᵀ U₀ Φ = U₀`. -/
theorem coxeterS_preserves (h : IsSymz d B) (hup : UpperLabelled B) :
    (coxeter B)ᵀ * companionS d B * coxeter B = companionS d B :=
  coxeter_preserves (companionS_mul_coxeter h hup)

/-! ### Nakanishi–Zelevinsky -/

/-- **`D B_t = C_tᵀ (D B⁰) C_t`** for every seed of the principal-coefficient pattern of a skew-symmetrizable `B⁰`
([NZ, (1.11), (1.13)]; sign-coherence by `rootSC_of_isSymz`). -/
theorem exchange_eq_cT_mul_mul_cS (h : IsSymz d B) (ks : List (Fin n)) :
    Om d (seedOf B ks).B = (seedOf B ks).Cᵀ * Om d B * (seedOf B ks).C :=
  exchange_ofS h ks fun q' _ => rootSC_of_isSymz h.1 h.2 q'

/-- `D B_t = C_tᵀ (Uᵀ - U) C_t`, in companion form. -/
theorem om_seed_eq_companionS (h : IsSymz d B) (ks : List (Fin n)) :
    Om d (seedOf B ks).B = (seedOf B ks).Cᵀ * ((companionS d B)ᵀ - companionS d B) * (seedOf B ks).C := by
  rw [exchange_eq_cT_mul_mul_cS h, transpose_sub_companionS h]

end QuiverMutation.Skew
