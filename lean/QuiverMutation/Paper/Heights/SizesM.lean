import QuiverMutation.Paper.Heights.SizesC
import QuiverMutation.Paper.Order.Pencil

/-!
# Paper §6.2, Lemma 6.2(c) for `adj M(ρ)`, and the full Lemma 6.2(c)

* `aeval_fU`: `f_U(r) = det(U + rUᵀ)` in every commutative ring.
* `fU_root_ne_zero`, `fU_root_inv`: `f_U` is palindromic (`tⁿf(1/t) = f(t)`), so `1/ρ'` is a root with `ρ'`.
* `aeval_invPoly`: `H = -divX f` satisfies `ρ' H(ρ') = 1` at every root (`f(0) = det U = 1`), so the Laurent entries
  `±b(-ρ)^k` of `M(ρ)` are integer polynomial expressions in `ρ`.
* `isSmall_adjM`: every entry of `adj M(ρ)` satisfies the hypothesis of Lemma 6.2(b).
* `Paper.lemma_6_2_c`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n : ℕ}

/-! ### `f_U` at a point; palindromy -/

lemma aeval_fU {R : Type*} [CommRing R] (U : Mat n) (r : R) :
    aeval r (fU U) = (U.map (algebraMap ℤ R) + r • (U.map (algebraMap ℤ R))ᵀ).det := by
  set φ : ℤ[X] →+* R := ((aeval r : ℤ[X] →ₐ[ℤ] R) : ℤ[X] →+* R)
  have h : φ (fU U) = (φ.mapMatrix (CM U + (X : ℤ[X]) • CM Uᵀ)).det := RingHom.map_det φ _
  have h2 : φ.mapMatrix (CM U + (X : ℤ[X]) • CM Uᵀ) =
      U.map (algebraMap ℤ R) + r • (U.map (algebraMap ℤ R))ᵀ := by
    ext i j; simp [φ, CM]
  rw [h2] at h
  simpa [φ] using h

lemma fU_root_ne_zero {K : Type*} [Field K] {U : Mat n} (hU : IsUnitri U) {z : K}
    (hz : aeval z (fU U) = 0) : z ≠ 0 := by
  rintro rfl
  rw [aeval_fU, zero_smul, add_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_unitri hU,
    map_one] at hz
  exact one_ne_zero hz

lemma fU_root_inv {K : Type*} [Field K] {U : Mat n} (hU : IsUnitri U) {z : K}
    (hz : aeval z (fU U) = 0) : aeval z⁻¹ (fU U) = 0 := by
  have hz0 := fU_root_ne_zero hU hz
  rw [aeval_fU] at hz ⊢
  set UK := U.map (algebraMap ℤ K)
  have h1 : UK + z⁻¹ • UKᵀ = z⁻¹ • (UK + z • UKᵀ)ᵀ := by
    rw [transpose_add, transpose_smul, transpose_transpose, smul_add, smul_smul, inv_mul_cancel₀ hz0,
      one_smul, add_comm]
  rw [h1, det_smul, det_transpose, hz, mul_zero]

/-! ### `1/ρ` as a polynomial in `ρ` -/

/-- `H = -divX f`, so that `ρ' H(ρ') = 1` at every root `ρ'` of `f = f_U` (`f(0) = 1`). -/
noncomputable def invPoly (U : Mat n) : ℤ[X] := -(fU U).divX

lemma fU_coeff_zero {U : Mat n} (hU : IsUnitri U) : (fU U).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, fU, ← coe_evalRingHom, RingHom.map_det]
  have : (evalRingHom (0 : ℤ)).mapMatrix ((Polynomial.C : ℤ →+* ℤ[X]).mapMatrix U +
      (X : ℤ[X]) • (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix Uᵀ) = U := by
    ext i j; simp
  rw [this, det_unitri hU]

lemma aeval_invPoly {K : Type*} [Field K] {U : Mat n} (hU : IsUnitri U) {z : K}
    (hz : aeval z (fU U) = 0) : aeval z (invPoly U) = z⁻¹ := by
  have hz0 := fU_root_ne_zero hU hz
  have h := X_mul_divX_add (fU U)
  rw [fU_coeff_zero hU, map_one] at h
  have h3 := congrArg (aeval z) h
  simp only [map_add, map_mul, aeval_X, map_one] at h3
  rw [hz] at h3
  rw [invPoly, map_neg]
  exact (inv_eq_of_mul_eq_one_right (by linear_combination (-1 : K) * h3 : z * -aeval z (fU U).divX = 1)).symm

/-- The polynomial for `(-t)^e`, `e ∈ ℤ`: `(-X)^e` for `e ≥ 0` and `(-H)^{-e}` for `e < 0`. -/
noncomputable def pw (U : Mat n) (e : ℤ) : ℤ[X] :=
  if 0 ≤ e then (-X) ^ e.toNat else (-invPoly U) ^ (-e).toNat

lemma aeval_pw {K : Type*} [Field K] {U : Mat n} (hU : IsUnitri U) {z : K} (hz : aeval z (fU U) = 0)
    (e : ℤ) : aeval z (pw U e) = (-z) ^ e := by
  unfold pw
  split_ifs with he
  · rw [map_pow, map_neg, aeval_X, ← zpow_natCast, Int.toNat_of_nonneg he]
  · rw [map_pow, map_neg, aeval_invPoly hU hz]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, e = -(m : ℤ) := ⟨(-e).toNat, by omega⟩
    rw [hm, neg_neg, Int.toNat_natCast, _root_.zpow_neg, zpow_natCast, ← inv_pow, inv_neg]

/-! ### The pencil over any field -/

/-- `M(z)` of (4.1) over a field `K` (for `K = ℝ` this is `pencilM`). -/
noncomputable def pencilK {K : Type*} [Field K] (B : Mat n) (k : Fin n → Fin n → ℤ) (z : K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 1 + z
    else if 0 < B i j then -(B i j : K) * (-z) ^ k i j
    else if B i j < 0 then (B j i : K) * (-z) ^ (1 - k j i)
    else 0

lemma pencilK_real (B : Mat n) (k : Fin n → Fin n → ℤ) (t : ℝ) : pencilK B k t = pencilM B k t := rfl

/-- The integer polynomial matrix whose value at every root `ρ'` of `f_U` is `M(ρ')`. -/
noncomputable def MPoly (U B : Mat n) (k : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  fun i j => if i = j then 1 + X
    else if 0 < B i j then -C (B i j) * pw U (k i j)
    else if B i j < 0 then C (B j i) * pw U (1 - k j i)
    else 0

lemma mapMatrix_MPoly {K : Type*} [Field K] {U : Mat n} (hU : IsUnitri U) {z : K}
    (hz : aeval z (fU U) = 0) (B : Mat n) (k : Fin n → Fin n → ℤ) :
    ((aeval z : ℤ[X] →ₐ[ℤ] K) : ℤ[X] →+* K).mapMatrix (MPoly U B k) = pencilK B k z := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, MPoly, pencilK]
  split_ifs <;> simp [aeval_pw hU hz]

lemma aeval_adj_MPoly {K : Type*} [Field K] {U : Mat n} (hU : IsUnitri U) {z : K}
    (hz : aeval z (fU U) = 0) (B : Mat n) (k : Fin n → Fin n → ℤ) (i j : Fin n) :
    aeval z (adjugate (MPoly U B k) i j) = adjugate (pencilK B k z) i j := by
  rw [← mapMatrix_MPoly hU hz, ← RingHom.map_adjugate]
  rfl

/-! ### Bounds -/

lemma zpow_le_of_abs {x D : ℝ} (hx : 0 < x) (hxD : x ≤ D) (hxD' : x⁻¹ ≤ D) {e : ℤ} {N : ℕ}
    (he : |e| ≤ N) : x ^ e ≤ D ^ N := by
  have hD1 : 1 ≤ D ∨ True := Or.inr trivial
  have hD : 0 < D := hx.trans_le hxD
  have hD1' : 1 ≤ D := by
    by_contra h; push Not at h
    have : 1 < x⁻¹ := by
      rw [lt_inv_comm₀ one_pos hx, inv_one]; linarith
    linarith
  rcases le_or_gt 0 e with h0 | h0
  · lift e to ℕ using h0
    rw [zpow_natCast]
    calc x ^ e ≤ D ^ e := pow_le_pow_left₀ hx.le hxD e
      _ ≤ D ^ N := pow_le_pow_right₀ hD1' (by rw [abs_of_nonneg (by positivity)] at he; exact_mod_cast he)
  · have hm : e = -((-e).toNat : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [hm, _root_.zpow_neg, zpow_natCast, ← inv_pow]
    calc x⁻¹ ^ (-e).toNat ≤ D ^ (-e).toNat := pow_le_pow_left₀ (by positivity) hxD' _
      _ ≤ D ^ N := pow_le_pow_right₀ hD1' (by rw [abs_of_neg h0] at he; omega)

lemma adjM_bound_le {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D) :
    n.factorial * (D ^ n) ^ n ≤ (n * D) ^ (2 * n ^ 2) := by
  have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h3 : n ^ n ≤ n ^ (n ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h4 : 1 ≤ n * D := Nat.mul_pos (by omega) (by omega)
  calc n.factorial * (D ^ n) ^ n ≤ n ^ (n ^ 2) * D ^ (n ^ 2) := by
        rw [← pow_mul, show n * n = n ^ 2 by ring]; gcongr; exact h1.trans h3
    _ = (n * D) ^ (n ^ 2) := by rw [mul_pow]
    _ ≤ (n * D) ^ (2 * n ^ 2) := Nat.pow_le_pow_right h4 (by nlinarith)

open Plane.Laurent in
/-- **Lemma 6.2(c), last claim**: every entry of `adj M(ρ)` (the matrix (4.1) with the exponents `k_ij` of
Lemma 4.3) satisfies the hypothesis of Lemma 6.2(b), for `f = f_U`, `U` the companion in any order, and `ρ` any real
root of `f`. -/
theorem isSmall_adjM {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (o : Equiv.Perm (Fin (m + 1))) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) (hn : 2 ≤ m + 1) {ρ : ℝ}
    (hρ : (realP (fU (companionAt B o))).IsRoot ρ) (i j : Fin (m + 1)) :
    IsSmallExpr (fU (companionAt B o)) (Hn (m + 1) β) ρ (adjugate (pencilM B (coeff B) ρ) i j) := by
  set U := companionAt B o
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hUβ : ∀ a b, a ≠ b → |U a b| ≤ β := fun a b hab => by
    simp only [U, companionAt, companion, relabel, submatrix_apply]
    rw [if_neg hab]
    split_ifs
    · rw [abs_neg]; exact hβ _ _
    · simp
  have hk := (lemma_4_3 hB hconn).2.2.1
  set D := Dn (m + 1) β
  have hD2 := two_le_Dn (m + 1) β
  refine ⟨adjugate (MPoly U B (coeff B)) i j, ?_, fun z hz => ?_⟩
  · rw [aeval_adj_MPoly hU ((realP_isRoot_iff _ _).1 hρ)]; rfl
  · have hz' : aeval z (fU U) = 0 := (isRoot_map_iff_aeval _ _).1 hz
    rw [aeval_adj_MPoly hU hz']
    have hz0 := fU_root_ne_zero hU hz'
    have hzD : ‖z‖ ≤ D := roots_le_D hU hUβ hz
    have hzD' : ‖z‖⁻¹ ≤ D := by
      rw [← norm_inv]
      exact roots_le_D hU hUβ ((isRoot_map_iff_aeval _ _).2 (fU_root_inv hU hz'))
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ (m + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ D))
    have hβD : (β : ℝ) ≤ D := by
      have : β < D := by
        show β < (m + 1).factorial * (β + 2) ^ (m + 1) + 1
        have : β + 2 ≤ (β + 2) ^ (m + 1) := Nat.le_self_pow (by omega) _
        have : 1 ≤ (m + 1).factorial := Nat.factorial_pos _
        nlinarith
      exact_mod_cast this.le
    have hent : ∀ a b, ‖pencilK B (coeff B) z a b‖ ≤ (D : ℝ) ^ (m + 1) := by
      intro a b
      have hpow : ∀ e : ℤ, |e| ≤ (m : ℤ) → ‖(-z) ^ e‖ ≤ (D : ℝ) ^ m := fun e he => by
        rw [norm_zpow, norm_neg]
        exact zpow_le_of_abs hzpos hzD hzD' (by exact_mod_cast he)
      have hDm : (D : ℝ) ^ m * D = (D : ℝ) ^ (m + 1) := by rw [pow_succ]
      simp only [pencilK]
      split_ifs with h1 h2 h3
      · calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 + D := by rw [norm_one]; linarith
          _ ≤ (D : ℝ) ^ (m + 1) := by
            have h2D : (2 : ℝ) ≤ D := by exact_mod_cast hD2
            calc (1 : ℝ) + D ≤ (D : ℝ) ^ 2 := by nlinarith
              _ ≤ (D : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      · rw [norm_mul, norm_neg, Complex.norm_intCast]
        have hb : |(B a b : ℝ)| ≤ D := by
          rw [← Int.cast_abs]; exact (by exact_mod_cast hβ a b : ((|B a b| : ℤ) : ℝ) ≤ β).trans hβD
        have he := hk a b h2
        calc |(B a b : ℝ)| * ‖(-z) ^ coeff B a b‖ ≤ D * D ^ m :=
              mul_le_mul hb (hpow _ (by push_cast at he; omega)) (norm_nonneg _) (by positivity)
          _ = (D : ℝ) ^ (m + 1) := by rw [mul_comm, hDm]
      · rw [norm_mul, Complex.norm_intCast]
        have hb : |(B b a : ℝ)| ≤ D := by
          rw [← Int.cast_abs]; exact (by exact_mod_cast hβ b a : ((|B b a| : ℤ) : ℝ) ≤ β).trans hβD
        have hba : 0 < B b a := by have := hB a b; omega
        have he := hk b a hba
        calc |(B b a : ℝ)| * ‖(-z) ^ (1 - coeff B b a)‖ ≤ D * D ^ m :=
              mul_le_mul hb (hpow _ (by push_cast at he; rw [abs_le] at he ⊢; omega)) (norm_nonneg _)
                (by positivity)
          _ = (D : ℝ) ^ (m + 1) := by rw [mul_comm, hDm]
      · simp only [norm_zero]; positivity
    refine (norm_adjugate_le hD1 hent i j).trans ?_
    have := adjM_bound_le (n := m + 1) hn hD2
    unfold Hn
    exact_mod_cast this

/-! ### Lemma 6.2(c) -/

/-- Lemma 6.2(c) in the frame setting (all claims except the one on `adj M(ρ)`): `ρ - 1 ≥ 𝓗^{1-n}`; every entry
of `K(U)`, and of `K(E')` for every Euler matrix `E'` reached from `E` by reflections at sinks and sources (the
matrix `(χ_E(f_{π a}, f_{π b}))_{a,b}` of a simple basis `f`, in any order `π` of its vectors), satisfies the
hypothesis of (b). -/
theorem lemma_6_2_c_frame {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ} (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) :
    (Hn n β : ℝ) ^ (1 - (n : ℤ)) ≤ ρ - 1 ∧
    (∀ i j, IsSmallExpr (fU U) (Hn n β) ρ (KU U ρ i j)) ∧
    (∀ f : Fin n → Vec n, IsSimpleBasis Q f → ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n),
      IsSmallExpr (fU U) (Hn n β) ρ (KU (gram (companion Q) (f ∘ π)) ρ i j)) := by
  have hn := h6.stand.two_le
  have hD2 := two_le_Dn n β
  have hroots : ∀ z : ℂ, ((fU U).map (algebraMap ℤ ℂ)).IsRoot z → ‖z‖ ≤ Dn n β :=
    fun z hz => roots_le_D h6.unitri hβ hz
  refine ⟨rho_sub_one_ge_H h6 hβ hρ, fun i j => ?_, fun f hf π i j => ?_⟩
  · refine isSmall_KU hn hD2 hroots (fun a b => ?_) ρ i j
    by_cases hab : a = b
    · subst hab; rw [h6.unitri.diag a]; simp; exact_mod_cast (by omega : 1 ≤ Dn n β)
    · exact (hβ a b hab).trans (by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self β)
        (by unfold Dn; have : β + 2 ≤ (β + 2) ^ n := Nat.le_self_pow (by omega) _
            have : 1 ≤ n.factorial := Nat.factorial_pos _
            nlinarith)).le)
  · exact isSmall_KU hn hD2 hroots (fun a b => simpleBasis_arrows_le_D h6 hβ hf (π a) (π b)) ρ i j

open Plane.Laurent in
/-- **Lemma 6.2(c) (lem:sizes).** In the setting of §6 (`B` connected with entries bounded by `β`, `U` the companion
in an order `o` that has a frame `(E, L)` with `E` connected and `G_E` indefinite, `f = f_U`, `ρ` its largest real
root): `ρ - 1 ≥ 𝓗^{1-n}`, and every entry of `K(U)`, and of `K(E')` for every Euler matrix `E'` reached from `E` by
reflections at sinks and sources, satisfies the hypothesis of (b). The same holds for the entries of `adj M(ρ)`
(the matrix (4.1) with the exponents of Lemma 4.3). -/
theorem lemma_6_2_c {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    {o : Equiv.Perm (Fin (m + 1))} {Q L : Mat (m + 1)} (h6 : Setting6 (companionAt B o) Q L) {β : ℕ}
    (hβ : ∀ i j, |B i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU (companionAt B o)) ρ) :
    (Hn (m + 1) β : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) ≤ ρ - 1 ∧
    (∀ i j, IsSmallExpr (fU (companionAt B o)) (Hn (m + 1) β) ρ (KU (companionAt B o) ρ i j)) ∧
    (∀ f : Fin (m + 1) → Vec (m + 1), IsSimpleBasis Q f → ∀ (π : Equiv.Perm (Fin (m + 1))) (i j : Fin (m + 1)),
      IsSmallExpr (fU (companionAt B o)) (Hn (m + 1) β) ρ (KU (gram (companion Q) (f ∘ π)) ρ i j)) ∧
    (∀ i j, IsSmallExpr (fU (companionAt B o)) (Hn (m + 1) β) ρ (adjugate (pencilM B (coeff B) ρ) i j)) := by
  have hUβ : ∀ a b, a ≠ b → |companionAt B o a b| ≤ β := fun a b hab => by
    simp only [companionAt, companion, relabel, submatrix_apply]
    rw [if_neg hab]
    split_ifs
    · rw [abs_neg]; exact hβ _ _
    · simp
  obtain ⟨h1, h2, h3⟩ := lemma_6_2_c_frame h6 hUβ hρ
  exact ⟨h1, h2, h3, isSmall_adjM hB hconn o hβ h6.stand.two_le hρ.1⟩

end QuiverMutation.Paper
