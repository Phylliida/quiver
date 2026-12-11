import QuiverMutation.Trace
import QuiverMutation.Skew.ST.PrelimS

/-! # Integral Coxeter matrices for weighted companions -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The exchange matrix with the two valuations on each edge interchanged. -/
def dualExchangeS (B : Mat n) : Mat n := -Bᵀ

lemma companionS_eq_diagonal_mul (d : Fin n → ℤ) (B : Mat n) :
    companionS d B = diagonal d * companion B := by
  ext a b
  rw [diagonal_mul]
  by_cases he : a = b
  · simp [companionS, companion, he]
  · by_cases hl : a < b <;> simp [companionS, companion, he, hl]

lemma companion_dual_mul_diagonalS (h : IsSymz d B) :
    companion (dualExchangeS B) * diagonal d = diagonal d * companion B := by
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases he : a = b
  · simp [companion, he]
  · by_cases hl : a < b
    · simp only [companion, dualExchangeS, he, hl, if_false, if_true, neg_apply,
        transpose_apply, neg_neg]
      rw [mul_neg, h.2 a b, neg_neg, mul_comm (B b a)]
    · simp [companion, he, hl]

lemma diagonal_mul_companion_dual_transposeS (h : IsSymz d B) :
    diagonal d * (companion (dualExchangeS B))ᵀ = (companion B)ᵀ * diagonal d := by
  simpa only [transpose_mul, diagonal_transpose] using
    congrArg Matrix.transpose (companion_dual_mul_diagonalS h)

/-- The integral Coxeter matrix and its inverse in the given vertex order. -/
def coxUnitS (B : Mat n) : (Mat n)ˣ := by
  let V := dualExchangeS B
  let C := -(companionInv B * (companion V)ᵀ)
  let D := -((companionInv V)ᵀ * companion B)
  have hV : (companion V)ᵀ * (companionInv V)ᵀ = 1 := by
    rw [← transpose_mul, companionInv_mul, transpose_one]
  have hCD : C * D = 1 := by
    dsimp only [C, D]
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (companion V)ᵀ, hV,
      Matrix.one_mul, companionInv_mul]
  exact ⟨C, D, hCD, mul_eq_one_comm.1 hCD⟩

/-- An integral power of the Coxeter matrix in the given order. -/
def coxPowS (B : Mat n) (m : ℤ) : Mat n := ((coxUnitS B) ^ m : (Mat n)ˣ).val

lemma coxUnitS_val (B : Mat n) :
    (coxUnitS B).val = -(companionInv B * (companion (dualExchangeS B))ᵀ) := rfl

lemma coxUnitS_inv (B : Mat n) :
    (coxUnitS B).inv = -((companionInv (dualExchangeS B))ᵀ * companion B) := rfl

lemma companionS_mul_coxUnitS (h : IsSymz d B) :
    companionS d B * (coxUnitS B).val = -(companionS d B)ᵀ := by
  have hInv : companion B * companionInv B = 1 := mul_eq_one_comm.1 (companionInv_mul B)
  rw [coxUnitS_val, companionS_eq_diagonal_mul, transpose_mul, diagonal_transpose, Matrix.mul_neg]
  congr 1
  calc
    _ = diagonal d * ((companion B * companionInv B) * (companion (dualExchangeS B))ᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hInv, Matrix.one_mul, diagonal_mul_companion_dual_transposeS h]

lemma coxUnitS_val_eq (h : IsSymz d B) (hup : UpperLabelled B) :
    (coxUnitS B).val = coxeter B := by
  apply sub_eq_zero.mp
  apply ST.eq_zero_of_det_mul (det_companionS_ne_zero h)
  rw [Matrix.mul_sub, companionS_mul_coxUnitS h, companionS_mul_coxeter h hup, sub_self]

@[simp] lemma coxPowS_zero (B : Mat n) : coxPowS B 0 = 1 := by simp [coxPowS]

@[simp] lemma coxPowS_one (B : Mat n) : coxPowS B 1 = (coxUnitS B).val := by simp [coxPowS]

lemma coxPowS_neg_one (B : Mat n) : coxPowS B (-1) = (coxUnitS B).inv := by simp [coxPowS]

lemma coxPowS_add (B : Mat n) (a b : ℤ) : coxPowS B (a + b) = coxPowS B a * coxPowS B b := by
  simp only [coxPowS, _root_.zpow_add, Units.val_mul]

lemma coxPowS_natCast_eq (h : IsSymz d B) (hup : UpperLabelled B) (m : ℕ) :
    coxPowS B m = coxeter B ^ m := by
  simp only [coxPowS, zpow_natCast, Units.val_pow_eq_pow_val, coxUnitS_val_eq h hup]

/-- Every power of the integral Coxeter matrix preserves the weighted companion. -/
theorem coxPowS_preserves (h : IsSymz d B) (m : ℤ) :
    (coxPowS B m)ᵀ * companionS d B * coxPowS B m = companionS d B := by
  set U := companionS d B
  have hc : (coxUnitS B).valᵀ * U * (coxUnitS B).val = U :=
    coxeter_preserves (companionS_mul_coxUnitS h)
  have hci : (coxUnitS B).invᵀ * U * (coxUnitS B).inv = U := by
    let C := (coxUnitS B).val
    let Ci := (coxUnitS B).inv
    calc
      Ciᵀ * U * Ci = Ciᵀ * (Cᵀ * U * C) * Ci := by rw [hc]
      _ = (C * Ci)ᵀ * U * (C * Ci) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = U := by rw [show C * Ci = 1 from (coxUnitS B).val_inv]; simp
  have hpow (A : Mat n) (hA : Aᵀ * U * A = U) (k : ℕ) : (A ^ k)ᵀ * U * A ^ k = U := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, transpose_mul]
      calc Aᵀ * (A ^ k)ᵀ * U * (A ^ k * A) = Aᵀ * ((A ^ k)ᵀ * U * A ^ k) * A := by
            simp only [Matrix.mul_assoc]
        _ = U := by rw [ih, hA]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa only [coxPowS, zpow_natCast, Units.val_pow_eq_pow_val] using hpow _ hc k
  · rw [coxPowS, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact hpow _ hci k

/-- The Coxeter matrix in a relabelled order, computed from the exchange matrix. -/
def coxeterAtS (B : Mat n) (σ : Equiv.Perm (Fin n)) : Mat n := (coxUnitS (relabel σ B)).val

/-- A normalized projective class has Euler pairing `χ(P_i, x) = d_i x_i`. -/
def projClassS (B : Mat n) (i : Fin n) : Vec n := (companionInv (dualExchangeS B))ᵀ *ᵥ simple i

lemma companionS_transpose_mulVec_projClassS (h : IsSymz d B) (i : Fin n) :
    (companionS d B)ᵀ *ᵥ projClassS B i = d i • simple i := by
  rw [projClassS, mulVec_mulVec, companionS_eq_diagonal_mul, ← companion_dual_mul_diagonalS h,
    transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← transpose_mul, companionInv_mul,
    transpose_one, Matrix.mul_one]
  ext j
  by_cases hj : j = i
  · subst j; simp [simple, mulVec_diagonal]
  · simp [simple, mulVec_diagonal, hj]

lemma bil_projClassS (h : IsSymz d B) (i : Fin n) (x : Vec n) :
    bil (companionS d B) (projClassS B i) x = d i * x i := by
  rw [bil, dotProduct_mulVec, ← mulVec_transpose, companionS_transpose_mulVec_projClassS h,
    smul_dotProduct, smul_eq_mul]
  simp [simple, dotProduct, Pi.single_apply]

/-- A transjective class indexed by its translate and vertex. -/
def tclassS (B : Mat n) (m : ℤ) (i : Fin n) : Vec n := coxPowS B m *ᵥ projClassS B i

end QuiverMutation.SkewSel
