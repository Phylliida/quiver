import QuiverMutation.DyadicDescent.Sound

/-!
# Ordered bases for the exact on-wall algorithm

The state stores actual integral columns in input coordinates, indexed by permanent
labels, and the order of those labels. No rounding or strictly positive height is
required. `Act` records a signed exchange or a complete contact-two division.
`Basis.Inv` is independent of the height: the slot Gram matrix stays triangular,
and the original columns are real roots in the new basis. The proof uses the
pair algebra in `DyadicDescent`, NOT the positivity assumptions of `reduceD`.
-/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ}

structure Basis (n : ℕ) where
  order : Equiv.Perm (Fin n)
  X : Fin n → Vec n

def Basis.slots (b : Basis n) (i : Fin n) := b.X (b.order i)

def Basis.contact (b : Basis n) (U : Mat n) (i j : Fin n) : ℤ :=
  bil (U + Uᵀ) (b.X i) (b.X j)

lemma Basis.symm (b : Basis n) (U : Mat n) (i j : Fin n) :
    b.contact U i j = b.contact U j i := bilS_comm _ _ _

structure Basis.Inv (U : Mat n) (b : Basis n) : Prop where
  tri : IsUnitri (gramM U b.slots)
  frame : ∃ L : Mat n, colMat b.slots * L = 1 ∧
    ∀ k, IsRealRoot ((colMat b.slots)ᵀ * (U + Uᵀ) * colMat b.slots) (L *ᵥ simple k)

/-- `neg` tells which columns to negate. In the solver zero is kept, not negated. -/
def orient (neg : Fin n → Bool) : Basis n :=
  ⟨1, fun i => (if neg i then (-1 : ℤ) else 1) • simple i⟩

theorem inv_orient {U : Mat n} (hU : IsUnitri U) (neg : Fin n → Bool) :
    Basis.Inv U (orient neg) := by
  let e : Fin n → ℤ := fun i => if neg i then -1 else 1
  have esq (i) : e i * e i = 1 := by unfold e; split <;> norm_num
  let F : Fin n → Vec n := fun i => e i • simple i
  have hg (i j) : gramM U F i j = e i * e j * U i j := bil_smul_simple _ _ _ _ _
  have ht : IsUnitri (gramM U F) :=
    ⟨fun i => by rw [hg, esq, hU.diag, mul_one], fun i j h => by rw [hg, hU.lower i j h, mul_zero]⟩
  refine ⟨ht, colMat F, ?_, ?_⟩
  · change colMat F * colMat F = 1
    apply mat_eq_of_cols; intro i
    rw [← mulVec_mulVec, colMat_mulVec_simple]
    change colMat F *ᵥ (e i • simple i) = _
    rw [mulVec_smul, colMat_mulVec_simple, Matrix.one_mulVec]
    change e i • (e i • simple i) = _
    rw [smul_smul, esq, one_smul]
  · intro i
    rw [colMat_mulVec_simple]
    change IsRealRoot ((colMat F)ᵀ * (U + Uᵀ) * colMat F) (e i • simple i)
    unfold e; split
    · rw [neg_one_smul]; exact (IsRealRoot.simple i).neg (cartanLike_slot ht)
    · rw [one_smul]; exact .simple _

/-- The `jump` constructor stores the actual Euclidean quotient (possibly one). -/
inductive Act where
  | sub
  | flip
  | jump (k : ℕ)

/-- Coefficients `(p,q,r,s)` in permanent label order and the new contact. -/
def Act.coeffs (c : ℤ) : Act → ℤ × ℤ × ℤ × ℤ × ℤ
  | .sub => (1, 0, -c, 1, -c)
  | .flip => (1, 0, c, -1, c)
  | .jump k => (k+1, -(k:ℤ), -(k:ℤ)-2, k+1, -2)

def Act.Legal (c : ℤ) : Act → Prop
  | .sub => True
  | .flip => 3 ≤ c
  | .jump k => c = 2 ∧ 1 ≤ k

/-- The old pair lemmas only need *some* strict nonnegative integer pair
producing these coefficients. This has no connection with the actual heights. -/
lemma Act.witness {c : ℤ} {m : Act} (ok : m.Legal c) :
    ∃ a b : ℤ, 0 ≤ a ∧ a < b ∧ crossCoeffs a b c = m.coeffs c := by
  cases m with
  | sub => exact ⟨0, 1, by decide, by decide, by simp [crossCoeffs, Act.coeffs]⟩
  | flip =>
    change 3 ≤ c at ok
    exact ⟨1, 2, by decide, by decide, by simp [crossCoeffs, Act.coeffs, show ¬ 2 > c by omega]⟩
  | jump k =>
    change c = 2 ∧ 1 ≤ k at ok
    obtain ⟨rfl, hk⟩ := ok
    -- Choose denominator k+1 and numerator k*(k+1)+1, also for k=1.
    let d : ℤ := (k:ℤ)+1
    let a : ℤ := (k:ℤ)*d+1
    have hd : 1 < d := by unfold d; omega
    have hda : d < a := by unfold a; nlinarith [show (1:ℤ) ≤ k by omega]
    have he : a / d = k := by
      apply le_antisymm
      · have h : a / d < (k:ℤ)+1 := (Int.ediv_lt_iff_lt_mul (by omega : 0 < d)).2 (by unfold a; nlinarith)
        omega
      · apply (Int.le_ediv_iff_mul_le (by omega : 0 < d)).2; unfold a; omega
    refine ⟨a, a+d, by omega, by omega, ?_⟩
    simp [crossCoeffs, Act.coeffs, show a+d < 2*a by omega, he]

/-- Swap the positions of `x,y` and apply the two-row operation to the label columns. -/
def Basis.perform (b : Basis n) (U : Mat n) (x y : Fin n) (m : Act) : Basis n :=
  let co := m.coeffs (b.contact U x y)
  ⟨b.order.trans (Equiv.swap x y), crossT b.X x y co.1 co.2.1 co.2.2.1 co.2.2.2.1⟩

end QuiverMutation.Plane
