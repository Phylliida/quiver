import QuiverMutation.IceComp.Eval

/-!
# Linear functionals of block vectors (bookkeeping for Lemma 4.1)

`Phi`, `Psi4` are instances of `lin c g z = Σ_j c_j Σ_b g_b z_{jb}`; this file proves linearity,
the value on a vector supported on one block, the bound `|lin c g z| ≤ Cc·Cg·‖z‖₁`, and the
decomposition `T_t(n) ζ = ζ + Δ` with `Δ` supported on block `t`.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ}

/-- `‖z‖₁`. -/
def norm1 (z : Vec m) : ℤ := ∑ q, |z q|

/-- `Σ_j c_j Σ_b g_b z_{jb}`. -/
def lin (c : Fin m → ℤ) (g : Fin 8 → ℤ) (z : Vec m) : ℤ := ∑ j, c j * ∑ b, g b * z (j, b)

/-- The vector `d` placed on block `t`. -/
def onBlock (t : Fin m) (d : Fin 8 → ℤ) : Vec m := fun q => if q.1 = t then d q.2 else 0

lemma lin_add (c : Fin m → ℤ) (g : Fin 8 → ℤ) (z z' : Vec m) : lin c g (z + z') = lin c g z + lin c g z' := by
  simp only [lin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma lin_onBlock (c : Fin m → ℤ) (g : Fin 8 → ℤ) (t : Fin m) (d : Fin 8 → ℤ) :
    lin c g (onBlock t d) = c t * ∑ b, g b * d b := by
  unfold lin onBlock
  rw [Finset.sum_eq_single t]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma norm1_eq (z : Vec m) : norm1 z = ∑ j, ∑ b, |z (j, b)| := by
  rw [norm1, Fintype.sum_prod_type]

lemma abs_lin_le {c : Fin m → ℤ} {g : Fin 8 → ℤ} {Cc Cg : ℤ} (hc : ∀ j, |c j| ≤ Cc) (hg : ∀ b, |g b| ≤ Cg)
    (z : Vec m) : |lin c g z| ≤ Cc * Cg * norm1 z := by
  have hCg : 0 ≤ Cg := le_trans (abs_nonneg _) (hg 0)
  rw [lin, norm1_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, Finset.mul_sum]
  have hinner : |∑ b, g b * z (j, b)| ≤ ∑ b, Cg * |z (j, b)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg b) (abs_nonneg _))
  calc |c j| * |∑ b, g b * z (j, b)| ≤ Cc * ∑ b, Cg * |z (j, b)| :=
        mul_le_mul (hc j) hinner (abs_nonneg _) (le_trans (abs_nonneg _) (hc j))
    _ = ∑ b, Cc * Cg * |z (j, b)| := by rw [Finset.mul_sum]; simp only [mul_assoc]

lemma norm1_add_le (z z' : Vec m) : norm1 (z + z') ≤ norm1 z + norm1 z' := by
  rw [norm1, norm1, norm1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => abs_add_le _ _

lemma norm1_onBlock (t : Fin m) (d : Fin 8 → ℤ) : norm1 (onBlock t d : Vec m) = ∑ b, |d b| := by
  rw [norm1_eq, Finset.sum_eq_single t]
  · simp [onBlock]
  · intro j _ hj; simp [onBlock, hj]
  · simp

lemma norm1_single (q : Fin m × Fin 8) : norm1 (Pi.single q 1 : Vec m) = 1 := by
  rw [norm1, Finset.sum_eq_single q]
  · simp
  · intro r _ hr; simp [Pi.single_apply, hr]
  · simp

variable (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) (o : Fin m → Fin m → ℤ)

/-- Coefficients of `Φ_i`. -/
def cPhi (i : Fin m) : Fin m → ℤ := fun j => if j = i then 0 else o i j
/-- Coefficients of `Ψ4_i`. -/
def cPsi (i : Fin m) : Fin m → ℤ := fun j => if j = i then 0 else o i j * A i j

lemma Phi_eq_lin (i : Fin m) (z : Vec m) : Phi o i z = lin (cPhi o i) wv z := by
  unfold Phi lin cPhi
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma Psi4_eq_lin (i : Fin m) (z : Vec m) : Psi4 A o i z = lin (cPsi A o i) ut z := by
  unfold Psi4 lin cPsi
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- `T_t(n) ζ = ζ + Δ`, `Δ` on block `t`. -/
lemma tv_eq_add (t : Fin m) (n : Fin 8 → ℤ) (z : Vec m) :
    tv A L o t n z = z + onBlock t (fun b => n b * ev A L o t z b) := by
  funext q; simp only [tv, onBlock, Pi.add_apply]; split_ifs <;> simp

end IceComp
