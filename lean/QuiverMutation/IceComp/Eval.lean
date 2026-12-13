import QuiverMutation.IceComp.Gram

/-!
# Evaluations at a block (setup for the evaluation lemma)

`docs/mutation-equivalence/orbit/ICEC-PROOF.md`, §4, formula (4.1) in integer form:
`4·E_i(z)_a = (4L+2) w_a Φ_i(z) − ũ_a Ψ4_i(z)` (`four_ev`), where `w = Dh`, `ũ = Du`,
`Φ_i(z) = Σ_{j≠i} o_ij wᵀz_j`, `Ψ4_i(z) = Σ_{j≠i} o_ij A_ij ũᵀz_j`; and the block transvections
`T_i(n)` (`tv`), which only change block `i`, compose additively (`tv_tv`) and fix block-`i` basis
vectors.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ}

/-- Vectors `V = ℤ^{8m}`. -/
abbrev Vec (m : ℕ) := Fin m × Fin 8 → ℤ

/-- `w = D h`. -/
def wv (a : Fin 8) : ℤ := eps a * hh a
/-- `ũ = D u`. -/
def ut (a : Fin 8) : ℤ := eps a * uu a

variable (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) (o : Fin m → Fin m → ℤ)

/-- The principal part `P₀` of a base matrix (independent of the data). -/
def P0 : Matrix (Fin m × Fin 8) (Fin m × Fin 8) ℤ := prin (baseM A L o 0)

lemma P0_apply (i j : Fin m) (a b : Fin 8) :
    P0 A L o (i, a) (j, b) = if i = j then 0 else o i j * eps a * eps b * Mv L (A i j) a b := rfl

/-- `E_i(z)_a = ω(e_{ia}, z)`. -/
def ev (i : Fin m) (z : Vec m) (a : Fin 8) : ℤ := omega (P0 A L o) (Pi.single (i, a) 1) z

/-- `Φ_i(z) = Σ_{j≠i} o_ij wᵀz_j`. -/
def Phi (i : Fin m) (z : Vec m) : ℤ := ∑ j, if j = i then 0 else o i j * ∑ b, wv b * z (j, b)

/-- `Ψ4_i(z) = Σ_{j≠i} o_ij A_ij ũᵀz_j` (four times `Ψ_i`). -/
def Psi4 (i : Fin m) (z : Vec m) : ℤ := ∑ j, if j = i then 0 else o i j * A i j * ∑ b, ut b * z (j, b)

lemma ev_eq (i : Fin m) (z : Vec m) (a : Fin 8) :
    ev A L o i z a = ∑ j, ∑ b, P0 A L o (i, a) (j, b) * z (j, b) := by
  unfold ev omega
  rw [single_one_dotProduct, mulVec, dotProduct, Fintype.sum_prod_type]

variable {A L}

/-- **(4.1)** in integer form. -/
theorem four_ev (hA : PairHyp A L) (i : Fin m) (z : Vec m) (a : Fin 8) :
    4 * ev A L o i z a = (4 * L + 2) * wv a * Phi o i z - ut a * Psi4 A o i z := by
  rw [ev_eq, Phi, Psi4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [P0_apply]
  · have hij : ¬ i = j := Ne.symm hj
    simp only [P0_apply, hij, if_false, hj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h4 := four_mul_Mv L (A i j) (hA.mod4 i j hij) a b
    have : 4 * (o i j * eps a * eps b * Mv L (A i j) a b * z (j, b)) =
        o i j * eps a * eps b * (4 * Mv L (A i j) a b) * z (j, b) := by ring
    rw [this, h4, M4, wv, wv, ut, ut]; ring

/-! ### Block transvections -/

variable (A L)

/-- `T_i(n) z = z + Σ_a n_a E_i(z)_a e_{ia}`. -/
def tv (i : Fin m) (n : Fin 8 → ℤ) (z : Vec m) : Vec m := fun q =>
  if q.1 = i then z q + n q.2 * ev A L o i z q.2 else z q

/-- `E_i` ignores block `i`. -/
lemma ev_update_block (i : Fin m) (z z' : Vec m) (h : ∀ q : Fin m × Fin 8, q.1 ≠ i → z' q = z q) (a : Fin 8) :
    ev A L o i z' a = ev A L o i z a := by
  rw [ev_eq, ev_eq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hj : j = i
  · subst hj; simp [P0_apply]
  · rw [h (j, b) hj]

lemma ev_tv (i : Fin m) (n : Fin 8 → ℤ) (z : Vec m) (a : Fin 8) :
    ev A L o i (tv A L o i n z) a = ev A L o i z a :=
  ev_update_block A L o i z _ (fun q hq => by simp [tv, hq]) a

lemma tv_tv (i : Fin m) (n n' : Fin 8 → ℤ) (z : Vec m) :
    tv A L o i n (tv A L o i n' z) = tv A L o i (n + n') z := by
  funext q
  simp only [tv, ev_tv, Pi.add_apply]
  split_ifs <;> ring

lemma tv_zero (i : Fin m) (z : Vec m) : tv A L o i 0 z = z := by
  funext q; simp [tv]

end IceComp
