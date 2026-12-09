import QuiverMutation.FPSTDec.GridQuiver
import QuiverMutation.FPST.Topology

/-!
# The rank of the square grid: `rank B₀ = μ - gcd(a, b) + 1`

Notes: `docs/formalization-survey/agents/FPDEC.md` (FPDEC2, step 3); P1-PROOF §4 (Chebyshev polynomials).

`Hq q` is the adjacency matrix of the path on `q` vertices and `Pm q i` the strip propagation (`Pm q i = Q_i(Hq q)`,
`Q_0 = 0`, `Q_1 = 1`, `Q_{i+2} = t Q_{i+1} - Q_i`). A kernel vector of the grid quiver is determined by its first row
`y`, its `i`-th row is `Pm q i *ᵥ y`, and the boundary condition is `Pm q (p + 1) *ᵥ y = 0` (`ker_equiv`).
`Pm q (q + 1) = 0` and `Pm q (q + 1 + i) = Pm q i * (-Pm q q)` with `Pm q q` invertible; with the transpose symmetry
this gives the Euclidean algorithm for the nullity.

* **`rankQ_grid`**: `FPST.rankQ (gridBs p q 0) = p * q + 1 - gcd (p + 1) (q + 1)`.
-/

namespace QuiverMutation.FPSTDec.Scr2

open Matrix Finset QuiverMutation

/-- The path adjacency matrix. -/
def Hq (q : ℕ) : Matrix (Fin q) (Fin q) ℚ := fun j j' => if j.val + 1 = j'.val ∨ j'.val + 1 = j.val then 1 else 0

/-- Strip propagation (Chebyshev polynomials in `Hq q`). -/
def Pm (q : ℕ) : ℕ → Matrix (Fin q) (Fin q) ℚ
  | 0 => 0
  | 1 => 1
  | i + 2 => Hq q * Pm q (i + 1) - Pm q i

section cheb

variable (q : ℕ)

lemma Pm_succ_succ (i : ℕ) : Pm q (i + 2) = Hq q * Pm q (i + 1) - Pm q i := rfl

lemma Pm_comm_H : ∀ i, Hq q * Pm q i = Pm q i * Hq q
  | 0 => by simp [Pm]
  | 1 => by simp [Pm]
  | i + 2 => by
    rw [Pm_succ_succ, Matrix.mul_sub, Matrix.sub_mul, Pm_comm_H i]
    congr 1
    rw [Pm_comm_H (i + 1), ← Matrix.mul_assoc, Pm_comm_H (i + 1)]

lemma Pm_comm (i : ℕ) : ∀ k, Pm q i * Pm q k = Pm q k * Pm q i
  | 0 => by simp [Pm]
  | 1 => by simp [Pm]
  | k + 2 => by
    rw [Pm_succ_succ, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Pm_comm_H q i,
      Matrix.mul_assoc, Pm_comm i (k + 1), Pm_comm i k, Matrix.mul_assoc]

/-- Column `0` of `Pm q (k + 1)` is the `k`-th unit vector. -/
lemma Pm_col0 (hq : 0 < q) : ∀ k, k ≤ q → ∀ j : Fin q, Pm q (k + 1) j ⟨0, hq⟩ = if j.val = k then 1 else 0
  | 0, _, j => by simp [Pm, Matrix.one_apply, Fin.ext_iff]
  | 1, hk, j => by
    rw [show (1 : ℕ) + 1 = 0 + 2 from rfl, Pm_succ_succ]
    simp only [Pm, Matrix.mul_one, Matrix.sub_apply, Matrix.zero_apply, sub_zero, Hq, Fin.val_mk]
    split_ifs <;> first | omega | (trace_state; sorry)
  | k + 2, hk, j => by
    rw [Pm_succ_succ, Matrix.sub_apply, Matrix.mul_apply]
    have h1 : ∀ l : Fin q, Hq q j l * Pm q (k + 2) l ⟨0, hq⟩ =
        if l.val = k + 1 then Hq q j l else 0 := fun l => by
      rw [Pm_col0 hq (k + 1) (by omega) l]; split_ifs <;> simp
    simp only [h1]
    rw [Pm_col0 hq k (by omega) j]
    rcases Nat.lt_or_ge (k + 1) q with hk1 | hk1
    · have e : ∀ l : Fin q, (l.val = k + 1) ↔ l = ⟨k + 1, hk1⟩ :=
        fun l => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
      simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true, Hq, Fin.val_mk]
      split_ifs <;> first | omega | (trace_state; sorry)
    · rw [Finset.sum_eq_zero (fun l _ => by rw [if_neg (by omega)])]
      split_ifs <;> first | omega | (trace_state; sorry)

end cheb
end QuiverMutation.FPSTDec
