import QuiverMutation.FinChecks.Transport
import QuiverMutation.FinChecks.LinCert

/-!
# The amplified 14-vertex register (wiki CONSTRUCTIONS "amplified register": repeated visible eigenvalue)

`docs/kernel-descent/register14_check.py`: `P = [[0, A⊗D], [−(A⊗D)ᵀ, 0]]` with `A` of size `3 × 4` and rank 2,
`D = [[1,−1],[−1,1]]`.

* `P14_even`, `P14_one`, `budget_P14`, `qrank_P14`: even, `P𝟏 = 0`, budgets `≥ 12` at `𝟏`, rank 4 (corank 10).
* `mutateSeq_w14`: the word `1, 2, …, 14` restores `P`.
* `TM_w14`, `charpoly_M14`: on the 7-dimensional pair-constant kernel subspace the transport is `M14`, with
  characteristic polynomial `(λ+1)(λ²−398λ+1)(λ²−98λ+1)²` (the visible eigenvalue of `λ²−98λ+1` is repeated).
-/

namespace FinChecks

open QuiverMutation Matrix Polynomial

def P14 : Mat 14 := !![0, 0, 0, 0, 0, 0, 0, 0, -10, 10, 6, -6, 8, -8;
    0, 0, 0, 0, 0, 0, 0, 0, 10, -10, -6, 6, -8, 8;
    0, 0, 0, 0, 0, 0, 10, -10, 0, 0, -6, 6, -8, 8;
    0, 0, 0, 0, 0, 0, -10, 10, 0, 0, 6, -6, 8, -8;
    0, 0, 0, 0, 0, 0, -10, 10, 10, -10, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 10, -10, -10, 10, 0, 0, 0, 0;
    0, 0, -10, 10, 10, -10, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 10, -10, -10, 10, 0, 0, 0, 0, 0, 0, 0, 0;
    10, -10, 0, 0, -10, 10, 0, 0, 0, 0, 0, 0, 0, 0;
    -10, 10, 0, 0, 10, -10, 0, 0, 0, 0, 0, 0, 0, 0;
    -6, 6, 6, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    6, -6, -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -8, 8, 8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    8, -8, -8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma isSkew_P14 : IsSkew P14 := by decide +kernel

theorem P14_even (i j : Fin 14) : Even (P14 i j) := by revert i j; decide +kernel

theorem P14_one : P14 *ᵥ (fun _ => 1) = 0 := by decide +kernel

theorem budget_P14 (k : Fin 14) : 12 ≤ Tang.budget P14 (fun _ => 1) k := by revert k; decide +kernel

def P14_K : Matrix (Fin 14) (Fin 10) ℤ := !![1, 0, 1, -1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, -1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 3, -3, 4, -4;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 3, -3, 4, -4;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 5, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 5, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 5, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 5]

/-- Rank `4` over `ℚ` (corank `10`). -/
theorem qrank_P14 : qrank P14 = 4 :=
  qrank_eq P14 (by norm_num) ![0, 2, 6, 8] ![0, 2, 6, 8] (by rw [det_eq_berk]; decide +kernel)
    P14_K (by decide +kernel) ![0, 1, 2, 4, 6, 7, 8, 10, 11, 12] (by rw [det_eq_berk]; decide +kernel)

def w14 : List (Fin 14) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

theorem mutateSeq_w14 : mutateSeq w14 P14 = P14 := by decide +kernel

/-- The pair-constant subspace `u_{2e} = u_{2e+1}`. -/
def Epair14 : Matrix (Fin 14) (Fin 7) ℤ := !![1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 1]

theorem P14_Epair : P14 * Epair14 = 0 := by decide +kernel

def M14 : Matrix (Fin 7) (Fin 7) ℤ := !![-1, 0, 0, 0, 10, 6, 8;
    0, -1, 0, 10, 0, 6, 8;
    0, 0, -1, 10, 10, 0, 0;
    0, -10, -10, 199, 100, 60, 80;
    -10, 0, -10, 100, 199, 60, 80;
    -6, -6, 0, 60, 60, 71, 96;
    -8, -8, 0, 80, 80, 96, 127]

theorem TM_w14 : TM w14 P14 * Epair14 = Epair14 * M14 := by decide +kernel

theorem charpoly_M14 :
    M14.charpoly = (X + 1) * (X ^ 2 - 398 * X + 1) * (X ^ 2 - 98 * X + 1) ^ 2 := by
  rw [charpoly_eq_of_berk M14 [1, -593, 87021, -3735965, -3735965, 87021, -593, 1] (by decide +kernel)]
  simp [Finset.sum_range_succ]
  ring

end FinChecks
