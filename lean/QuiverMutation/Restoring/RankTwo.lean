import QuiverMutation.Restoring.Moves
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank-two skew matrices: the zero pattern is an equivalence relation (RESTO, T6 input)

* `det_skew4`: the determinant of a `4 × 4` skew matrix is the square of its Pfaffian.
* `pf_identity`: for a skew integer matrix of rank `≤ 2`, `b_ij b_kl − b_ik b_jl + b_il b_jk = 0` for all
  `i j k l` (the `4 × 4` Pfaffians vanish).
* `zero_trans`: if row `j` is nonzero, `b_ij = 0` and `b_jk = 0` give `b_ik = 0`.
* `rank_mutate`, `rank_mutateSeq`: mutation preserves the rank (`μ_k B = Fᵀ B F` with `F² = 1`).
* `row_ne_zero_of_strict`: every matrix mutation-reachable from a strict source has no zero row.
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ}

/-- The determinant of a `4 × 4` skew matrix is the square of its Pfaffian. -/
theorem det_skew4 (N : Matrix (Fin 4) (Fin 4) ℤ) (hN : ∀ a b, N b a = -N a b) :
    N.det = (N 0 1 * N 2 3 - N 0 2 * N 1 3 + N 0 3 * N 1 2) ^ 2 := by
  have hd : ∀ a, N a a = 0 := fun a => by have := hN a a; omega
  have h10 := hN 0 1; have h20 := hN 0 2; have h30 := hN 0 3
  have h21 := hN 1 2; have h31 := hN 1 3; have h32 := hN 2 3
  have e : N = !![0, N 0 1, N 0 2, N 0 3; -N 0 1, 0, N 1 2, N 1 3; -N 0 2, -N 1 2, 0, N 2 3;
      -N 0 3, -N 1 3, -N 2 3, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hd, h10, h20, h30, h21, h31, h32]
  rw [e]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- A square integer matrix with nonzero determinant has full rank. -/
lemma rank_eq_of_det_ne_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (h : M.det ≠ 0) : M.rank = m := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    exact h (det_eq_zero_of_mulVec hx hne)
  rw [Matrix.rank, (LinearEquiv.ofInjective _ hinj).finrank_eq.symm, Module.finrank_fin_fun]

/-- **Vanishing `4 × 4` Pfaffians** for skew integer matrices of rank `≤ 2`. -/
theorem pf_identity {B : Mat n} (hs : IsSkew B) (hr : B.rank ≤ 2) (i j k l : Fin n) :
    B i j * B k l - B i k * B j l + B i l * B j k = 0 := by
  by_contra hne
  set f : Fin 4 → Fin n := ![i, j, k, l]
  have hdet := det_skew4 (B.submatrix f f) (fun a b => hs (f a) (f b))
  have hdet' : (B.submatrix f f).det ≠ 0 := by
    rw [hdet]
    simp only [submatrix_apply]
    exact pow_ne_zero 2 (by simpa [f] using hne)
  have h4 := rank_eq_of_det_ne_zero _ hdet'
  have hle := rank_submatrix_le B f f
  omega

/-- **Transitivity of the zero pattern** in rank `≤ 2`, through a vertex with a nonzero row. -/
theorem zero_trans {B : Mat n} (hs : IsSkew B) (hr : B.rank ≤ 2) {i j k l : Fin n} (hjl : B j l ≠ 0)
    (hij : B i j = 0) (hjk : B j k = 0) : B i k = 0 := by
  have := pf_identity hs hr i j k l
  rw [hij, hjk] at this
  have : B i k * B j l = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hjl

/-- Mutation preserves the rank of a skew matrix. -/
theorem rank_mutate {B : Mat n} (hs : IsSkew B) (k : Fin n) : (mutate k B).rank = B.rank := by
  have hF := Fmat_mul_self k B
  have hdet : IsUnit (Fmat k B).det := by
    have := congrArg Matrix.det hF
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.2 ⟨_, this⟩
  have hdetT : IsUnit (Fmat k B)ᵀ.det := by rw [Matrix.det_transpose]; exact hdet
  rw [mutate_eq_gmutate, gmutate_eq_FT_mul_mul hs k, rank_mul_eq_left_of_isUnit_det _ _ hdet,
    rank_mul_eq_right_of_isUnit_det _ _ hdetT]

theorem rank_mutateSeq {B : Mat n} (hs : IsSkew B) (w : List (Fin n)) :
    (mutateSeq w B).rank = B.rank := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    rw [mutateSeq_cons, ih (B := mutate k B) (GIsSkew.gmutate hs k), rank_mutate hs k]

/-- Every matrix reachable from a strict source has no zero row. -/
theorem row_ne_zero_of_strict {P : Mat n} {v : Vec n} (hP : IsStrictSource P v) (w : List (Fin n))
    (k : Fin n) : ∃ l, mutateSeq w P k l ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have h1 := run_ge_of_strict (act := allAct) (S := ⟨P, v⟩) hP.good (fun i _ => hP.pos i) hP.nonneg
    (fun k _ => hP.sInc k) (w ++ [k]) (allAct_mem _) k
  rw [St.run_concat, run_eq] at h1
  simp only [St.mut_v, transport, Function.update_self, budget, hcon, pos, max_self, zero_mul,
    Finset.sum_const_zero, zero_sub] at h1
  have h2 := run_ge_of_strict (act := allAct) (S := ⟨P, v⟩) hP.good (fun i _ => hP.pos i) hP.nonneg
    (fun k _ => hP.sInc k) w (allAct_mem _) k
  rw [run_eq] at h2
  simp only at h1 h2
  have := hP.pos k
  linarith

end Restoring
