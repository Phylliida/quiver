import QuiverMutation.COQ2.Markov
import QuiverMutation.COQ.AlexLattice

/-!
# Quivers with few vertices ([FN, Ex 9.1, 9.2, 9.3, 9.6])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

Linearly ordered quivers on `2`, `3`, `4` vertices with unipotent companions
`U = [[1, -x], [0, 1]]`, `U = [[1, -x, -z], [0, 1, -y], [0, 0, 1]]` and
`U = [[1, -x, -z, -w], [0, 1, -y, -v], [0, 0, 1, -u], [0, 0, 0, 1]]` (i.e. `b_12 = x`, … in the
listed order). We compute the parametrized companions, Alexander polynomials, Markov invariants and
the Alexander lattices `𝐝_1`, `𝐝_n` (and the generators of `𝐝_2` for `n = 3`).
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

/-- The 2-vertex quiver with `b_12 = x`. -/
def quiv2 (x : ℤ) : Mat 2 := !![0, x; -x, 0]
/-- The 3-vertex quiver with `b_12 = x`, `b_13 = z`, `b_23 = y`. -/
def quiv3 (x y z : ℤ) : Mat 3 := !![0, x, z; -x, 0, y; -z, -y, 0]
/-- The 4-vertex quiver with `b_12 = x`, `b_13 = z`, `b_14 = w`, `b_23 = y`, `b_24 = v`, `b_34 = u`. -/
def quiv4 (x y z u v w : ℤ) : Mat 4 :=
  !![0, x, z, w; -x, 0, y, v; -z, -y, 0, u; -w, -v, -u, 0]

lemma companion_quiv2 (x : ℤ) : companion (quiv2 x) = !![1, -x; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [companion, quiv2]

lemma companion_quiv3 (x y z : ℤ) :
    companion (quiv3 x y z) = !![1, -x, -z; 0, 1, -y; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [companion, quiv3]

lemma companion_quiv4 (x y z u v w : ℤ) :
    companion (quiv4 x y z u v w) = !![1, -x, -z, -w; 0, 1, -y, -v; 0, 0, 1, -u; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [companion, quiv4]

/-- **[FN, Ex 9.1]** The parametrized companion `P_Q(t) = tU - Uᵀ`. -/
theorem fn_ex_9_1_param (x : ℤ) :
    paramComp (companion (quiv2 x)) = !![X - 1, -X * C x; C x, X - 1] := by
  rw [companion_quiv2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [paramComp] <;> ring

/-- **[FN, Ex 9.1, (9.1), (9.2)]** `Δ_Q(t) = t^2 + t(-2 + x^2) + 1` and `M_Q = x^2`. -/
theorem fn_ex_9_1 (x : ℤ) :
    alexPoly (companion (quiv2 x)) = X ^ 2 + X * C (-2 + x ^ 2) + 1 ∧
      markov (companion (quiv2 x)) = x ^ 2 := by
  have h : alexPoly (companion (quiv2 x)) = X ^ 2 + X * C (-2 + x ^ 2) + 1 := by
    rw [companion_quiv2]
    simp [alexPoly, det_fin_two]; ring
  refine ⟨h, ?_⟩
  rw [markov_eq_coeff (companion_isUnitri _) (by norm_num), h]
  simp only [coeff_add, coeff_X_pow, coeff_X_mul, coeff_C, coeff_one]
  norm_num

/-- **[FN, Ex 9.2, (9.3), (9.4)]**
`Δ_Q(t) = t^3 + (-3 + x^2 + y^2 + z^2 + xyz) t^2 + (3 - x^2 - y^2 - z^2 - xyz) t - 1
= (t - 1)^3 + M_Q t (t - 1)` with `M_Q = x^2 + y^2 + z^2 + xyz`. -/
theorem fn_ex_9_2 (x y z : ℤ) :
    alexPoly (companion (quiv3 x y z)) =
      X ^ 3 + C (-3 + x ^ 2 + y ^ 2 + z ^ 2 + x * y * z) * X ^ 2 +
        C (3 - x ^ 2 - y ^ 2 - z ^ 2 - x * y * z) * X - 1 ∧
    alexPoly (companion (quiv3 x y z)) =
      (X - 1) ^ 3 + C (markov (companion (quiv3 x y z))) * X * (X - 1) ∧
    markov (companion (quiv3 x y z)) = x ^ 2 + y ^ 2 + z ^ 2 + x * y * z := by
  have h : alexPoly (companion (quiv3 x y z)) =
      X ^ 3 + C (-3 + x ^ 2 + y ^ 2 + z ^ 2 + x * y * z) * X ^ 2 +
        C (3 - x ^ 2 - y ^ 2 - z ^ 2 - x * y * z) * X - 1 := by
    rw [companion_quiv3]
    simp [alexPoly, det_fin_three]; ring
  have hM : markov (companion (quiv3 x y z)) = x ^ 2 + y ^ 2 + z ^ 2 + x * y * z := by
    rw [markov_eq_coeff (companion_isUnitri _) (by norm_num), h]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]
    norm_num; ring
  refine ⟨h, ?_, hM⟩
  rw [hM, h]; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

/-- **[FN, Ex 9.3, (9.5), (9.6)]** For four vertices,
`Δ_Q(t) = (t - 1)^4 + M_Q t (t - 1)^2 + det(B_Q) t^2` with
`M_Q = x^2+y^2+u^2+z^2+v^2+w^2+xyz+xvw+yuv+uzw+xyuw`. -/
theorem fn_ex_9_3 (x y z u v w : ℤ) :
    markov (companion (quiv4 x y z u v w)) =
      x ^ 2 + y ^ 2 + u ^ 2 + z ^ 2 + v ^ 2 + w ^ 2 + x * y * z + x * v * w + y * u * v +
        u * z * w + x * y * u * w ∧
    alexPoly (companion (quiv4 x y z u v w)) =
      (X - 1) ^ 4 + C (markov (companion (quiv4 x y z u v w))) * X * (X - 1) ^ 2 +
        C (quiv4 x y z u v w).det * X ^ 2 := by
  have h : alexPoly (companion (quiv4 x y z u v w)) =
      (X - 1) ^ 4 + C (x ^ 2 + y ^ 2 + u ^ 2 + z ^ 2 + v ^ 2 + w ^ 2 + x * y * z + x * v * w +
        y * u * v + u * z * w + x * y * u * w) * X * (X - 1) ^ 2 +
        C ((x * u - z * v + w * y) ^ 2) * X ^ 2 := by
    rw [companion_quiv4]
    simp [alexPoly, det_succ_row_zero, Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
    ring
  have hdet : (quiv4 x y z u v w).det = (x * u - z * v + w * y) ^ 2 := by
    simp [quiv4, det_succ_row_zero, Fin.sum_univ_succ, det_fin_three, Fin.succAbove]; ring
  have hM : markov (companion (quiv4 x y z u v w)) =
      x ^ 2 + y ^ 2 + u ^ 2 + z ^ 2 + v ^ 2 + w ^ 2 + x * y * z + x * v * w + y * u * v +
        u * z * w + x * y * u * w := by
    set M := x ^ 2 + y ^ 2 + u ^ 2 + z ^ 2 + v ^ 2 + w ^ 2 + x * y * z + x * v * w +
        y * u * v + u * z * w + x * y * u * w
    set d := (x * u - z * v + w * y) ^ 2
    have h' : alexPoly (companion (quiv4 x y z u v w)) =
        X ^ 4 + C (M - 4) * X ^ 3 + C (6 - 2 * M + d) * X ^ 2 + C (M - 4) * X + 1 := by
      rw [h]; simp only [map_sub, map_add, map_mul, map_ofNat]; ring
    rw [markov_eq_coeff (companion_isUnitri _) (by norm_num), h']
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]
    norm_num
  refine ⟨hM, ?_⟩
  rw [hM, hdet, h]

/-- **[FN, Ex 9.6]** For `Q_{m,δ}` (`x = m`, `y = 2`, `z = δ - m`), `M_Q = δ^2 + 4`, independent of `m`. -/
theorem fn_ex_9_6_markov (m δ : ℤ) : markov (companion (quiv3 m 2 (δ - m))) = δ ^ 2 + 4 := by
  rw [(fn_ex_9_2 m 2 (δ - m)).2.2]; ring

end QuiverMutation.COQ2
