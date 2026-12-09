import QuiverMutation.FinChecks.LinCert

/-!
# The Pfaffian-engineered selector (wiki CONSTRUCTIONS "Pfaffian-engineered selector")

`docs/kernel-descent/pfaffian_selector_check.py` (`prover-logs/improved-gadget-3.txt` ~ line 14100).
Hidden form `H = 2I − c` on batches `A, B, C, D`; the sweep `DABC` acts by `S_w = r_D r_A r_B r_C`
(`r_i = I − e_i H_i`).

* `det_S_add_one` (all weights `c`): `det(S_w + I) = Pf(c)²` with `Pf = c_DA c_BC − c_DB c_AC + c_DC c_AB`; so
  `S_w` has eigenvalue `−1` iff `Pf = 0` (`neg_one_eig_iff`).
* `trace_identity` (all weights): `2 det(S − I) = 4 − 4 tr S + (tr S)² − tr S²`.
* For the engineered weights `(24, 30, 18, 18, 30, 24)` (`18² + 24² = 30²`, `Pf = 0`): `qrank_SwI`
  (`dim ker(S_w + I) = 2`), `charpoly_Sw = (λ+1)²(λ² − 242062λ + 1)`,
  `charpoly_Sw2 = (λ−1)²(λ² − 58594011842λ + 1)`, and the selector `q = (0,−1480,77,3)` with `q S_w = −q`.
-/

namespace FinChecks

open QuiverMutation Matrix Polynomial

/-- The hidden form with off-diagonal weights `c` (symmetric, indexed by unordered pairs). -/
def Hc (cAB cAC cAD cBC cBD cCD : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -cAB, -cAC, -cAD; -cAB, 2, -cBC, -cBD; -cAC, -cBC, 2, -cCD; -cAD, -cBD, -cCD, 2]

/-- The reflection `r_i = I − e_i H_i`. -/
def reflH (H : Matrix (Fin 4) (Fin 4) ℤ) (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun r c => (if r = c then 1 else 0) - (if r = i then H i c else 0)

/-- The sweep `DABC`. -/
def Ssweep (H : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  reflH H 3 * reflH H 0 * reflH H 1 * reflH H 2

def pf4 (cAB cAC cAD cBC cBD cCD : ℤ) : ℤ := cAD * cBC - cBD * cAC + cCD * cAB

theorem det_S_add_one (cAB cAC cAD cBC cBD cCD : ℤ) :
    (Ssweep (Hc cAB cAC cAD cBC cBD cCD) + 1).det = pf4 cAB cAC cAD cBC cBD cCD ^ 2 := by
  simp [Ssweep, reflH, Hc, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.mul_apply,
    Matrix.one_apply, Fin.succAbove, pf4]
  ring

theorem neg_one_eig_iff (cAB cAC cAD cBC cBD cCD : ℤ) :
    (Ssweep (Hc cAB cAC cAD cBC cBD cCD) + 1).det = 0 ↔ pf4 cAB cAC cAD cBC cBD cCD = 0 := by
  rw [det_S_add_one]; exact pow_eq_zero_iff two_ne_zero

theorem trace_identity (cAB cAC cAD cBC cBD cCD : ℤ) :
    let S := Ssweep (Hc cAB cAC cAD cBC cBD cCD)
    2 * (S - 1).det = 4 - 4 * S.trace + S.trace ^ 2 - (S * S).trace := by
  simp [Ssweep, reflH, Hc, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.mul_apply,
    Matrix.one_apply, Fin.succAbove, Matrix.trace]
  ring

/-! ### The engineered instance -/

def Hp : Matrix (Fin 4) (Fin 4) ℤ := Hc 24 30 18 18 30 24

theorem Hp_eq : Hp = !![2, -24, -30, -18;
    -24, 2, -18, -30;
    -30, -18, 2, -24;
    -18, -30, -24, 2] := by decide

theorem pf_Hp : pf4 24 30 18 18 30 24 = 0 := by decide

def Swp : Matrix (Fin 4) (Fin 4) ℤ := !![14435, 8292, -462, 11826;
    564, 323, -18, 462;
    30, 18, -1, 24;
    277470, 159378, -8880, 227303]

theorem Swp_eq : Ssweep Hp = Swp := by decide

def SwI : Matrix (Fin 4) (Fin 4) ℤ := Swp + 1

def SwI_K : Matrix (Fin 4) (Fin 2) ℤ := !![3, -5;
    -5, 3;
    4, 0;
    0, 4]

/-- Rank `2` over `ℚ` (corank `2`). -/
theorem qrank_SwI : qrank SwI = 2 :=
  qrank_eq SwI (by norm_num) ![0, 1] ![0, 1] (by rw [det_eq_berk]; decide +kernel)
    SwI_K (by decide +kernel) ![0, 1] (by rw [det_eq_berk]; decide +kernel)

theorem charpoly_Sw : Swp.charpoly = (X + 1) ^ 2 * (X ^ 2 - 242062 * X + 1) := by
  rw [charpoly_eq_of_berk Swp [1, -242060, -484122, -242060, 1] (by decide +kernel)]
  simp [Finset.sum_range_succ]
  ring

theorem charpoly_Sw2 : (Swp * Swp).charpoly = (X - 1) ^ 2 * (X ^ 2 - 58594011842 * X + 1) := by
  rw [charpoly_eq_of_berk (Swp * Swp) [1, -58594011844, 117188023686, -58594011844, 1] (by decide +kernel)]
  simp [Finset.sum_range_succ]
  ring

theorem selector_Sw : (![0, -1480, 77, 3] : Fin 4 → ℤ) ᵥ* Swp = -![0, -1480, 77, 3] := by decide

end FinChecks
