import QuiverMutation.Tang.GMat

/-!
# One frozen vertex: block data and base matrices

`docs/mutation-equivalence/orbit/ICEC-PROOF.md`, §2.3 (block data, base matrices) and the general
fact used in §3 that mutating at pairwise non-adjacent vertices adds up the corrections computed
from the original entries (`gmutateSeq_indep`, an arbitrary-index version of
`SignCoherence.mutateSeq_indep`).

Index type `Idx m = Option (Fin m × Fin 8)`: `some (i, a)` is vertex `a` of block `i`, `none` is the
frozen vertex `f`.
-/

namespace IceComp

open Tang Matrix

/-! ### The block data -/

/-- `ε = (+,+,+,+,−,−,−,−)`. -/
def eps : Fin 8 → ℤ := ![1, 1, 1, 1, -1, -1, -1, -1]
/-- `u = (1,1,−1,−1,1,1,−1,−1)`. -/
def uu : Fin 8 → ℤ := ![1, 1, -1, -1, 1, 1, -1, -1]
/-- `h = (1017,985,1003,999,1009,993,1015,987)`. -/
def hh : Fin 8 → ℤ := ![1017, 985, 1003, 999, 1009, 993, 1015, 987]

lemma eps_sq (a : Fin 8) : eps a * eps a = 1 := by fin_cases a <;> rfl
lemma uu_sq (a : Fin 8) : uu a * uu a = 1 := by fin_cases a <;> rfl
lemma abs_uu (a : Fin 8) : |uu a| = 1 := by fin_cases a <;> rfl
lemma abs_eps (a : Fin 8) : |eps a| = 1 := by fin_cases a <;> rfl

/-- `hᵀDh = 0`. -/
lemma sum_eps_hh_hh : ∑ a, eps a * hh a * hh a = 0 := by simp [Fin.sum_univ_eight, eps, hh]
/-- `hᵀDu = 0`. -/
lemma sum_eps_hh_uu : ∑ a, eps a * hh a * uu a = 0 := by simp [Fin.sum_univ_eight, eps, hh, uu]
/-- `uᵀDu = 0`. -/
lemma sum_eps_uu_uu : ∑ a, eps a * uu a * uu a = 0 := by simp [Fin.sum_univ_eight, eps, uu]
/-- `1ᵀDh = 0`. -/
lemma sum_eps_hh : ∑ a, eps a * hh a = 0 := by simp [Fin.sum_univ_eight, eps, hh]
/-- `1ᵀDu = 0`. -/
lemma sum_eps_uu : ∑ a, eps a * uu a = 0 := by simp [Fin.sum_univ_eight, eps, uu]
/-- `hᵀu = 0`. -/
lemma sum_hh_uu : ∑ a, hh a * uu a = 0 := by simp [Fin.sum_univ_eight, hh, uu]
/-- `uᵀu = 8`. -/
lemma sum_uu_uu : ∑ a, uu a * uu a = 8 := by simp [Fin.sum_univ_eight, uu]

/-! ### Base matrices -/

/-- Indices: `some (i, a)` (block `i`, position `a`) and the frozen index `none`. -/
abbrev Idx (m : ℕ) := Option (Fin m × Fin 8)

/-- `4 M_ij(a,b) = (4L+2) h_a h_b − c u_a u_b` with `c = A_ij`. -/
def M4 (L c : ℤ) (a b : Fin 8) : ℤ := (4 * L + 2) * hh a * hh b - c * uu a * uu b

/-- `M_ij(a,b)` (exact when `c ≡ 2 mod 4`, `four_mul_Mv`). -/
def Mv (L c : ℤ) (a b : Fin 8) : ℤ := M4 L c a b / 4

lemma four_dvd_M4 (L c : ℤ) (hc : c % 4 = 2) (a b : Fin 8) : 4 ∣ M4 L c a b := by
  rw [Int.dvd_iff_emod_eq_zero]
  fin_cases a <;> fin_cases b <;> simp [M4, hh, uu] <;> omega

lemma four_mul_Mv (L c : ℤ) (hc : c % 4 = 2) (a b : Fin 8) : 4 * Mv L c a b = M4 L c a b :=
  Int.mul_ediv_cancel' (four_dvd_M4 L c hc a b)

lemma M4_symm (L c : ℤ) (a b : Fin 8) : M4 L c a b = M4 L c b a := by unfold M4; ring

lemma Mv_symm (L c : ℤ) (a b : Fin 8) : Mv L c a b = Mv L c b a := by rw [Mv, Mv, M4_symm]

variable {m : ℕ}

/-- The base matrix `Base(o, x)` of `ICEC-PROOF.md` §2.3 (`A` the pairing matrix, `L` the scale). -/
def baseM (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) (o : Fin m → Fin m → ℤ) (x : Fin m → ℤ) :
    Matrix (Idx m) (Idx m) ℤ
  | some (i, a), some (j, b) => if i = j then 0 else o i j * eps a * eps b * Mv L (A i j) a b
  | none, some (j, b) => x j * uu b
  | some (i, a), none => -(x i * uu a)
  | none, none => 0

/-- Hypotheses on the pairing matrix and the scale used by the block lemma. -/
structure PairHyp (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) : Prop where
  symm : ∀ i j, A j i = A i j
  diag : ∀ i, A i i = 2
  mod4 : ∀ i j, i ≠ j → A i j % 4 = 2
  pos : ∀ i j, i ≠ j → ∀ a b, 0 < M4 L (A i j) a b

/-- Orientations: antisymmetric signs off the diagonal. -/
def IsOrient (o : Fin m → Fin m → ℤ) : Prop := ∀ i j, i ≠ j → o j i = -o i j ∧ (o i j = 1 ∨ o i j = -1)

/-- The orientation after a whole-block move at `i`. -/
def togg (o : Fin m → Fin m → ℤ) (i : Fin m) : Fin m → Fin m → ℤ :=
  fun j l => if j = i ∨ l = i then -o j l else o j l

/-- The data after a whole-block move at `i`: `x_j ↦ x_j − A_ij x_i`. -/
def rx (A : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) (i : Fin m) : Fin m → ℤ := fun j => x j - A i j * x i

/-- The word firing the whole block `i`. -/
def blk (i : Fin m) : List (Idx m) := List.ofFn fun a : Fin 8 => some (i, a)

end IceComp
