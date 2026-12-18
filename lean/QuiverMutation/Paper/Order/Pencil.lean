import QuiverMutation.Paper.Order.Compatible
import QuiverMutation.Paper.Spectral.Perron
import QuiverMutation.Plane.Laurent.Switch
import QuiverMutation.Plane.Bit.Tree
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Paper §4.2: one matrix for all compatible orders (Lemma 4.3 and the facts after it)

* `pencilM B k t` is the matrix `M(t)` of (4.1) for integer exponents `k` on the arrows: `1 + t` on
  the diagonal, `M_ij = -b(-t)^{k_ij}`, `M_ji = b(-t)^{1-k_ij}` for an arrow `i → j` of multiplicity
  `b`, and `0` elsewhere.
* `text_4_order`: for the exponents of an order, `M(t) = U + tUᵀ` (labels).
* `text_4_gauge`: conjugating by `D(t) = diag((-t)^{d_i})` adds `d_i - d_j` to every `k_ij`.
* `lemma_4_3`: the exponents `k = Plane.Laurent.coeff B` (tree normalisation along the BFS spanning
  tree, chord splitting of fundamental cycles) are computed by `Plane.Bit.treeC` within the
  polynomial bit-cost bound `treeBill n (size β)`, satisfy `|k_ij| ≤ n - 2`, and give (4.2) for every
  compatible order.
* `text_4_S`, `text_4_congr`, `text_4_f`: `S = M(1)` is symmetric with `2` on the diagonal and
  `|S_ij| = |b_ij|`; with a frame, `S` is congruent to `G_U = LᵀG_EL`, `S` and `G_E` have the same
  inertia, and `f = f_U = f_E` is the characteristic polynomial of the Coxeter transformation.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- **The matrix `M(t)` of (4.1)** for integer exponents `k` attached to the arrows (`k i j` is read
on arrows `i → j`, i.e. `b_ij > 0`). -/
noncomputable def pencilM (B : Mat n) (k : Fin n → Fin n → ℤ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 + t
    else if 0 < B i j then -(B i j : ℝ) * (-t) ^ k i j
    else if B i j < 0 then (B j i : ℝ) * (-t) ^ (1 - k j i)
    else 0

/-- The companion of `B` in the order `o`, as a matrix indexed by labels. -/
def ulab (B : Mat n) (o : Equiv.Perm (Fin n)) : Mat n := (companionAt B o).submatrix o.symm o.symm

lemma ulab_apply (B : Mat n) (o : Equiv.Perm (Fin n)) (i j : Fin n) :
    ulab B o i j = if i = j then 1 else if opos o i < opos o j then -B i j else 0 := by
  rw [ulab, submatrix_apply, ← compV_eq_companionAt]; rfl

/-- **Paper §4.2, after (4.1)**: when the `k_ij` come from an order, `M(t) = U + tUᵀ` for the
companion `U` in that order (indexed by labels). -/
theorem text_4_order {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) (t : ℝ) :
    pencilM B (kOrd o) t = pen (ulab B o) t := by
  ext i j
  simp only [pencilM, pen, add_apply, smul_apply, transpose_apply, smul_eq_mul, toReal, map_apply,
    Int.coe_castRingHom, ulab_apply, kOrd]
  by_cases hij : i = j
  · subst hij; simp
  have hne : opos o i ≠ opos o j := fun h => hij (opos_injective o h)
  have hji : B j i = -B i j := hB i j
  simp only [if_neg hij, if_neg (Ne.symm hij), hji]
  rcases lt_trichotomy (B i j) 0 with h | h | h
  · have h' : ¬ 0 < B i j := by omega
    simp only [h', h, if_true, if_false]
    rcases lt_or_gt_of_ne hne with h2 | h2
    · simp [h2, not_lt_of_gt h2]
    · simp [h2, not_lt_of_gt h2]; ring
  · simp [h]
  · have h' : ¬ B i j < 0 := by omega
    simp only [h, if_true]
    rcases lt_or_gt_of_ne hne with h2 | h2
    · simp [h2, not_lt_of_gt h2]
    · simp [h2, not_lt_of_gt h2]; ring

/-- **Paper §4.2, after (4.1)**: conjugating by `D(t) = diag((-t)^{d_i})` adds `d_i - d_j` to every
`k_ij` (for `t ≠ 0`). -/
theorem text_4_gauge {B : Mat n} (k : Fin n → Fin n → ℤ) (d : Fin n → ℤ) {t : ℝ}
    (ht : t ≠ 0) :
    diagonal (fun i => (-t) ^ d i) * pencilM B k t * diagonal (fun i => ((-t) ^ d i)⁻¹) =
      pencilM B (fun i j => k i j + d i - d j) t := by
  have ht' : -t ≠ 0 := neg_ne_zero.2 ht
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [pencilM]
  by_cases hij : i = j
  · subst hij; simp only [if_true]
    rw [mul_comm ((-t) ^ d i), mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ht'), mul_one]
  simp only [if_neg hij]
  split_ifs with h1 h2
  · simp only [zpow_add₀ ht', zpow_sub₀ ht', div_eq_mul_inv]; ring
  · rw [show 1 - (k j i + d j - d i) = (1 - k j i) + d i - d j by ring]
    simp only [zpow_add₀ ht', zpow_sub₀ ht', zpow_one, div_eq_mul_inv]; ring
  · ring

/-! ### Lemma 4.3 -/

section Tree

variable {m : ℕ}

open Plane.Laurent

lemma coeff_anti {B : Mat (m + 1)} (hB : IsSkew B) {i j : Fin (m + 1)} (h : B i j ≠ 0) :
    coeff B j i = -coeff B i j := by
  have hji : B j i ≠ 0 := by rw [hB]; exact neg_ne_zero.2 h
  have hne : i ≠ j := ne_of_joined hB h
  unfold coeff
  rw [if_neg h, if_neg hji]
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [if_pos hl, if_neg (not_lt_of_gt hl), neg_neg]
  · rw [if_neg (not_lt_of_gt hl), if_pos hl]

/-- The library's pencil `Plane.Laurent.mat` is `M(t)` with the exponents `coeff B`. -/
lemma pencilM_coeff {B : Mat (m + 1)} (hB : IsSkew B) (t : ℝ) :
    pencilM B (coeff B) t = Plane.Laurent.mat B t := by
  ext i j
  simp only [pencilM, Plane.Laurent.mat]
  by_cases hij : i = j
  · simp [hij]
  simp only [if_neg hij]
  rcases lt_trichotomy (B i j) 0 with h | h | h
  · have h' : ¬ 0 < B i j := by omega
    simp only [h', h, if_true, if_false]
    rw [coeff_anti hB h.ne, hB i j, power, if_pos h]
    push_cast; ring_nf
  · simp [h]
  · simp only [h, if_true]
    rw [power, if_neg (by omega), add_zero]

/-- **Lemma 4.3 (lem:tree).** For a connected quiver `B` on `n = m + 1` vertices, the integers
`k_ij = coeff B i j` (tree normalisation along the BFS spanning tree; for an arrow off the tree, the
sum of the prescribed periods of the chordless pieces of its fundamental cycle) satisfy:
* they are computable in polynomial time: the costed program `Plane.Bit.treeC B` returns the matrix
  `power B` of pencil exponents (from which `k_ij = power B i j` on arrows `i → j`) at bit cost at
  most `treeBill n s`, a polynomial in `n` and the bit size `s` of `β = max |b_ij|`;
* `|k_ij| ≤ n - 2`;
* for every compatible order, with companion `U` (indexed by labels), there are integers `d_i` with
  `M(t) = D(t)(U + tUᵀ)D(t)⁻¹` for all `t ≠ 0` (4.2), `D(t) = diag((-t)^{d_i})`. -/
theorem lemma_4_3 {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    ((Plane.Bit.treeC B).val = power B ∧
      (Plane.Bit.treeC B).cost ≤ Plane.Bit.treeBill (m + 1) (maxAbs B).size) ∧
    (∀ i j, 0 < B i j → power B i j = coeff B i j) ∧
    (∀ i j, 0 < B i j → |coeff B i j| ≤ ((m + 1 : ℕ) : ℤ) - 2) ∧
    ∀ o : Equiv.Perm (Fin (m + 1)), Compatible B o → ∃ d : Fin (m + 1) → ℤ, ∀ t : ℝ, t ≠ 0 →
      pencilM B (coeff B) t = diagonal (fun i => (-t) ^ d i) * pen (ulab B o) t *
        diagonal (fun i => ((-t) ^ d i)⁻¹) := by
  refine ⟨⟨Plane.Bit.tree_val B, Plane.Bit.tree_cost hB hconn⟩, fun i j h => ?_, fun i j h => ?_,
    fun o ho => ⟨gauge B o, fun t ht => ?_⟩⟩
  · rw [power, if_neg (by omega), add_zero]
  · have := coeff_bound hB hconn h.ne'; push_cast; omega
  · rw [pencilM_coeff hB, gauge_eq hB hconn ((def_4_1 hB o).1 ho) ht]
    rfl

end Tree

/-! ### `S = M(1)` and `f(t) = det M(t)` -/

section SF

variable {m : ℕ}

open Plane.Laurent

/-- `S = M(1)` (an integer matrix). -/
def Smat (B : Mat (m + 1)) : Mat (m + 1) := Plane.Laurent.sym B

/-- `f(t) = det M(t)`. -/
noncomputable def fPen (B : Mat (m + 1)) (t : ℝ) : ℝ := (pencilM B (coeff B) t).det

lemma parity_eq (k : ℤ) : parity k = if Even k then 1 else -1 := by
  unfold parity
  split_ifs with h
  · exact (Int.natAbs_even.2 h).neg_one_pow
  · exact (Int.natAbs_odd.2 (Int.not_even_iff_odd.1 h)).neg_one_pow

lemma parity_one_sub (c : ℤ) : parity (1 - c) = -parity c := by
  rw [parity_eq, parity_eq]
  have : Even (1 - c) ↔ ¬ Even c := by
    rw [Int.even_sub]; simp
  by_cases h : Even c
  · simp [h, this]
  · simp [h, this.2 h]

lemma parity_sq (c : ℤ) : parity c * parity c = 1 := by
  rw [parity_eq]; split_ifs <;> norm_num

/-- **Paper §4.2, after Lemma 4.3**: `S = M(1)` is symmetric, with `2` on the diagonal and
`|S_ij| = |b_ij|` off it. (`S` and `f` are defined from `B` alone, without an order.) -/
theorem text_4_S {B : Mat (m + 1)} (hB : IsSkew B) :
    toReal (Smat B) = pencilM B (coeff B) 1 ∧ (Smat B)ᵀ = Smat B ∧ (∀ i, Smat B i i = 2) ∧
      ∀ i j, i ≠ j → |Smat B i j| = |B i j| := by
  refine ⟨by rw [pencilM_coeff hB, at_one]; rfl, ?_, fun i => by simp [Smat, Plane.Laurent.sym],
    fun i j hij => ?_⟩
  · ext i j
    simp only [transpose_apply, Smat, Plane.Laurent.sym]
    by_cases hij : i = j
    · subst hij; rfl
    rw [if_neg hij, if_neg (Ne.symm hij)]
    by_cases h0 : B i j = 0
    · have : B j i = 0 := by rw [hB, h0, neg_zero]
      simp [h0, this]
    rw [power, power, coeff_anti hB h0, hB i j]
    rcases lt_or_gt_of_ne h0 with h | h
    · have h' : ¬ (-B i j) < 0 := by omega
      simp only [h, h', if_true, if_false, add_zero]
      rw [show -coeff B i j = 1 - (coeff B i j + 1) by ring, parity_one_sub]; ring
    · have h' : -B i j < 0 := by omega
      have h'' : ¬ B i j < 0 := by omega
      simp only [h', h'', if_true, if_false, add_zero]
      rw [show -coeff B i j + 1 = 1 - coeff B i j by ring, parity_one_sub]; ring
  · simp only [Smat, Plane.Laurent.sym, if_neg hij, abs_mul, abs_neg]
    rw [parity_eq]; split_ifs <;> simp

/-- **Paper §4.2, after Lemma 4.3**: for a compatible order with companion `U`,
`f(t) = det M(t) = f_U(t)` for all `t ≠ 0`. -/
lemma companionAt_isUnitri (B : Mat n) (o : Equiv.Perm (Fin n)) : IsUnitri (companionAt B o) :=
  companion_isUnitri _

theorem text_4_f {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) {o : Equiv.Perm (Fin (m + 1))}
    (ho : Compatible B o) {t : ℝ} (ht : t ≠ 0) :
    fPen B t = (realP (fU (companionAt B o))).eval t := by
  rw [fPen, pencilM_coeff hB, det_gauge hB hconn ((def_4_1 hB o).1 ho) ht, realP,
    eq_3_1_charpoly (companionAt_isUnitri B o), cU_eq_reflProd (companionAt_isUnitri B o),
    ← charpoly_map]
  rfl

/-! ### Inertia -/

/-- The real quadratic form `x ↦ xᵀSx` of an integer matrix. -/
noncomputable def qform {k : ℕ} (S : Mat k) : QuadraticForm ℝ (Fin k → ℝ) := (toReal S).toQuadraticMap'

/-- The inertia `(n₊, n₋)` of a symmetric integer matrix: the maximal dimensions of subspaces on
which the form is positive, resp. negative, definite (`n₀ = n - n₊ - n₋`). -/
noncomputable def inertia {k : ℕ} (S : Mat k) : ℕ × ℕ := (sigPos (qform S), sigNeg (qform S))

lemma qform_apply {k : ℕ} (S : Mat k) (x : Fin k → ℝ) : qform S x = x ⬝ᵥ (toReal S *ᵥ x) := by
  simp [qform, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply', dotProduct_mulVec]

/-- Congruent matrices have the same inertia. -/
lemma inertia_congr {k : ℕ} {S G P : Mat k} (hP : IsUnit P.det) (h : S = Pᵀ * G * P) :
    inertia S = inertia G := by
  have hPR : IsUnit (toReal P).det := by
    rw [show (toReal P).det = ((P.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) P).symm]
    exact hP.map (Int.castRingHom ℝ)
  letI := (toReal P).invertibleOfIsUnitDet hPR
  let e := Matrix.toLinearEquiv' (toReal P) inferInstance
  have hiso : QuadraticMap.Equivalent (qform S) (qform G) := ⟨{
    e with
    map_app' := fun x => by
      show qform G (toReal P *ᵥ x) = qform S x
      rw [qform_apply, qform_apply, h, toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose] }⟩
  simp only [inertia, hiso.sigPos_eq, hiso.sigNeg_eq]

/-- **Paper §4.2, after Lemma 4.3**: if a compatible order (companion `U`) has a frame `(E, L)`, then
(4.2) at `t = 1` shows that `S` is congruent to `G_U = LᵀG_EL`; so `S` and `G_E` have the same
inertia, and `f = f_U = f_E` is the characteristic polynomial of the Coxeter transformation `c_E`. -/
theorem text_4_congr {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    {o : Equiv.Perm (Fin (m + 1))} (ho : Compatible B o) {Q L : Mat (m + 1)}
    (hL : Frames.IsFrame (companionAt B o) Q L) :
    (∃ P : Mat (m + 1), IsUnit P.det ∧
      Smat B = Pᵀ * (companionAt B o + (companionAt B o)ᵀ) * P) ∧
    companionAt B o + (companionAt B o)ᵀ = Lᵀ * (companion Q + (companion Q)ᵀ) * L ∧
    inertia (Smat B) = inertia (companion Q + (companion Q)ᵀ) ∧
    (∀ t : ℝ, t ≠ 0 → fPen B t = (realP (fU (companionAt B o))).eval t) ∧
    fU (companionAt B o) = fU (companion Q) ∧ fU (companion Q) = (cU (companion Q)).charpoly := by
  have hΛ := (def_4_1 hB o).1 ho
  -- the signed permutation
  set P : Mat (m + 1) := fun a j => if a = o.symm j then phase B o j else 0 with hPdef
  have hPP : P * Pᵀ = 1 := by
    ext a b
    simp only [mul_apply, transpose_apply, hPdef, one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single (o a)]
      · simp [phase_sq]
      · intro j _ hj; simp only [ite_mul, zero_mul, mul_ite, mul_zero]
        rw [if_neg (fun h => hj (by rw [h]; simp))]
      · simp
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : a = o.symm j
      · have h2 : b ≠ o.symm j := fun h => hab (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hPdet : IsUnit P.det := by
    have := congrArg Matrix.det hPP
    rw [det_mul, det_transpose, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hSP : Smat B = Pᵀ * (companionAt B o + (companionAt B o)ᵀ) * P := by
    ext i j
    simp only [Smat, mul_apply, transpose_apply, hPdef, add_apply]
    rw [sym_gauge hB hconn hΛ i j, compV_eq_companionAt, compV_eq_companionAt]
    rw [Finset.sum_eq_single (o.symm j)]
    · rw [Finset.sum_eq_single (o.symm i)]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  have hGU : companionAt B o + (companionAt B o)ᵀ = Lᵀ * (companion Q + (companion Q)ᵀ) * L := by
    rw [← hL.1]; simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  refine ⟨⟨P, hPdet, hSP⟩, hGU, ?_, fun t ht => text_4_f hB hconn ho ht,
    eq_3_1_frame (companionAt_isUnitri B o) hL, eq_3_1_charpoly (companion_isUnitri _)⟩
  rw [inertia_congr hPdet hSP]
  exact inertia_congr hL.det hGU

end SF

end QuiverMutation.Paper
