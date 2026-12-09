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

namespace QuiverMutation.FPSTDec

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
    simp only [Pm, Matrix.mul_one, Matrix.sub_apply, Matrix.zero_apply, sub_zero, Hq]
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> first | omega | norm_num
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
      simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true, Hq]
      split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> first | omega | norm_num
    · rw [Finset.sum_eq_zero (fun l _ => by rw [if_neg (by omega)])]
      split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> first | omega | norm_num

/-- **Cayley–Hamilton for the path**: `Pm q (q + 1) = 0`. -/
theorem Pm_top : Pm q (q + 1) = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · ext j; exact j.elim0
  ext j k
  have hk : Pm q (k.val + 1) k ⟨0, hq⟩ = 1 := by rw [Pm_col0 q hq k.val (by omega)]; simp
  have hcol : ∀ l : Fin q, Pm q (k.val + 1) l ⟨0, hq⟩ = if l = k then 1 else 0 := fun l => by
    rw [Pm_col0 q hq k.val (by omega)]; simp [Fin.ext_iff]
  have e1 : (Pm q (q + 1) * Pm q (k.val + 1)) j ⟨0, hq⟩ = Pm q (q + 1) j k := by
    rw [Matrix.mul_apply]; simp [hcol]
  have e2 : (Pm q (k.val + 1) * Pm q (q + 1)) j ⟨0, hq⟩ = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Pm_col0 q hq q le_rfl l]; simp [l.isLt.ne]
  rw [← e1, Pm_comm, e2]; rfl

theorem Pm_shift : ∀ i, Pm q (q + 1 + i) = Pm q i * (-Pm q q)
  | 0 => by simp [Pm_top, Pm]
  | 1 => by
    rw [show q + 1 + 1 = q + 2 by ring, show q + 2 = q + 2 from rfl]
    simp [Pm_succ_succ, Pm_top, Pm]
  | i + 2 => by
    rw [show q + 1 + (i + 2) = (q + 1 + i) + 2 by ring, Pm_succ_succ, show q + 1 + i + 1 = q + 1 + (i + 1) by ring,
      Pm_shift (i + 1), Pm_shift i, Pm_succ_succ, Matrix.sub_mul, Matrix.mul_assoc]

lemma Pm_ker (y : Fin q → ℚ) (hy : Pm q q *ᵥ y = 0) : y = 0 := by
  -- downward propagation
  have key : ∀ t, t ≤ q → Pm q (q - t) *ᵥ y = 0 ∧ Pm q (q + 1 - t) *ᵥ y = 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨by simpa using hy, by simp [Pm_top]⟩
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨?_, by rw [show q + 1 - (t + 1) = q - t by omega]; exact h1⟩
      have hrec := Pm_succ_succ q (q - (t + 1))
      rw [show q - (t + 1) + 2 = q + 1 - t by omega, show q - (t + 1) + 1 = q - t by omega] at hrec
      have : Pm q (q - (t + 1)) = Hq q * Pm q (q - t) - Pm q (q + 1 - t) := by rw [hrec]; abel
      rw [this, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, h1, h2]; simp
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; funext j; exact j.elim0
  have := (key (q - 1) (by omega)).1
  rw [show q - (q - 1) = 1 by omega] at this
  simpa [Pm] using this

lemma Pm_inj : Function.Injective (Pm q q).mulVec := fun y z h => by
  have := Pm_ker q (y - z) (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem rank_Pm_shift (i : ℕ) : (Pm q (q + 1 + i)).rank = (Pm q i).rank := by
  rw [Pm_shift, Matrix.rank_mul_eq_left_of_isUnit_det]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro y z h
  simp only [Matrix.neg_mulVec, neg_inj] at h
  exact Pm_inj q h

theorem rank_Pm_top : (Pm q (q + 1)).rank = 0 := by rw [Pm_top, Matrix.rank_zero]

end cheb

/-! ### The kernel of the grid quiver -/

section kernel

variable (p q : ℕ)

/-- The grid quiver over `ℚ`. -/
abbrev BQ : Matrix (Fin (p * q)) (Fin (p * q)) ℚ := (gridBs p q 0).map (Int.cast : ℤ → ℚ)

/-- The `ℚ`-valued grid function of a vector. -/
def gvQ (x : Fin (p * q) → ℚ) (v : ℕ × ℕ) : ℚ := if h : InBox p q v then x (ofBox p q v h) else 0

/-- Rows of a vector. -/
def rowv (x : Fin (p * q) → ℚ) (i : ℕ) : Fin q → ℚ := fun j => gvQ p q x (i, j.val + 1)

lemma sum_crd_iteQ (v : ℕ × ℕ) (g : Fin (p * q) → ℚ) :
    (∑ k, if crd p q k = v then g k else 0) = if h : InBox p q v then g (ofBox p q v h) else 0 := by
  by_cases h : InBox p q v
  · rw [dif_pos h]
    have : ∀ k, (crd p q k = v ↔ k = ofBox p q v h) := fun k =>
      ⟨fun hk => crd_inj p q (by rw [hk, crd_ofBox]), fun hk => by rw [hk, crd_ofBox]⟩
    simp_rw [this]
    simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro hk; exact h (hk ▸ crd_box p q k)

/-- Sign of a vertex. -/
def sg (u : ℕ × ℕ) : ℤ := if (u.1 + u.2) % 2 = 0 then 1 else -1

lemma gB_expand (u w : ℕ × ℕ) (hu1 : 1 ≤ u.1) (hu2 : 1 ≤ u.2) :
    gB 0 u w = sg u * ((if w = (u.1 + 1, u.2) then 1 else 0) + (if w = (u.1 - 1, u.2) then 1 else 0) -
      (if w = (u.1, u.2 + 1) then 1 else 0) - (if w = (u.1, u.2 - 1) then 1 else 0)) := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨w1, w2⟩ := w
  simp only at hu1 hu2
  unfold gB HN VN sg; simp only [Prod.mk.injEq]
  split_ifs <;> omega

lemma BQ_mulVec (x : Fin (p * q) → ℚ) (k : Fin (p * q)) :
    (BQ p q *ᵥ x) k = (sg (crd p q k) : ℚ) *
      (gvQ p q x ((crd p q k).1 + 1, (crd p q k).2) + gvQ p q x ((crd p q k).1 - 1, (crd p q k).2) -
        gvQ p q x ((crd p q k).1, (crd p q k).2 + 1) - gvQ p q x ((crd p q k).1, (crd p q k).2 - 1)) := by
  have hb := crd_box p q k
  set u := crd p q k with hu
  have e : ∀ l, BQ p q k l * x l = (sg u : ℚ) * ((if crd p q l = (u.1 + 1, u.2) then x l else 0) +
      (if crd p q l = (u.1 - 1, u.2) then x l else 0) - (if crd p q l = (u.1, u.2 + 1) then x l else 0) -
      (if crd p q l = (u.1, u.2 - 1) then x l else 0)) := fun l => by
    simp only [BQ, Matrix.map_apply, gridBs]
    rw [← hu, gB_expand u (crd p q l) hb.1 hb.2.2.1]
    push_cast
    split_ifs <;> ring
  simp only [Matrix.mulVec, dotProduct, e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_crd_iteQ]
  rfl

lemma Hq_rowv (x : Fin (p * q) → ℚ) (i : ℕ) (j : Fin q) :
    (Hq q *ᵥ rowv p q x i) j = gvQ p q x (i, j.val) + gvQ p q x (i, j.val + 2) := by
  simp only [Matrix.mulVec, dotProduct, Hq, rowv]
  rw [Fin.sum_univ_eq_sum_range (fun n => (if j.val + 1 = n ∨ n + 1 = j.val then (1 : ℚ) else 0) *
    gvQ p q x (i, n + 1)) q]
  have e : ∀ n, (if j.val + 1 = n ∨ n + 1 = j.val then (1 : ℚ) else 0) * gvQ p q x (i, n + 1) =
      (if j.val + 1 = n then gvQ p q x (i, j.val + 2) else 0) +
      (if n + 1 = j.val then gvQ p q x (i, j.val) else 0) := fun n => by
    by_cases h1 : j.val + 1 = n
    · subst h1
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg (by omega), one_mul, add_zero]
    · by_cases h2 : n + 1 = j.val
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, h2]; ring
      · rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range]
  have e2 : (∑ n ∈ Finset.range q, if n + 1 = j.val then gvQ p q x (i, j.val) else 0) = gvQ p q x (i, j.val) := by
    rcases Nat.eq_zero_or_pos j.val with h0 | h0
    · rw [Finset.sum_eq_zero (fun n _ => by rw [if_neg (by omega)]), h0]
      simp [gvQ, InBox]
    · rw [Finset.sum_eq_single (j.val - 1) (fun n _ hn => by rw [if_neg (by omega)])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos (by omega)]
  rw [e2]
  have hj := j.isLt
  split_ifs with h
  · ring
  · have h0 : gvQ p q x (i, j.val + 2) = 0 := by
      unfold gvQ; rw [dif_neg]; unfold InBox; simp only; omega
    rw [h0]; ring

/-- Row form of the grid equations. -/
lemma BQ_mulVec_row (x : Fin (p * q) → ℚ) (k : Fin (p * q)) :
    (BQ p q *ᵥ x) k = (sg (crd p q k) : ℚ) *
      (rowv p q x ((crd p q k).1 + 1) ⟨(crd p q k).2 - 1, by have := crd_box p q k; unfold InBox at this; omega⟩ +
       rowv p q x ((crd p q k).1 - 1) ⟨(crd p q k).2 - 1, by have := crd_box p q k; unfold InBox at this; omega⟩ -
       (Hq q *ᵥ rowv p q x (crd p q k).1) ⟨(crd p q k).2 - 1, by have := crd_box p q k; unfold InBox at this; omega⟩) := by
  have hb := crd_box p q k; unfold InBox at hb
  rw [BQ_mulVec, Hq_rowv]
  simp only [rowv, Fin.val_mk, show (crd p q k).2 - 1 + 1 = (crd p q k).2 by omega,
    show (crd p q k).2 - 1 + 2 = (crd p q k).2 + 1 by omega]
  ring

lemma sg_ne (u : ℕ × ℕ) : (sg u : ℚ) ≠ 0 := by unfold sg; split_ifs <;> norm_num

lemma toGQ_row0 (x : Fin (p * q) → ℚ) : rowv p q x 0 = 0 := by
  funext j; simp [rowv, gvQ, InBox]

lemma toGQ_rowtop (x : Fin (p * q) → ℚ) : rowv p q x (p + 1) = 0 := by
  funext j; simp [rowv, gvQ, InBox]

/-- Kernel vectors propagate. -/
lemma ker_rows (x : Fin (p * q) → ℚ) (hx : BQ p q *ᵥ x = 0) :
    ∀ i, i ≤ p + 1 → rowv p q x i = Pm q i *ᵥ rowv p q x 1 ∧
      (i + 1 ≤ p + 1 → rowv p q x (i + 1) = Pm q (i + 1) *ᵥ rowv p q x 1) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨by rw [toGQ_row0]; simp [Pm], fun _ => by simp [Pm]⟩
  | succ i ih =>
    intro hi
    obtain ⟨h0, h1⟩ := ih (by omega)
    refine ⟨h1 hi, fun hi2 => ?_⟩
    -- the grid equation in row `i + 1`
    have hrow : rowv p q x (i + 2) = Hq q *ᵥ rowv p q x (i + 1) - rowv p q x i := by
      funext j
      have hk : InBox p q (i + 1, j.val + 1) := ⟨by omega, by omega, by omega, by omega⟩
      have := congrFun hx (ofBox p q _ hk)
      rw [BQ_mulVec_row] at this
      simp only [crd_ofBox, Pi.zero_apply, mul_eq_zero, sg_ne, false_or] at this
      simp only [Pi.sub_apply]
      have e1 : (⟨j.val + 1 - 1, by omega⟩ : Fin q) = j := Fin.ext (by simp)
      simp only [e1, show i + 1 + 1 = i + 2 by ring, show i + 1 - 1 = i by omega] at this
      linarith
    rw [hrow, h1 hi, h0, Pm_succ_succ, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- The vector with prescribed first row. -/
def xOf (y : Fin q → ℚ) : Fin (p * q) → ℚ := fun k =>
  (Pm q (crd p q k).1 *ᵥ y) ⟨(crd p q k).2 - 1, by have := crd_box p q k; unfold InBox at this; omega⟩

lemma rowv_xOf (y : Fin q → ℚ) (hy : Pm q (p + 1) *ᵥ y = 0) :
    ∀ i, i ≤ p + 1 → rowv p q (xOf p q y) i = Pm q i *ᵥ y := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [toGQ_row0]; simp [Pm]
  rcases Nat.lt_or_ge i (p + 1) with hip | hip
  · funext j
    have hk : InBox p q (i, j.val + 1) := ⟨hi0, by omega, by omega, by omega⟩
    simp only [rowv, gvQ, dif_pos hk, xOf, crd_ofBox]
    congr 1
  · rw [show i = p + 1 by omega, toGQ_rowtop, hy]

lemma xOf_mem (y : Fin q → ℚ) (hy : Pm q (p + 1) *ᵥ y = 0) : BQ p q *ᵥ xOf p q y = 0 := by
  funext k
  have hb := crd_box p q k; unfold InBox at hb
  rw [BQ_mulVec_row, rowv_xOf p q y hy _ (by omega), rowv_xOf p q y hy _ (by omega),
    rowv_xOf p q y hy _ (by omega), Matrix.mulVec_mulVec]
  have hrec := Pm_succ_succ q ((crd p q k).1 - 1)
  rw [show (crd p q k).1 - 1 + 2 = (crd p q k).1 + 1 by omega,
    show (crd p q k).1 - 1 + 1 = (crd p q k).1 by omega] at hrec
  rw [hrec, Matrix.sub_mulVec]
  simp

/-- **The kernel of the grid quiver** is the kernel of `Pm q (p + 1)` (first rows). -/
def kerEquiv : LinearMap.ker (BQ p q).mulVecLin ≃ₗ[ℚ] LinearMap.ker (Pm q (p + 1)).mulVecLin where
  toFun x := ⟨rowv p q x.1 1, by
    have hx : BQ p q *ᵥ x.1 = 0 := x.2
    show Pm q (p + 1) *ᵥ rowv p q x.1 1 = 0
    rw [← (ker_rows p q x.1 hx (p + 1) le_rfl).1, toGQ_rowtop]⟩
  invFun y := ⟨xOf p q y.1, xOf_mem p q y.1 y.2⟩
  map_add' x y := by
    apply Subtype.ext; funext j
    simp only [rowv, gvQ, Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    apply Subtype.ext; funext j
    simp only [rowv, gvQ, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  left_inv x := by
    apply Subtype.ext; funext k
    have hx : BQ p q *ᵥ x.1 = 0 := x.2
    have hb := crd_box p q k; unfold InBox at hb
    show (Pm q (crd p q k).1 *ᵥ rowv p q x.1 1) _ = x.1 k
    rw [← (ker_rows p q x.1 hx _ (by omega)).1]
    simp only [rowv, gvQ, Fin.val_mk, show (crd p q k).2 - 1 + 1 = (crd p q k).2 by omega]
    rw [dif_pos (by exact crd_box p q k)]
    simp
  right_inv y := by
    apply Subtype.ext
    show rowv p q (xOf p q y.1) 1 = y.1
    have hy : Pm q (p + 1) *ᵥ y.1 = 0 := y.2
    rw [rowv_xOf p q y.1 hy 1 (by omega)]; simp [Pm]

/-- Rank relation between the grid quiver and `Pm q (p + 1)`. -/
theorem rank_BQ (p q : ℕ) : (BQ p q).rank + q = p * q + (Pm q (p + 1)).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (BQ p q).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (Pm q (p + 1)).mulVecLin
  rw [(kerEquiv p q).finrank_eq] at h1
  simp only [Module.finrank_fin_fun] at h1 h2
  unfold Matrix.rank
  omega

end kernel

/-! ### Transposition and the Euclidean algorithm -/

lemma gB_swap0 (u v : ℕ × ℕ) : gB 0 (u.2, u.1) (v.2, v.1) = -gB 0 u v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  unfold gB HN VN; simp only; split_ifs <;> omega

/-- Transposition of the box. -/
def tau (p q : ℕ) : Fin (q * p) ≃ Fin (p * q) where
  toFun k := ofBox p q ((crd q p k).2, (crd q p k).1) (inBox_swap.mpr (crd_box q p k))
  invFun l := ofBox q p ((crd p q l).2, (crd p q l).1) (inBox_swap.mpr (crd_box p q l))
  left_inv k := crd_inj q p (by simp)
  right_inv l := crd_inj p q (by simp)

lemma gridBs_tr (p q : ℕ) : gridBs q p 0 = -((gridBs p q 0).submatrix (tau p q) (tau p q)) := by
  ext k l
  simp only [gridBs, Matrix.neg_apply, Matrix.submatrix_apply, tau, Equiv.coe_fn_mk, crd_ofBox]
  rw [gB_swap0, neg_neg]

theorem rank_BQ_swap (p q : ℕ) : (BQ q p).rank = (BQ p q).rank := by
  have h : BQ q p = -((BQ p q).submatrix (tau p q) (tau p q)) := by
    unfold BQ; rw [gridBs_tr p q]; ext k l; simp
  have h' : -((BQ p q).submatrix (tau p q) (tau p q)) =
      (BQ p q).submatrix (tau p q) (tau p q) * (-1 : Matrix (Fin (q * p)) (Fin (q * p)) ℚ) := by
    rw [Matrix.mul_neg, Matrix.mul_one]
  have hu : IsUnit ((-1 : Matrix (Fin (q * p)) (Fin (q * p)) ℚ).det) :=
    isUnit_iff_ne_zero.mpr (by simp [Matrix.det_neg])
  rw [h, h', Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu, Matrix.rank_submatrix]

/-- The nullity of the grid `(a - 1) × (b - 1)` (via the strip). -/
noncomputable def fN (a b : ℕ) : ℕ := (b - 1) - (Pm (b - 1) a).rank

lemma rank_Pm_le (q i : ℕ) : (Pm q i).rank ≤ q := by
  simpa using Matrix.rank_le_width (Pm q i)

lemma fN_swap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : fN a b = fN b a := by
  have h1 := rank_BQ (a - 1) (b - 1)
  have h2 := rank_BQ (b - 1) (a - 1)
  have h3 := rank_BQ_swap (a - 1) (b - 1)
  have h4 := rank_Pm_le (b - 1) a
  have h5 := rank_Pm_le (a - 1) b
  rw [Nat.sub_add_cancel ha] at h1
  rw [Nat.sub_add_cancel hb] at h2
  have hc : (b - 1) * (a - 1) = (a - 1) * (b - 1) := Nat.mul_comm _ _
  unfold fN
  omega

lemma fN_shift {a b : ℕ} (hb : 1 ≤ b) : fN (a + b) b = fN a b := by
  unfold fN
  have := rank_Pm_shift (b - 1) a
  rw [show b - 1 + 1 + a = a + b by omega] at this
  rw [this]

lemma fN_self {b : ℕ} (hb : 1 ≤ b) : fN b b = b - 1 := by
  unfold fN
  have := rank_Pm_top (b - 1)
  rw [show b - 1 + 1 = b by omega] at this
  rw [this]; rfl

theorem fN_gcd : ∀ n a b, a + b = n → 1 ≤ a → 1 ≤ b → fN a b = Nat.gcd a b - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · rw [fN_swap ha hb, Nat.gcd_comm]
      obtain ⟨c, rfl⟩ : ∃ c, b = c + a := ⟨b - a, by omega⟩
      rw [fN_shift ha, ih (c + a) (by omega) c a rfl (by omega) ha]
      rw [Nat.gcd_comm (c + a) a, Nat.gcd_comm c a]
      simp
    · rw [fN_self ha, Nat.gcd_self]
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
      rw [fN_shift hb, ih (c + b) (by omega) c b rfl (by omega) hb]
      simp

/-- **The rank of the square grid** (P1-PROOF §4): `rank B₀ = μ - gcd(a, b) + 1` over `ℚ`, where `a = p + 1`,
`b = q + 1`, `μ = p q`. -/
theorem rankQ_grid (p q : ℕ) : FPST.rankQ (gridBs p q 0) = p * q + 1 - Nat.gcd (p + 1) (q + 1) := by
  have h1 := rank_BQ p q
  have h2 := fN_gcd _ (p + 1) (q + 1) rfl (by omega) (by omega)
  have h3 := rank_Pm_le q (p + 1)
  have hg : 1 ≤ Nat.gcd (p + 1) (q + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have h2' : q - (Pm q (p + 1)).rank = Nat.gcd (p + 1) (q + 1) - 1 := by
    unfold fN at h2; simpa using h2
  show (BQ p q).rank = _
  omega

end QuiverMutation.FPSTDec
