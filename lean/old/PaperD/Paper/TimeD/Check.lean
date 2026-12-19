import QuiverMutation.Paper.TimeD.CostOps
import QuiverMutation.Paper.Spectral.Perron
import QuiverMutation.Plane.Bit.PivotCost
import QuiverMutation.DyadicDecide.Basic

/-!
# Algorithm 8.1, step 6: the final check, with bit costs

Paper, Algorithm 8.1 step 6: "If some run outputs `W` such that the acyclic quiver of `V = WᵀUW` is connected and
`G_V` is indefinite, answer yes. … (By Proposition 5.4, `V` is obtuse. So `G_V` is indefinite as soon as some
`|V_ij| ≥ 3`, because of the principal `2×2` minor `4 - V_ij²`; otherwise its entries are at most `2` in absolute
value.)" and proof of Theorem 8.3: "The final check is cheaper: `G_V` is indefinite if some `|V_ij| ≥ 3`, and
otherwise the test is an elimination on entries at most `2`."

`checkC V`: `V` is the matrix `WᵀUW` of the output (read off the contact matrix by `descentVC`). The acyclic quiver
of `V` is `Vᵀ - V`; its connectedness is decided by `Dyadic.isConnectedB` on its zero pattern; `G_V = V + Vᵀ`.
The elimination is the symmetric pivoting of `Plane.Laurent.classify` (`wild` exactly when the form is not
positive semidefinite), costed by `Plane.Bit.classC` with the library bill `pivotBill` (all its numbers have
`O(n²)` bits, independent of the input size).

* `checkC_val`: for `V` upper unitriangular, `(checkC V).val = true ↔ IsConnected (Vᵀ - V) ∧ Indefinite (V + Vᵀ)`
  (this is `GoodV V` of `Paper/Main/Alg.lean`).
* `checkC_cost`: if the entries of `V` have at most `K` bits, the check costs at most `checkBound n K`.
-/

namespace QuiverMutation.Paper

open Matrix
open QuiverMutation.LinAlg (bits addC subC)

variable {n : ℕ}

/-- **The check of step 6 of Algorithm 8.1**, costed. -/
def checkC (V : Mat n) : Costed Bool := do
  -- the acyclic quiver `Vᵀ - V`, its zero pattern, and connectedness (`n` rounds over `n²` pairs)
  let D ← famC fun i j => subC (V j i) (V i j)
  tick (∑ i, ∑ j, (bits (D i j) + 1))
  tick (n ^ 3 * (Nat.size n + 1))
  let conn := Dyadic.isConnectedB (Matrix.of fun i j => if D i j = 0 then (0 : ℤ) else 1)
  -- the shortcut: some `|V_ij| ≥ 3`
  tick (∑ i, ∑ j, (bits (V i j) + 3))
  if ∃ i j, 3 ≤ |V i j| then pure conn
  else
    -- elimination on `G_V = V + Vᵀ`
    let G ← famC fun i j => addC (V i j) (V j i)
    let m ← Plane.Bit.classC n (Plane.Laurent.ratM (Matrix.of G)) Finset.univ
    pure (conn && decide (m = .wild))

/-! ### Value -/

lemma conn_iff (V : Mat n) :
    Dyadic.isConnectedB (Matrix.of fun i j => if V j i - V i j = 0 then (0 : ℤ) else 1) = true ↔
      IsConnected (Vᵀ - V) := by
  rw [Dyadic.isConnectedB_iff]
  · constructor
    · apply Dyadic.isConnected_congr
      intro i j _
      simp only [Matrix.of_apply, sub_apply, transpose_apply]
      split_ifs with h <;> simp [h]
    · apply Dyadic.isConnected_congr
      intro i j _
      simp only [Matrix.of_apply, sub_apply, transpose_apply]
      split_ifs with h <;> simp [h]
  · intro i j h
    simp only [Matrix.of_apply] at h ⊢
    split_ifs at h ⊢ with h1 h2 <;> first | exact absurd rfl h | (exfalso; omega) | simp

/-- The real form of an integer matrix at a rational vector is the rational form. -/
lemma form_cast (A : Mat n) (x : Fin n → ℚ) :
    (fun i => (x i : ℝ)) ⬝ᵥ (toReal A *ᵥ fun i => (x i : ℝ)) =
      ((Plane.Laurent.form (Plane.Laurent.ratM A) x : ℚ) : ℝ) := by
  simp only [Plane.Laurent.form, Plane.Laurent.ratM, dotProduct, mulVec, toReal, Matrix.map_apply,
    Int.coe_castRingHom, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

lemma form_single (A : Mat n) (i : Fin n) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (toReal A *ᵥ Pi.single i 1) = A i i := by
  rw [mulVec_single_one, single_dotProduct]
  simp [toReal]

/-- `G_V` for `V` upper unitriangular: `2` on the diagonal. -/
lemma G_diag {V : Mat n} (hV : IsUnitri V) (i : Fin n) : (V + Vᵀ) i i = 2 := by
  simp [hV.diag i]

/-- If some `|V_ij| ≥ 3` (`V` upper unitriangular), then `G_V` is indefinite: the minor `4 - V_ij²`. -/
lemma indefinite_of_big {V : Mat n} (hV : IsUnitri V) {i j : Fin n} (h : 3 ≤ |V i j|) :
    Indefinite (V + Vᵀ) := by
  have hij : i < j := by
    rcases lt_trichotomy i j with h1 | rfl | h1
    · exact h1
    · rw [hV.diag i] at h; norm_num at h
    · rw [hV.lower i j h1] at h; norm_num at h
  have hji : V j i = 0 := hV.lower j i hij
  refine ⟨?_, ⟨Pi.single i 1, by rw [form_single, G_diag hV]; norm_num⟩⟩
  set ε : ℝ := if 0 ≤ V i j then 1 else -1
  refine ⟨(Pi.single i 1 : Fin n → ℝ) - ε • (Pi.single j 1 : Fin n → ℝ), ?_⟩
  have hne : i ≠ j := ne_of_lt hij
  simp only [mulVec_sub, mulVec_smul, mulVec_single_one, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, single_dotProduct, smul_eq_mul, one_mul]
  simp only [col_apply, toReal, Matrix.map_apply, Matrix.add_apply, transpose_apply, hV.diag, hji,
    Int.coe_castRingHom]
  push_cast
  by_cases hs : 0 ≤ V i j
  · have h3 : (3 : ℝ) ≤ V i j := by
      have : (3 : ℤ) ≤ V i j := by rwa [abs_of_nonneg hs] at h
      exact_mod_cast this
    simp only [ε, if_pos hs]; nlinarith
  · have h3 : (V i j : ℝ) ≤ -3 := by
      have : (3 : ℤ) ≤ -V i j := by rwa [abs_of_neg (by omega)] at h
      have : V i j ≤ -3 := by omega
      exact_mod_cast this
    simp only [ε, if_neg hs]; nlinarith

/-- Without the shortcut, `G_V` is indefinite iff the elimination finds it not positive semidefinite. -/
lemma indefinite_iff_wild {V : Mat n} (hV : IsUnitri V) :
    Indefinite (V + Vᵀ) ↔
      Plane.Laurent.classify n (Plane.Laurent.ratM (V + Vᵀ)) Finset.univ = .wild := by
  have hs : ∀ i j, Plane.Laurent.ratM (V + Vᵀ) i j = Plane.Laurent.ratM (V + Vᵀ) j i := by
    intro i j; simp [Plane.Laurent.ratM, add_comm]
  have hspec := Plane.Laurent.classify_spec n (Plane.Laurent.ratM (V + Vᵀ)) Finset.univ (by simp) hs
  constructor
  · rintro ⟨⟨x, hx⟩, -⟩
    obtain ⟨v, hv⟩ := exists_int_of_real_neg hx
    revert hspec
    cases Plane.Laurent.classify n (Plane.Laurent.ratM (V + Vᵀ)) Finset.univ with
    | wild => intro; rfl
    | regular o =>
      intro hspec
      exfalso
      have hpos := hspec.1 (fun i => (v i : ℚ)) (fun i hi => absurd (Finset.mem_univ i) hi)
      have : (Plane.Laurent.form (Plane.Laurent.ratM (V + Vᵀ)) fun i => (v i : ℚ)) = (bil (V + Vᵀ) v v : ℚ) := by
        simp [Plane.Laurent.form, Plane.Laurent.ratM, bil, dotProduct, mulVec]
      rw [this] at hpos
      have : (0 : ℚ) ≤ (bil (V + Vᵀ) v v : ℚ) := hpos
      have : 0 ≤ bil (V + Vᵀ) v v := by exact_mod_cast this
      omega
    | excess =>
      intro hspec
      exfalso
      have hpos := hspec.1 (fun i => (v i : ℚ)) (fun i hi => absurd (Finset.mem_univ i) hi)
      have : (Plane.Laurent.form (Plane.Laurent.ratM (V + Vᵀ)) fun i => (v i : ℚ)) = (bil (V + Vᵀ) v v : ℚ) := by
        simp [Plane.Laurent.form, Plane.Laurent.ratM, bil, dotProduct, mulVec]
      rw [this] at hpos
      have : (0 : ℚ) ≤ (bil (V + Vᵀ) v v : ℚ) := hpos
      have : 0 ≤ bil (V + Vᵀ) v v := by exact_mod_cast this
      omega
  · intro hw
    rw [hw] at hspec
    have hnp : ¬ Plane.Laurent.Positive (Plane.Laurent.ratM (V + Vᵀ)) Finset.univ := hspec
    simp only [Plane.Laurent.Positive, not_forall, not_le] at hnp
    obtain ⟨x, -, hx⟩ := hnp
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exfalso
        have : Plane.Laurent.form (Plane.Laurent.ratM (V + Vᵀ)) x = 0 := by
          simp [Plane.Laurent.form, dotProduct]
        rw [this] at hx; exact lt_irrefl _ hx
      · exact h
    refine ⟨⟨fun i => (x i : ℝ), ?_⟩, ⟨Pi.single ⟨0, hn⟩ 1, ?_⟩⟩
    · rw [form_cast]; exact_mod_cast hx
    · rw [form_single, G_diag hV]; norm_num

/-- **The value of the check.** For `V` upper unitriangular (as `V = WᵀUW` is for an output `W` of
Algorithm 5.2, Proposition 5.4), the check answers yes iff the acyclic quiver `Vᵀ - V` of `V` is connected and
`G_V = V + Vᵀ` is indefinite (`GoodV V`). -/
theorem checkC_val {V : Mat n} (hV : IsUnitri V) :
    (checkC V).val = true ↔ IsConnected (Vᵀ - V) ∧ Indefinite (V + Vᵀ) := by
  have hc := conn_iff V
  simp only [checkC, Costed.val_bind, val_famC, LinAlg.val_subC]
  by_cases hb : ∃ i j, 3 ≤ |V i j|
  · obtain ⟨i, j, hij⟩ := hb
    rw [if_pos ⟨i, j, hij⟩]
    simp only [Costed.val_pure]
    exact ⟨fun h => ⟨hc.1 h, indefinite_of_big hV hij⟩, fun h => hc.2 h.1⟩
  · rw [if_neg hb]
    simp only [Costed.val_bind, val_famC, LinAlg.val_addC, Plane.Bit.class_val, Costed.val_pure,
      Bool.and_eq_true, decide_eq_true_eq]
    have e : (Matrix.of fun i j => V i j + V j i) = V + Vᵀ := by ext i j; simp
    rw [e]
    exact and_congr hc (indefinite_iff_wild hV).symm

/-! ### Cost -/

/-- The bound of `checkC_cost` (`K` bounds the bit lengths of the entries of `V`): the subtractions, zero tests
and the closure for connectedness, the shortcut scan, the additions of `G_V`, and the elimination (library bill
`pivotBill` for `n` pivots on entries at most `4 ≤ 2²`). -/
def checkBound (n K : ℕ) : ℕ :=
  n * (n * (2 * K + 1)) + n * (n * (K + 2)) + n ^ 3 * (Nat.size n + 1) + n * (n * (K + 3)) + n * (n * 5) +
    n * Plane.Bit.pivotBill n (2 * (Plane.Bit.ratW n 2 + 1))

/-- **The cost of the check.** -/
theorem checkC_cost (V : Mat n) {K : ℕ} (hK : ∀ i j, Nat.size (V i j).natAbs ≤ K) :
    (checkC V).cost ≤ checkBound n K := by
  have hb : ∀ i j, bits (V i j) ≤ K := hK
  have hD : ∀ i j, bits (V j i - V i j) ≤ K + 1 := fun i j => bits_sub_le' _ _ (hb j i) (hb i j)
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (subC (V j i) (V i j)).cost ≤ n * (n * (2 * K + 1)) := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * K + 1) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          simp only [LinAlg.cost_subC]; have := hb j i; have := hb i j; omega
      _ = _ := by simp
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (bits (V j i - V i j) + 1) ≤ n * (n * (K + 2)) := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (K + 2) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          have := hD i j; omega
      _ = _ := by simp
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (bits (V i j) + 3) ≤ n * (n * (K + 3)) := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (K + 3) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          have := hb i j; omega
      _ = _ := by simp
  simp only [checkC, Costed.cost_bind, cost_famC, val_famC, LinAlg.val_subC, cost_tick, Costed.val_bind,
    val_tick]
  unfold checkBound
  split_ifs with hbig
  · simp only [Costed.cost_pure]; omega
  push Not at hbig
  have hsmall : ∀ i j, |V i j| ≤ 2 := fun i j => by have := hbig i j; omega
  have h4 : ∑ i : Fin n, ∑ j : Fin n, (addC (V i j) (V j i)).cost ≤ n * (n * 5) := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 5 := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          simp only [LinAlg.cost_addC]
          have e1 : bits (V i j) ≤ 2 := (bits_le_of_abs (H := 2) (by exact_mod_cast hsmall i j)).trans (by decide)
          have e2 : bits (V j i) ≤ 2 := (bits_le_of_abs (H := 2) (by exact_mod_cast hsmall j i)).trans (by decide)
          omega
      _ = _ := by simp
  have hnear : ∀ i j, Plane.Bit.near 2 ((Matrix.of fun i j => (addC (V i j) (V j i)).val) i j) := by
    intro i j
    simp only [Matrix.of_apply, LinAlg.val_addC, Plane.Bit.near]
    have := hsmall i j; have := hsmall j i
    calc |V i j + V j i| ≤ |V i j| + |V j i| := abs_add_le _ _
      _ ≤ 2 ^ 2 := by norm_num; linarith
  have h5 : (Plane.Bit.classC n (Plane.Laurent.ratM (Matrix.of fun i j => (addC (V i j) (V j i)).val))
      Finset.univ).cost ≤ n * Plane.Bit.pivotBill n (2 * (Plane.Bit.ratW n 2 + 1)) :=
    Plane.Bit.class_cost hnear n (Plane.Bit.initial _)
  simp only [Costed.cost_bind, cost_famC, Costed.cost_pure, val_famC]
  omega

end QuiverMutation.Paper
