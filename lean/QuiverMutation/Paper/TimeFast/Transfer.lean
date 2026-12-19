import QuiverMutation.Paper.Time.CostMain
import QuiverMutation.Paper.TimeFast.Bill

/-!
# Transfer of the schoolbook bounds of the non-descent steps to the fast bill

The bills of steps 1–5 (`ndBill mb n β`) and of step 2's test (`psdBill mb n s`) are sums of products of
`mb`-free coefficients with values `mb(a, b)` at arguments `a, b ≥ 1` (through `opB` and `hvalStep`). The fast bill
is not bounded by a constant times the schoolbook bill (its logarithm grows with the arguments), but with
`φ(t) = 2t(⌊log₂ t⌋ + 2)` (`phiB`), which is superadditive and satisfies `kφ(a) ≤ φ(ka)` and `t ≤ φ(t)`:

* `tr_fastBill`: `fastBill a b ≤ φ(ab)` for `a, b ≥ 1`;
* `tr_ndBill`: `ndBill fastBill n β ≤ φ(ndBill mulBill n β)`; `tr_psdBill`: the same for `psdBill`;
* `ndFast_le`: with PAPF's `ndBill_le` (`≤ 2·10¹² n¹⁵λ³`): `ndBill fastBill n β ≤ 2.28·10¹⁴ n¹⁵λ³(⌊log₂(nλ)⌋ + 1)`;
* `psdFast_le`: `psdBill fastBill n (size β) ≤ 11760 n⁵λ²(⌊log₂(nλ)⌋ + 1)`.
-/

namespace QuiverMutation.Paper

/-- `φ(t) = 2t(⌊log₂ t⌋ + 2)`: the transfer function from schoolbook to fast-multiplication bills. -/
def phiB (t : ℕ) : ℕ := 2 * t * (Nat.log 2 t + 2)

/-- `x` is at most `φ(y)`. -/
def Tr (x y : ℕ) : Prop := x ≤ phiB y

lemma le_phiB (t : ℕ) : t ≤ phiB t := by
  unfold phiB
  calc t = 1 * t * 1 := by ring
    _ ≤ 2 * t * (Nat.log 2 t + 2) := Nat.mul_le_mul (by omega) (by omega)

lemma phiB_mono {a b : ℕ} (h : a ≤ b) : phiB a ≤ phiB b := by
  unfold phiB
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.add_le_add_right (log_mono h) _)

lemma phiB_add (a b : ℕ) : phiB a + phiB b ≤ phiB (a + b) := by
  unfold phiB
  have h1 : 2 * a * (Nat.log 2 a + 2) ≤ 2 * a * (Nat.log 2 (a + b) + 2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (log_mono (by omega)) _)
  have h2 : 2 * b * (Nat.log 2 b + 2) ≤ 2 * b * (Nat.log 2 (a + b) + 2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (log_mono (by omega)) _)
  have e : 2 * a * (Nat.log 2 (a + b) + 2) + 2 * b * (Nat.log 2 (a + b) + 2) =
      2 * (a + b) * (Nat.log 2 (a + b) + 2) := by ring
  omega

lemma phiB_mul (k a : ℕ) : k * phiB a ≤ phiB (k * a) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  unfold phiB
  have h : Nat.log 2 a ≤ Nat.log 2 (k * a) := log_mono (Nat.le_mul_of_pos_left _ hk)
  calc k * (2 * a * (Nat.log 2 a + 2)) = 2 * (k * a) * (Nat.log 2 a + 2) := by ring
    _ ≤ 2 * (k * a) * (Nat.log 2 (k * a) + 2) := Nat.mul_le_mul_left _ (by omega)

namespace Tr

lemma refl (x : ℕ) : Tr x x := le_phiB x

lemma add {x x' y y' : ℕ} (h : Tr x y) (h' : Tr x' y') : Tr (x + x') (y + y') :=
  (Nat.add_le_add h h').trans (phiB_add y y')

lemma mul_left (k : ℕ) {x y : ℕ} (h : Tr x y) : Tr (k * x) (k * y) :=
  (Nat.mul_le_mul_left k h).trans (phiB_mul k y)

lemma mul_right (k : ℕ) {x y : ℕ} (h : Tr x y) : Tr (x * k) (y * k) := by
  have := mul_left k h
  unfold Tr at this ⊢
  rwa [mul_comm x k, mul_comm y k]

lemma le_right {x y y' : ℕ} (h : Tr x y) (hy : y ≤ y') : x ≤ phiB y' := h.trans (phiB_mono hy)

end Tr

/-- **One fast product against one schoolbook product**: `fastBill a b ≤ φ(ab)` for `a, b ≥ 1`. -/
lemma tr_fastBill {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Tr (fastBill a b) (mulBill a b) := by
  unfold Tr fastBill mulBill phiB
  have hab : a + b ≤ 2 * (a * b) := by nlinarith
  have hlog : Nat.log 2 (a + b) ≤ Nat.log 2 (a * b) + 1 := by
    apply log_le_of_lt_two_pow
    have := lt_two_pow_log (a * b)
    rw [pow_succ] at this ⊢
    omega
  calc (a + b) * (Nat.log 2 (a + b) + 1) ≤ (2 * (a * b)) * (Nat.log 2 (a * b) + 2) :=
        Nat.mul_le_mul hab (by omega)
    _ = 2 * (a * b) * (Nat.log 2 (a * b) + 2) := rfl

lemma tr_opB (a b : ℕ) : Tr (opB fastBill a b) (opB mulBill a b) := by
  unfold opB
  exact Tr.add (Tr.add (Tr.add (tr_fastBill (by omega) (by omega)) (Tr.refl _)) (Tr.refl _)) (Tr.refl _)

lemma tr_hvalStep (ℓ S sN P : ℕ) : Tr (hvalStep fastBill ℓ S sN P) (hvalStep mulBill ℓ S sN P) := by
  unfold hvalStep
  exact Tr.add (tr_fastBill (by omega) (by omega)) (Tr.refl _)

/-- The structural transfer tactic: split sums and coefficient products, close bill leaves by `tr_opB`,
`tr_hvalStep`, and bill-free leaves by `Tr.refl`. -/
macro "tr_tac" : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact Tr.refl _
    | with_reducible exact tr_opB _ _
    | with_reducible exact tr_hvalStep _ _ _ _
    | with_reducible apply Tr.add
    | with_reducible apply Tr.mul_left
    | with_reducible apply Tr.mul_right))

/-- **Steps 1 and 3–5: fast bill against schoolbook bill**: `ndBill fastBill n β ≤ φ(ndBill mulBill n β)`. -/
theorem tr_ndBill (n β : ℕ) : Tr (ndBill fastBill n β) (ndBill mulBill n β) := by
  unfold ndBill fBill precBill rootBill adjBill orderBill detCheckBill step5Bill trialBill sturmBill vatBill
    hvalBill derivBill nextRemBill elimBill
  tr_tac

/-- **Step 2's test: fast bill against schoolbook bill.** -/
theorem tr_psdBill (n s : ℕ) : Tr (psdBill fastBill n s) (psdBill mulBill n s) := by
  unfold psdBill elimBill
  tr_tac

end QuiverMutation.Paper
