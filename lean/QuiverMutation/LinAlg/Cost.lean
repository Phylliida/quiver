import QuiverMutation.DecideCost

/-!
# Bit-cost primitives for integer linear algebra

The cost model of this folder: every integer operation is charged by the bit sizes of its
operands, `bits a = (Int.natAbs a).size`.

* addition / subtraction of `a, b`: `bits a + bits b + 1`;
* multiplication / exact division of `a, b`: `(bits a + 1) * (bits b + 1)`;
* moving data around (reading an entry, building a list, a vector, a matrix) is free.

All costed programs live in the project's `Costed` monad (`DecideCost.lean`), and costs of
independent sub-computations add up.

The cost bounds use one *uniform operand bound* `W`: if every operand of an operation has
absolute value at most `W`, the operation costs at most `opCost W = (W.size + 1)^2`.
For a dot product, a matrix–vector product and a matrix–matrix product we prove

* `dotC u v`: `n` multiplications and `n` additions, cost `≤ n * (2 * opCost W)`,
* `mulVecC M v`: cost `≤ n * (n * (2 * opCost W))`,
* `matMulC A B`: cost `≤ n * (n * (n * (2 * opCost W)))`,

whenever the entries are bounded by `U`, `V` with `U ≤ W`, `V ≤ W` and `n * (U * V) ≤ W`
(this covers the operands, the products and all partial sums). The `_le_entry` corollaries give
the same with `W = (n + 1) * (E + 1)^2` for entries bounded by `E`.
-/

namespace QuiverMutation.LinAlg

open QuiverMutation Costed Matrix

variable {n : ℕ}

/-! ### Bit sizes -/

/-- The bit length of an integer, `⌈log₂ (|a| + 1)⌉`. -/
def bits (a : ℤ) : ℕ := a.natAbs.size

/-- The uniform price of one operation whose operands are bounded by `W` in absolute value. -/
def opCost (W : ℕ) : ℕ := (W.size + 1) ^ 2

lemma natAbs_le_of_abs_le {a : ℤ} {W : ℕ} (h : |a| ≤ W) : a.natAbs ≤ W := by
  have : (a.natAbs : ℤ) ≤ W := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

lemma bits_le_size {a : ℤ} {W : ℕ} (h : |a| ≤ W) : bits a ≤ W.size :=
  Nat.size_le_size (natAbs_le_of_abs_le h)

lemma size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

lemma size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  rw [Nat.size_le]
  calc a ^ k < (2 ^ a.size) ^ k + 1 :=
        Nat.lt_succ_of_le (Nat.pow_le_pow_left (Nat.lt_size_self a).le k)
    _ ≤ 2 ^ (k * a.size + 1) := by
        rw [← pow_mul, pow_succ, mul_comm a.size k]
        have : 1 ≤ 2 ^ (k * a.size) := Nat.one_le_two_pow
        omega

lemma size_le_self (a : ℕ) : a.size ≤ a := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

lemma opCost_mono {W W' : ℕ} (h : W ≤ W') : opCost W ≤ opCost W' := by
  unfold opCost
  have := size_mono h
  exact Nat.pow_le_pow_left (by omega) 2

/-! ### Costed integer operations -/

/-- Costed addition. -/
def addC (a b : ℤ) : Costed ℤ := ⟨a + b, bits a + bits b + 1⟩
/-- Costed subtraction. -/
def subC (a b : ℤ) : Costed ℤ := ⟨a - b, bits a + bits b + 1⟩
/-- Costed multiplication (schoolbook). -/
def mulC (a b : ℤ) : Costed ℤ := ⟨a * b, (bits a + 1) * (bits b + 1)⟩
/-- Costed exact division (schoolbook; the quotient has at most `bits a` bits). -/
def divC (a b : ℤ) : Costed ℤ := ⟨a / b, (bits a + 1) * (bits b + 1)⟩

@[simp] lemma val_addC (a b : ℤ) : (addC a b).val = a + b := rfl
@[simp] lemma val_subC (a b : ℤ) : (subC a b).val = a - b := rfl
@[simp] lemma val_mulC (a b : ℤ) : (mulC a b).val = a * b := rfl
@[simp] lemma val_divC (a b : ℤ) : (divC a b).val = a / b := rfl
@[simp] lemma cost_addC (a b : ℤ) : (addC a b).cost = bits a + bits b + 1 := rfl
@[simp] lemma cost_subC (a b : ℤ) : (subC a b).cost = bits a + bits b + 1 := rfl
@[simp] lemma cost_mulC (a b : ℤ) : (mulC a b).cost = (bits a + 1) * (bits b + 1) := rfl
@[simp] lemma cost_divC (a b : ℤ) : (divC a b).cost = (bits a + 1) * (bits b + 1) := rfl

/-- Exact division is exact. -/
lemma val_divC_mul {a b : ℤ} (h : b ∣ a) : (divC a b).val * b = a := Int.ediv_mul_cancel h

lemma val_divC_of_dvd {a b c : ℤ} (hb : b ≠ 0) (h : a = c * b) : (divC a b).val = c := by
  simp [h, Int.mul_ediv_cancel _ hb]

private lemma add_le_opCost {x y W : ℕ} (hx : x ≤ W.size) (hy : y ≤ W.size) :
    x + y + 1 ≤ opCost W := by
  unfold opCost; nlinarith

private lemma mul_le_opCost {x y W : ℕ} (hx : x ≤ W.size) (hy : y ≤ W.size) :
    (x + 1) * (y + 1) ≤ opCost W := by
  unfold opCost; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

lemma cost_addC_le {a b : ℤ} {W : ℕ} (ha : |a| ≤ W) (hb : |b| ≤ W) :
    (addC a b).cost ≤ opCost W := add_le_opCost (bits_le_size ha) (bits_le_size hb)

lemma cost_subC_le {a b : ℤ} {W : ℕ} (ha : |a| ≤ W) (hb : |b| ≤ W) :
    (subC a b).cost ≤ opCost W := add_le_opCost (bits_le_size ha) (bits_le_size hb)

lemma cost_mulC_le {a b : ℤ} {W : ℕ} (ha : |a| ≤ W) (hb : |b| ≤ W) :
    (mulC a b).cost ≤ opCost W := mul_le_opCost (bits_le_size ha) (bits_le_size hb)

lemma cost_divC_le {a b : ℤ} {W : ℕ} (ha : |a| ≤ W) (hb : |b| ≤ W) :
    (divC a b).cost ≤ opCost W := mul_le_opCost (bits_le_size ha) (bits_le_size hb)

/-! ### Sums -/

/-- `∑_{a ∈ l} f a`, computing the terms and adding them up (right to left). -/
def sumC {α : Type} : List α → (α → Costed ℤ) → Costed ℤ
  | [], _ => pure 0
  | a :: l, f => do
    let x ← f a
    let s ← sumC l f
    addC x s

@[simp] lemma val_sumC {α : Type} (l : List α) (f : α → Costed ℤ) :
    (sumC l f).val = (l.map fun a => (f a).val).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumC, ih]

lemma abs_listSum_le {α : Type} (l : List α) (g : α → ℤ) (V : ℕ) (h : ∀ a ∈ l, |g a| ≤ V) :
    |(l.map g).sum| ≤ (l.length * V : ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    calc |g a + (l.map g).sum| ≤ |g a| + |(l.map g).sum| := abs_add_le _ _
      _ ≤ V + (l.length * V : ℕ) := add_le_add h1 h2
      _ = ((l.length + 1) * V : ℕ) := by push_cast; ring

lemma cost_sumC_le {α : Type} (l : List α) (f : α → Costed ℤ) {c V W : ℕ}
    (hc : ∀ a ∈ l, (f a).cost ≤ c) (hv : ∀ a ∈ l, |(f a).val| ≤ V) (hW : l.length * V ≤ W) :
    (sumC l f).cost ≤ l.length * (c + opCost W) := by
  induction l with
  | nil => simp [sumC]
  | cons a l ih =>
    simp only [sumC, cost_bind, List.length_cons] at hW ⊢
    have h1 := hc a (by simp)
    have h2 := ih (fun b hb => hc b (by simp [hb])) (fun b hb => hv b (by simp [hb]))
      (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hW)
    have hx : |(f a).val| ≤ W :=
      (hv a (by simp)).trans (by exact_mod_cast le_trans (Nat.le_mul_of_pos_left V (by omega)) hW)
    have hs : |(sumC l f).val| ≤ W := by
      rw [val_sumC]
      refine (abs_listSum_le l _ V fun b hb => hv b (by simp [hb])).trans ?_
      exact_mod_cast le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hW
    have h3 := cost_addC_le hx hs
    rw [Nat.succ_mul]
    omega

/-! ### Vectors and matrices built entry by entry -/

/-- Compute the `n` entries of a vector independently. -/
def vecC (f : Fin n → Costed ℤ) : Costed (Fin n → ℤ) := ⟨fun i => (f i).val, ∑ i, (f i).cost⟩

/-- Compute the `n²` entries of a matrix independently. -/
def matC (f : Fin n → Fin n → Costed ℤ) : Costed (Matrix (Fin n) (Fin n) ℤ) :=
  ⟨Matrix.of fun i j => (f i j).val, ∑ i, ∑ j, (f i j).cost⟩

@[simp] lemma val_vecC (f : Fin n → Costed ℤ) : (vecC f).val = fun i => (f i).val := rfl
@[simp] lemma val_matC (f : Fin n → Fin n → Costed ℤ) :
    (matC f).val = Matrix.of fun i j => (f i j).val := rfl

lemma cost_vecC_le (f : Fin n → Costed ℤ) {c : ℕ} (h : ∀ i, (f i).cost ≤ c) :
    (vecC f).cost ≤ n * c := by
  unfold vecC
  calc ∑ i, (f i).cost ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = n * c := by simp

lemma cost_matC_le (f : Fin n → Fin n → Costed ℤ) {c : ℕ} (h : ∀ i j, (f i j).cost ≤ c) :
    (matC f).cost ≤ n * (n * c) := by
  unfold matC
  calc ∑ i, ∑ j, (f i j).cost ≤ ∑ _i : Fin n, ∑ _j : Fin n, c :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = n * (n * c) := by simp

/-! ### Dot products, matrix–vector and matrix–matrix products -/

/-- Costed dot product: `n` multiplications and `n` additions. -/
def dotC (u v : Fin n → ℤ) : Costed ℤ := sumC (List.finRange n) fun i => mulC (u i) (v i)

@[simp] lemma val_dotC (u v : Fin n → ℤ) : (dotC u v).val = u ⬝ᵥ v := by
  simp [dotC, dotProduct, Fin.sum_univ_def]

lemma abs_dotProduct_le {u v : Fin n → ℤ} {U V : ℕ} (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ V) :
    |u ⬝ᵥ v| ≤ (n * (U * V) : ℕ) := by
  unfold dotProduct
  calc |∑ i, u i * v i| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ((U * V : ℕ) : ℤ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; push_cast
        exact mul_le_mul (hu i) (hv i) (abs_nonneg _) (by positivity)
    _ = (n * (U * V) : ℕ) := by simp

lemma cost_dotC_le {u v : Fin n → ℤ} {U V W : ℕ} (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ V)
    (hUW : U ≤ W) (hVW : V ≤ W) (hW : n * (U * V) ≤ W) :
    (dotC u v).cost ≤ n * (2 * opCost W) := by
  unfold dotC
  have := cost_sumC_le (List.finRange n) (fun i => mulC (u i) (v i)) (c := opCost W)
    (V := U * V) (W := W)
    (fun i _ => cost_mulC_le ((hu i).trans (by exact_mod_cast hUW))
      ((hv i).trans (by exact_mod_cast hVW)))
    (fun i _ => by
      simp only [val_mulC, abs_mul]; push_cast
      exact mul_le_mul (hu i) (hv i) (abs_nonneg _) (by positivity))
    (by simpa using hW)
  simpa [two_mul] using this

/-- Costed matrix–vector product: `n` dot products. -/
def mulVecC (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : Costed (Fin n → ℤ) :=
  vecC fun i => dotC (fun j => M i j) v

@[simp] lemma val_mulVecC (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    (mulVecC M v).val = M *ᵥ v := by
  funext i; simp [mulVecC, mulVec]

lemma abs_mulVec_le {M : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} {U V : ℕ}
    (hM : ∀ i j, |M i j| ≤ U) (hv : ∀ i, |v i| ≤ V) (i : Fin n) :
    |(M *ᵥ v) i| ≤ (n * (U * V) : ℕ) :=
  abs_dotProduct_le (fun j => hM i j) hv

lemma cost_mulVecC_le {M : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} {U V W : ℕ}
    (hM : ∀ i j, |M i j| ≤ U) (hv : ∀ i, |v i| ≤ V)
    (hUW : U ≤ W) (hVW : V ≤ W) (hW : n * (U * V) ≤ W) :
    (mulVecC M v).cost ≤ n * (n * (2 * opCost W)) :=
  cost_vecC_le _ fun i => cost_dotC_le (fun j => hM i j) hv hUW hVW hW

/-- Costed matrix–matrix product: `n²` dot products. -/
def matMulC (A B : Matrix (Fin n) (Fin n) ℤ) : Costed (Matrix (Fin n) (Fin n) ℤ) :=
  matC fun i j => dotC (fun k => A i k) (fun k => B k j)

@[simp] lemma val_matMulC (A B : Matrix (Fin n) (Fin n) ℤ) : (matMulC A B).val = A * B := by
  ext i j; simp [matMulC, mul_apply']

lemma abs_mul_apply_le {A B : Matrix (Fin n) (Fin n) ℤ} {U V : ℕ}
    (hA : ∀ i j, |A i j| ≤ U) (hB : ∀ i j, |B i j| ≤ V) (i j : Fin n) :
    |(A * B) i j| ≤ (n * (U * V) : ℕ) := by
  rw [mul_apply']; exact abs_dotProduct_le (fun k => hA i k) (fun k => hB k j)

lemma cost_matMulC_le {A B : Matrix (Fin n) (Fin n) ℤ} {U V W : ℕ}
    (hA : ∀ i j, |A i j| ≤ U) (hB : ∀ i j, |B i j| ≤ V)
    (hUW : U ≤ W) (hVW : V ≤ W) (hW : n * (U * V) ≤ W) :
    (matMulC A B).cost ≤ n * (n * (n * (2 * opCost W))) :=
  cost_matC_le _ fun i j => cost_dotC_le (fun k => hA i k) (fun k => hB k j) hUW hVW hW

/-! ### The same bounds through a single entry bound `E` -/

/-- The operand bound used for products of vectors/matrices with entries at most `E`. -/
def entryW (n E : ℕ) : ℕ := (n + 1) * ((E + 1) * (E + 1))

lemma le_entryW (n E : ℕ) : E ≤ entryW n E := by
  unfold entryW; nlinarith

lemma mul_le_entryW (n E : ℕ) : n * (E * E) ≤ entryW n E := by
  unfold entryW
  exact Nat.mul_le_mul (Nat.le_succ n) (Nat.mul_le_mul (Nat.le_succ E) (Nat.le_succ E))

lemma size_entryW_le (n E : ℕ) : (entryW n E).size ≤ (n + 1).size + 2 * (E + 1).size := by
  unfold entryW
  have h1 := size_mul_le (n + 1) ((E + 1) * (E + 1))
  have h2 := size_mul_le (E + 1) (E + 1)
  omega

lemma cost_dotC_le_entry {u v : Fin n → ℤ} {E : ℕ} (hu : ∀ i, |u i| ≤ E) (hv : ∀ i, |v i| ≤ E) :
    (dotC u v).cost ≤ 2 * n * ((n + 1).size + 2 * (E + 1).size + 1) ^ 2 := by
  have := cost_dotC_le hu hv (le_entryW n E) (le_entryW n E) (mul_le_entryW n E)
  have h2 : opCost (entryW n E) ≤ ((n + 1).size + 2 * (E + 1).size + 1) ^ 2 :=
    Nat.pow_le_pow_left (by have := size_entryW_le n E; omega) 2
  calc _ ≤ n * (2 * opCost (entryW n E)) := this
    _ ≤ n * (2 * ((n + 1).size + 2 * (E + 1).size + 1) ^ 2) := by gcongr
    _ = _ := by ring

lemma cost_mulVecC_le_entry {M : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} {E : ℕ}
    (hM : ∀ i j, |M i j| ≤ E) (hv : ∀ i, |v i| ≤ E) :
    (mulVecC M v).cost ≤ 2 * n ^ 2 * ((n + 1).size + 2 * (E + 1).size + 1) ^ 2 := by
  calc _ ≤ n * (2 * n * ((n + 1).size + 2 * (E + 1).size + 1) ^ 2) :=
        cost_vecC_le _ fun i => cost_dotC_le_entry (fun j => hM i j) hv
    _ = _ := by ring

lemma cost_matMulC_le_entry {A B : Matrix (Fin n) (Fin n) ℤ} {E : ℕ}
    (hA : ∀ i j, |A i j| ≤ E) (hB : ∀ i j, |B i j| ≤ E) :
    (matMulC A B).cost ≤ 2 * n ^ 3 * ((n + 1).size + 2 * (E + 1).size + 1) ^ 2 := by
  calc _ ≤ n * (n * (2 * n * ((n + 1).size + 2 * (E + 1).size + 1) ^ 2)) :=
        cost_matC_le _ fun i j => cost_dotC_le_entry (fun k => hA i k) (fun k => hB k j)
    _ = _ := by ring

end QuiverMutation.LinAlg
