import QuiverMutation.LinAlg.Cost
import QuiverMutation.LinAlg.Berkowitz
import QuiverMutation.LinAlg.Bounds

/-!
# Characteristic polynomial, adjugate of `X·I − A` and determinant, with bit costs

All three programs run in the `Costed` monad with the bit-cost primitives of `Cost.lean`.

* `berkC n A : Costed (List ℤ)` — Berkowitz: `(berkC n A).val = (List.range (n+1)).map
  A.charpoly.coeff` (`val_berkC_eq`).
* `adjC n A : Costed (List (Matrix …))` — the list `[B_0, …, B_{n-1}]` with
  `adj (X·I − A) = ∑ X^k B_k` (`coeff_adjugate_eq_adjC`), computed by `B_{n-1} = 1`,
  `B_{k-1} = A B_k + p_k I`.
* `detC n A : Costed ℤ` — `(detC n A).val = A.det` (`val_detC`).

Costs, for `|A i j| ≤ E` (`n` the size):
* `berkC`: `≤ 6 n⁴ · opCost W`, `adjC`: `≤ 9 (n+1)⁴ · opCost W`, `detC`: `≤ 7 (n+1)⁴ · opCost W`,
  where `W = (2(n+1)(E+1))^(2n+2)` bounds the absolute value of every operand of every
  operation, so every integer handled has at most `(2n+2)(bits(n+1) + bits(E+1) + 1) + 1` bits;
* explicitly (`*_explicit`): `opCost W ≤ ((2n+2)(bits(n+1) + bits(E+1) + 1) + 2)²`, and
  (`*_poly`) `berkC ≤ 384 (n+1)⁸ (bits E + 1)²`, `adjC ≤ 576 (n+1)⁸ (bits E + 1)²`,
  `detC ≤ 448 (n+1)⁸ (bits E + 1)²`.

Sizes of the intermediate integers (all `≤ W`): the coefficients of the characteristic
polynomials of the trailing principal submatrices (`abs_charpoly_coeff_le_nat`), the Krylov
vectors `M^j c` (`abs_pow_mulVec_le`), the scalars `r ⬝ᵥ M^l c` (`abs_krylov_getD_le`), and the
entries of the `B_k` (`abs_adjCoeff_le_nat`).
-/

namespace QuiverMutation.LinAlg

open QuiverMutation Costed Matrix Polynomial

/-! ### Costed list map -/

/-- Run `f` on every element of a list. -/
def mapC {α β : Type} : List α → (α → Costed β) → Costed (List β)
  | [], _ => pure []
  | a :: l, f => do
    let b ← f a
    let bs ← mapC l f
    pure (b :: bs)

@[simp] lemma val_mapC {α β : Type} (l : List α) (f : α → Costed β) :
    (mapC l f).val = l.map fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapC, ih]

lemma cost_mapC_le {α β : Type} (l : List α) (f : α → Costed β) {c : ℕ}
    (h : ∀ a ∈ l, (f a).cost ≤ c) : (mapC l f).cost ≤ l.length * c := by
  induction l with
  | nil => simp [mapC]
  | cons a l ih =>
    simp only [mapC, cost_bind, cost_pure, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.succ_mul]; omega

variable {n : ℕ}

/-! ### Krylov scalars `s_l = r ⬝ᵥ M^l c` -/

/-- One Krylov step: `(v, [s_0, …]) ↦ (M v, [s_0, …, r ⬝ᵥ v])`. -/
def krylovStepC (M : Matrix (Fin n) (Fin n) ℤ) (r : Fin n → ℤ) (st : (Fin n → ℤ) × List ℤ) :
    Costed ((Fin n → ℤ) × List ℤ) := do
  let x ← dotC r st.1
  let w ← mulVecC M st.1
  pure (w, st.2 ++ [x])

/-- The scalars `[r ⬝ᵥ c, r ⬝ᵥ M c, …, r ⬝ᵥ M^(n-1) c]`, by `n` Krylov steps. -/
def krylovC (M : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n → ℤ) : Costed (List ℤ) := do
  let st ← iterC (krylovStepC M r) n (c, [])
  pure st.2

lemma krylov_iter (M : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n → ℤ) (j : ℕ) :
    (fun x => (krylovStepC M r x).val)^[j] (c, []) =
      (M ^ j *ᵥ c, (List.range j).map fun l => r ⬝ᵥ (M ^ l *ᵥ c)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [krylovStepC, List.range_succ, pow_succ']

@[simp] lemma val_krylovC (M : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n → ℤ) :
    (krylovC M r c).val = krylov M r c := by
  simp [krylovC, val_iterC, krylov_iter, krylov]

lemma abs_pow_mulVec_le {M : Matrix (Fin n) (Fin n) ℤ} {c : Fin n → ℤ} {E : ℕ}
    (hM : ∀ i j, |M i j| ≤ E) (hc : ∀ i, |c i| ≤ E) :
    ∀ (j : ℕ) (i : Fin n), |(M ^ j *ᵥ c) i| ≤ (n ^ j * E ^ (j + 1) : ℕ)
  | 0, i => by simpa using hc i
  | j + 1, i => by
    rw [pow_succ', ← mulVec_mulVec]
    refine (abs_mulVec_le hM (abs_pow_mulVec_le hM hc j) i).trans ?_
    exact_mod_cast le_of_eq (by ring)

lemma abs_krylov_getD_le {M : Matrix (Fin n) (Fin n) ℤ} {r c : Fin n → ℤ} {E : ℕ}
    (hM : ∀ i j, |M i j| ≤ E) (hr : ∀ i, |r i| ≤ E) (hc : ∀ i, |c i| ≤ E) (l : ℕ) (hl : l < n) :
    |(krylov M r c).getD l 0| ≤ (n ^ (l + 1) * E ^ (l + 2) : ℕ) := by
  rw [krylov, getD_range_map _ _ _ _ hl]
  refine (abs_dotProduct_le hr (abs_pow_mulVec_le hM hc l)).trans ?_
  exact_mod_cast le_of_eq (by ring)

/-- Bound for the Krylov phase: `n` steps, each a dot product and a matrix–vector product. -/
lemma cost_krylovC_le {M : Matrix (Fin n) (Fin n) ℤ} {r c : Fin n → ℤ} {E W : ℕ}
    (hM : ∀ i j, |M i j| ≤ E) (hr : ∀ i, |r i| ≤ E) (hc : ∀ i, |c i| ≤ E)
    (hW : ∀ j ≤ n, n ^ j * E ^ (j + 1) ≤ W) :
    (krylovC M r c).cost ≤ n * (n * (2 * opCost W) + n * (n * (2 * opCost W))) := by
  simp only [krylovC, cost_bind, cost_pure, add_zero]
  refine cost_iterC_le _ _ _ _ fun j hj => ?_
  rw [krylov_iter]
  simp only [krylovStepC, cost_bind, cost_pure, add_zero]
  have hv := abs_pow_mulVec_le hM hc j
  have hE : E ≤ W := by simpa using hW 0 (Nat.zero_le _)
  have hVW := hW j hj.le
  have hnW : n * (E * (n ^ j * E ^ (j + 1))) ≤ W := by
    have := hW (j + 1) hj; rw [show n ^ (j + 1) * E ^ (j + 1 + 1) =
      n * (E * (n ^ j * E ^ (j + 1))) by ring] at this; exact this
  exact Nat.add_le_add (cost_dotC_le hr hv hE hVW hnW) (cost_mulVecC_le hM hv hE hVW hnW)

/-! ### One Berkowitz step -/

/-- Coefficient `k` of the new characteristic polynomial:
`(0 :: q)[k] - a q[k] - ∑_{l < m-k} q[l+k+1] s[l]`. -/
def coeffC (m : ℕ) (a : ℤ) (q s : List ℤ) (k : ℕ) : Costed ℤ := do
  let t ← sumC (List.range (m - k)) fun l => mulC (q.getD (l + k + 1) 0) (s.getD l 0)
  let u ← mulC a (q.getD k 0)
  let v ← subC ((0 :: q).getD k 0) u
  subC v t

/-- The costed Berkowitz step. -/
def berkStepC (m : ℕ) (a : ℤ) (q s : List ℤ) : Costed (List ℤ) :=
  mapC (List.range (m + 2)) (coeffC m a q s)

@[simp] lemma val_berkStepC (m : ℕ) (a : ℤ) (q s : List ℤ) :
    (berkStepC m a q s).val = berkStep m a q s := by
  simp [berkStepC, coeffC, berkStep]

lemma cost_coeffC_le {m : ℕ} {a : ℤ} {q s : List ℤ} {E Q S W : ℕ} (k : ℕ)
    (ha : |a| ≤ E) (hq : ∀ j, |q.getD j 0| ≤ Q) (hs : ∀ l, |s.getD l 0| ≤ S)
    (hEW : E ≤ W) (hSW : S ≤ W) (hQW : Q + E * Q ≤ W) (hQS : m * (Q * S) ≤ W) :
    (coeffC m a q s k).cost ≤ (2 * m + 3) * opCost W := by
  have hQW' : Q ≤ W := le_trans (Nat.le_add_right _ _) hQW
  have hq0 : |(0 :: q).getD k 0| ≤ Q := by
    cases k with
    | zero => simp
    | succ k => rw [List.getD_cons_succ]; exact hq k
  have hprod : ∀ l, |q.getD (l + k + 1) 0 * s.getD l 0| ≤ (Q * S : ℕ) := fun l => by
    rw [abs_mul]; push_cast
    exact mul_le_mul (hq _) (hs l) (abs_nonneg _) (by positivity)
  have hlen : (List.range (m - k)).length * (Q * S) ≤ W := by
    simp only [List.length_range]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le m k)) hQS
  have ht := cost_sumC_le (List.range (m - k))
    (fun l => mulC (q.getD (l + k + 1) 0) (s.getD l 0)) (c := opCost W) (V := Q * S) (W := W)
    (fun l _ => cost_mulC_le ((hq _).trans (by exact_mod_cast hQW'))
      ((hs l).trans (by exact_mod_cast hSW)))
    (fun l _ => hprod l) hlen
  have htv : |(sumC (List.range (m - k))
      fun l => mulC (q.getD (l + k + 1) 0) (s.getD l 0)).val| ≤ W := by
    rw [val_sumC]
    exact (abs_listSum_le _ _ (Q * S) fun l _ => hprod l).trans (by exact_mod_cast hlen)
  have hu : |a * q.getD k 0| ≤ (E * Q : ℕ) := by
    rw [abs_mul]; push_cast; exact mul_le_mul ha (hq k) (abs_nonneg _) (by positivity)
  have hv : |(0 :: q).getD k 0 - a * q.getD k 0| ≤ W := by
    refine (abs_sub _ _).trans ?_
    exact le_trans (add_le_add hq0 hu) (by exact_mod_cast hQW)
  simp only [coeffC, cost_bind, val_mulC, val_subC]
  have c1 : (mulC a (q.getD k 0)).cost ≤ opCost W :=
    cost_mulC_le (ha.trans (by exact_mod_cast hEW)) ((hq k).trans (by exact_mod_cast hQW'))
  have c2 : (subC ((0 :: q).getD k 0) (a * q.getD k 0)).cost ≤ opCost W :=
    cost_subC_le (hq0.trans (by exact_mod_cast hQW'))
      (hu.trans (by exact_mod_cast le_trans (Nat.le_add_left _ _) hQW))
  have c3 := cost_subC_le hv htv
  have hmk : (List.range (m - k)).length * (opCost W + opCost W) ≤ m * (2 * opCost W) := by
    simp only [List.length_range, ← two_mul]
    exact Nat.mul_le_mul_right _ (Nat.sub_le m k)
  have : (2 * m + 3) * opCost W = m * (2 * opCost W) + 3 * opCost W := by ring
  omega

lemma cost_berkStepC_le {m : ℕ} {a : ℤ} {q s : List ℤ} {E Q S W : ℕ}
    (ha : |a| ≤ E) (hq : ∀ j, |q.getD j 0| ≤ Q) (hs : ∀ l, |s.getD l 0| ≤ S)
    (hEW : E ≤ W) (hSW : S ≤ W) (hQW : Q + E * Q ≤ W) (hQS : m * (Q * S) ≤ W) :
    (berkStepC m a q s).cost ≤ (m + 2) * ((2 * m + 3) * opCost W) := by
  have := cost_mapC_le (List.range (m + 2)) (coeffC m a q s) (c := (2 * m + 3) * opCost W)
    fun k _ => cost_coeffC_le k ha hq hs hEW hSW hQW hQS
  simpa using this

/-! ### The costed Berkowitz algorithm -/

/-- **Berkowitz, with bit costs.** -/
def berkC : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → Costed (List ℤ)
  | 0, _ => pure [1]
  | n + 1, A => do
    let q ← berkC n (A.submatrix Fin.succ Fin.succ)
    let s ← krylovC (A.submatrix Fin.succ Fin.succ) (fun j => A 0 j.succ) (fun i => A i.succ 0)
    berkStepC n (A 0 0) q s

@[simp] lemma val_berkC : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), (berkC n A).val = berk n A
  | 0, _ => rfl
  | n + 1, A => by simp [berkC, berk, val_berkC n]

/-- **Correctness of the costed characteristic polynomial.** -/
theorem val_berkC_eq (A : Matrix (Fin n) (Fin n) ℤ) :
    (berkC n A).val = (List.range (n + 1)).map A.charpoly.coeff := by
  rw [val_berkC, berk_eq]

/-! #### Arithmetic facts about the base `b ≥ 2 (n+1) (E+1)` -/

section base
variable {m E b : ℕ}

private lemma b_ge_one (hb : 2 * (m + 1) * (E + 1) ≤ b) : 1 ≤ b := by
  have : 1 ≤ 2 * (m + 1) * (E + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

private lemma b_ge_m (hb : 2 * (m + 1) * (E + 1) ≤ b) : m + 1 ≤ b := by
  have : m + 1 ≤ 2 * (m + 1) * (E + 1) := by nlinarith
  omega

private lemma b_ge_E (hb : 2 * (m + 1) * (E + 1) ≤ b) : E + 1 ≤ b := by
  have : E + 1 ≤ 2 * (m + 1) * (E + 1) := by nlinarith
  omega

private lemma b_ge_mE (hb : 2 * (m + 1) * (E + 1) ≤ b) : m * E ≤ b := by
  have : m * E ≤ 2 * (m + 1) * (E + 1) := by nlinarith
  omega

private lemma pow_mono (hb : 2 * (m + 1) * (E + 1) ≤ b) {i j : ℕ} (h : i ≤ j) : b ^ i ≤ b ^ j :=
  Nat.pow_le_pow_right (b_ge_one hb) h

/-- `m^j E^(j+1) ≤ b^(j+1)`. -/
private lemma krylov_le (hb : 2 * (m + 1) * (E + 1) ≤ b) (j : ℕ) :
    m ^ j * E ^ (j + 1) ≤ b ^ (j + 1) := by
  calc m ^ j * E ^ (j + 1) = (m * E) ^ j * E := by ring
    _ ≤ b ^ j * b := Nat.mul_le_mul (Nat.pow_le_pow_left (b_ge_mE hb) j)
        (le_trans (Nat.le_succ E) (b_ge_E hb))
    _ = b ^ (j + 1) := by ring

end base

/-- The cost of one Berkowitz stage (from size `m` to size `m + 1`). -/
lemma cost_stage_le {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) {E b W : ℕ}
    (hA : ∀ i j, |A i j| ≤ E) (hb : 2 * (m + 1) * (E + 1) ≤ b) (hW : b ^ (2 * m + 2) ≤ W) :
    (krylovC (A.submatrix Fin.succ Fin.succ) (fun j => A 0 j.succ) (fun i => A i.succ 0)).cost +
      (berkStepC m (A 0 0) (berk m (A.submatrix Fin.succ Fin.succ))
        (krylov (A.submatrix Fin.succ Fin.succ) (fun j => A 0 j.succ)
          (fun i => A i.succ 0))).cost ≤ 6 * (m + 1) ^ 3 * opCost W := by
  set M := A.submatrix Fin.succ Fin.succ
  have hM : ∀ i j, |M i j| ≤ E := fun i j => hA _ _
  have hr : ∀ i, |A 0 (Fin.succ i)| ≤ E := fun i => hA _ _
  have hc : ∀ i, |A (Fin.succ i) 0| ≤ E := fun i => hA _ _
  have hb1 := b_ge_one hb
  -- Krylov phase
  have hK : ∀ j ≤ m, m ^ j * E ^ (j + 1) ≤ W := fun j hj =>
    le_trans (krylov_le hb j) (le_trans (pow_mono hb (by omega)) hW)
  have c1 := cost_krylovC_le hM hr hc hK
  -- Toeplitz phase
  set Q := (2 * (m + 1) * (E + 1)) ^ m
  set S := b ^ (m + 1)
  have hQb : Q ≤ b ^ m := Nat.pow_le_pow_left hb m
  have hq : ∀ j, |(berk m M).getD j 0| ≤ Q := fun j => by
    rw [berk_getD]; simpa using abs_charpoly_coeff_le_nat hM j
  have hs : ∀ l, |(krylov M (fun j => A 0 j.succ) (fun i => A i.succ 0)).getD l 0| ≤ S := by
    intro l
    by_cases hl : l < m
    · refine (abs_krylov_getD_le hM hr hc l hl).trans ?_
      exact_mod_cast le_trans (krylov_le hb (l + 1)) (pow_mono hb (by omega))
    · rw [krylov, List.getD_eq_default _ _ (by simpa using hl)]; simp
  have hEW : E ≤ W := le_trans (le_trans (Nat.le_succ E) (b_ge_E hb))
    (le_trans (by simpa using pow_mono hb (show 1 ≤ 2 * m + 2 by omega)) hW)
  have hSW : S ≤ W := le_trans (pow_mono hb (by omega)) hW
  have hQW : Q + E * Q ≤ W := by
    calc Q + E * Q = (E + 1) * Q := by ring
      _ ≤ b * b ^ m := Nat.mul_le_mul (b_ge_E hb) hQb
      _ = b ^ (m + 1) := by ring
      _ ≤ W := le_trans (pow_mono hb (by omega)) hW
  have hQS : m * (Q * S) ≤ W := by
    calc m * (Q * S) ≤ b * (b ^ m * b ^ (m + 1)) :=
          Nat.mul_le_mul (le_trans (Nat.le_succ m) (b_ge_m hb)) (Nat.mul_le_mul_right _ hQb)
      _ = b ^ (2 * m + 2) := by ring
      _ ≤ W := hW
  have c2 := cost_berkStepC_le (hA 0 0) hq hs hEW hSW hQW hQS
  calc _ ≤ m * (m * (2 * opCost W) + m * (m * (2 * opCost W))) +
        (m + 2) * ((2 * m + 3) * opCost W) := Nat.add_le_add c1 c2
    _ = (2 * m ^ 3 + 4 * m ^ 2 + 7 * m + 6) * opCost W := by ring
    _ ≤ 6 * (m + 1) ^ 3 * opCost W := Nat.mul_le_mul_right _ (by nlinarith)

/-- **Cost of Berkowitz**, through the uniform operand bound `W`. -/
theorem cost_berkC_le : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) {E b W : ℕ},
    (∀ i j, |A i j| ≤ E) → 2 * (n + 1) * (E + 1) ≤ b → b ^ (2 * n + 2) ≤ W →
    (berkC n A).cost ≤ 6 * n ^ 4 * opCost W
  | 0, _, _, _, _, _, _, _ => by simp [berkC]
  | m + 1, A, E, b, W, hA, hb, hW => by
    have hb' : 2 * (m + 1) * (E + 1) ≤ b := le_trans (by nlinarith) hb
    have hW' : b ^ (2 * m + 2) ≤ W := le_trans (Nat.pow_le_pow_right (b_ge_one hb) (by omega)) hW
    have ih := cost_berkC_le m (A.submatrix Fin.succ Fin.succ) (fun i j => hA _ _) hb' hW'
    have hs := cost_stage_le A hA hb' hW'
    simp only [berkC, cost_bind, val_berkC, val_krylovC] at ih ⊢
    have e : m ^ 4 ≤ m * (m + 1) ^ 3 := by
      rw [show m ^ 4 = m * m ^ 3 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) 3)
    calc _ ≤ 6 * m ^ 4 * opCost W + 6 * (m + 1) ^ 3 * opCost W := by omega
      _ ≤ 6 * (m * (m + 1) ^ 3) * opCost W + 6 * (m + 1) ^ 3 * opCost W := by gcongr
      _ = 6 * (m + 1) ^ 4 * opCost W := by ring

/-! ### The operand bound `W = (2(n+1)(E+1))^(2n+2)` and explicit polynomial bounds -/

/-- The uniform operand bound for size `n` and entry bound `E`. -/
def linW (n E : ℕ) : ℕ := (2 * (n + 1) * (E + 1)) ^ (2 * n + 2)

lemma size_two_mul_le (x : ℕ) : (2 * x).size ≤ x.size + 1 := by
  rw [Nat.size_le, pow_succ]; have := Nat.lt_size_self x; omega

lemma size_succ_le (E : ℕ) : (E + 1).size ≤ E.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self E
  have : 1 ≤ 2 ^ E.size := Nat.one_le_two_pow
  omega

lemma size_base_le (n E : ℕ) :
    (2 * (n + 1) * (E + 1)).size ≤ (n + 1).size + (E + 1).size + 1 := by
  rw [mul_assoc]
  have := size_two_mul_le ((n + 1) * (E + 1))
  have := size_mul_le (n + 1) (E + 1)
  omega

lemma size_base_pow_le (n E e : ℕ) :
    ((2 * (n + 1) * (E + 1)) ^ e).size ≤ e * ((n + 1).size + (E + 1).size + 1) + 1 :=
  (size_pow_le _ e).trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (size_base_le n E)) 1)

/-- Every operand has at most this many bits. -/
lemma size_linW_le (n E : ℕ) :
    (linW n E).size ≤ (2 * n + 2) * ((n + 1).size + (E + 1).size + 1) + 1 :=
  size_base_pow_le n E (2 * n + 2)

/-- **Bit size of every operand**: an integer bounded by `linW n E` has at most
`(2n+2)(bits(n+1) + bits(E+1) + 1) + 1` bits. -/
lemma bits_le_of_le_linW {x : ℤ} {n E : ℕ} (h : |x| ≤ linW n E) :
    bits x ≤ (2 * n + 2) * ((n + 1).size + (E + 1).size + 1) + 1 :=
  (bits_le_size h).trans (size_linW_le n E)

lemma opCost_linW_le (n E : ℕ) :
    opCost (linW n E) ≤ ((2 * n + 2) * ((n + 1).size + (E + 1).size + 1) + 2) ^ 2 := by
  unfold opCost
  exact Nat.pow_le_pow_left (by have := size_linW_le n E; omega) 2

lemma opCost_linW_le_poly (n E : ℕ) : opCost (linW n E) ≤ 64 * (n + 1) ^ 4 * (E.size + 1) ^ 2 := by
  refine (opCost_linW_le n E).trans ?_
  have h1 : (n + 1).size ≤ n + 1 := size_le_self _
  have h2 := size_succ_le E
  set s := E.size
  set t := (n + 1) * (s + 1) with ht
  have ht1 : n + s + 1 ≤ t := by rw [ht]; nlinarith
  have e1 : (n + 1).size + (E + 1).size + 1 ≤ 3 * t := by omega
  set u := (n + 1) * t with hu
  have hu1 : 1 ≤ u := by rw [hu]; nlinarith
  have : (2 * n + 2) * ((n + 1).size + (E + 1).size + 1) + 2 ≤ 8 * (n + 1) ^ 2 * (s + 1) := by
    calc (2 * n + 2) * ((n + 1).size + (E + 1).size + 1) + 2 ≤ (2 * n + 2) * (3 * t) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ e1) _
      _ = 6 * u + 2 := by rw [hu]; ring
      _ ≤ 8 * u := by omega
      _ = 8 * (n + 1) ^ 2 * (s + 1) := by rw [hu, ht]; ring
  calc _ ≤ (8 * (n + 1) ^ 2 * (s + 1)) ^ 2 := Nat.pow_le_pow_left this 2
    _ = 64 * (n + 1) ^ 4 * (s + 1) ^ 2 := by ring

lemma linW_spec (n E : ℕ) :
    2 * (n + 1) * (E + 1) ≤ 2 * (n + 1) * (E + 1) ∧
      (2 * (n + 1) * (E + 1)) ^ (2 * n + 2) ≤ linW n E := ⟨le_rfl, le_rfl⟩

/-- **Cost of Berkowitz, explicit.** -/
theorem cost_berkC_explicit (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E) :
    (berkC n A).cost ≤
      6 * n ^ 4 * ((2 * n + 2) * ((n + 1).size + (E + 1).size + 1) + 2) ^ 2 :=
  (cost_berkC_le n A hA le_rfl le_rfl).trans (Nat.mul_le_mul_left _ (opCost_linW_le n E))

/-- **Cost of Berkowitz, polynomial form:** `≤ 384 (n+1)⁸ (bits E + 1)²`. -/
theorem cost_berkC_poly (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E) :
    (berkC n A).cost ≤ 384 * (n + 1) ^ 8 * (E.size + 1) ^ 2 := by
  refine (cost_berkC_le n A hA le_rfl le_rfl).trans ?_
  have h1 := opCost_linW_le_poly n E
  have h2 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
  calc 6 * n ^ 4 * opCost (linW n E) ≤ 6 * (n + 1) ^ 4 * (64 * (n + 1) ^ 4 * (E.size + 1) ^ 2) := by
        gcongr
    _ = 384 * (n + 1) ^ 8 * (E.size + 1) ^ 2 := by ring

/-! ### Bit sizes of the intermediate integers -/

/-- The coefficients of `χ_A` (in particular those of every trailing principal submatrix, which
`berkC` computes on the way) have at most `n (bits(n+1) + bits(E+1) + 1) + 1` bits. -/
theorem bits_charpoly_coeff_le (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E)
    (k : ℕ) : bits (A.charpoly.coeff k) ≤ n * ((n + 1).size + (E + 1).size + 1) + 1 := by
  have := abs_charpoly_coeff_le_nat hA k
  rw [Fintype.card_fin] at this
  exact (bits_le_size this).trans (size_base_pow_le n E n)

/-- The entries of the `B_k` have at most `n (bits(n+1) + bits(E+1) + 1) + 1` bits. -/
theorem bits_adjCoeff_le (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E)
    (k : ℕ) (i j : Fin n) : bits (adjCoeff A k i j) ≤ n * ((n + 1).size + (E + 1).size + 1) + 1 := by
  have := abs_adjCoeff_le_nat hA k i j
  rw [Fintype.card_fin] at this
  exact (bits_le_size this).trans (size_base_pow_le n E n)

/-- The Krylov vectors `M^j c` have at most `(j+1) (bits(n+1) + bits(E+1) + 1) + 1` bits. -/
theorem bits_pow_mulVec_le {M : Matrix (Fin n) (Fin n) ℤ} {c : Fin n → ℤ} {E : ℕ}
    (hM : ∀ i j, |M i j| ≤ E) (hc : ∀ i, |c i| ≤ E) (j : ℕ) (i : Fin n) :
    bits ((M ^ j *ᵥ c) i) ≤ (j + 1) * ((n + 1).size + (E + 1).size + 1) + 1 := by
  have h1 := abs_pow_mulVec_le hM hc j i
  have h2 := krylov_le (m := n) (E := E) le_rfl j
  exact (bits_le_size (h1.trans (by exact_mod_cast h2))).trans (size_base_pow_le n E (j + 1))

/-- The Krylov scalars `r ⬝ᵥ M^l c` have at most `(l+2) (bits(n+1) + bits(E+1) + 1) + 1` bits. -/
theorem bits_krylov_le {M : Matrix (Fin n) (Fin n) ℤ} {r c : Fin n → ℤ} {E : ℕ}
    (hM : ∀ i j, |M i j| ≤ E) (hr : ∀ i, |r i| ≤ E) (hc : ∀ i, |c i| ≤ E) (l : ℕ) (hl : l < n) :
    bits ((krylov M r c).getD l 0) ≤ (l + 2) * ((n + 1).size + (E + 1).size + 1) + 1 := by
  have h1 := abs_krylov_getD_le hM hr hc l hl
  have h2 := krylov_le (m := n) (E := E) le_rfl (l + 1)
  exact (bits_le_size (h1.trans (by exact_mod_cast h2))).trans (size_base_pow_le n E (l + 2))

/-! ### The adjugate of `X·I − A` -/

/-- `B + x • 1`: `n` additions on the diagonal. -/
def addDiagC (B : Matrix (Fin n) (Fin n) ℤ) (x : ℤ) : Costed (Matrix (Fin n) (Fin n) ℤ) :=
  matC fun i j => if i = j then addC (B i j) x else pure (B i j)

@[simp] lemma val_addDiagC (B : Matrix (Fin n) (Fin n) ℤ) (x : ℤ) :
    (addDiagC B x).val = B + x • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j
  simp only [addDiagC, val_matC, of_apply, add_apply, smul_apply, one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma cost_addDiagC_le {B : Matrix (Fin n) (Fin n) ℤ} {x : ℤ} {W : ℕ} (hB : ∀ i j, |B i j| ≤ W)
    (hx : |x| ≤ W) : (addDiagC B x).cost ≤ n * (n * opCost W) := by
  refine cost_matC_le _ fun i j => ?_
  split_ifs
  · exact cost_addC_le (hB i j) hx
  · simp

/-- `k` rounds of `B ↦ A B + p_k I`, collecting the matrices. -/
def adjLoopC (A : Matrix (Fin n) (Fin n) ℤ) (p : List ℤ) :
    ℕ → Matrix (Fin n) (Fin n) ℤ → List (Matrix (Fin n) (Fin n) ℤ) →
      Costed (List (Matrix (Fin n) (Fin n) ℤ))
  | 0, B, L => pure (B :: L)
  | k + 1, B, L => do
    let AB ← matMulC A B
    let B' ← addDiagC AB (p.getD (k + 1) 0)
    adjLoopC A p k B' (B :: L)

/-- **The adjugate of `X·I − A`**: the list `[B_0, …, B_{n-1}]`. -/
def adjC : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → Costed (List (Matrix (Fin n) (Fin n) ℤ))
  | 0, _ => pure []
  | n + 1, A => do
    let p ← berkC (n + 1) A
    adjLoopC A p n 1 []

lemma val_adjLoopC (A : Matrix (Fin n) (Fin n) ℤ) {p : List ℤ}
    (hp : ∀ j, p.getD j 0 = A.charpoly.coeff j) :
    ∀ (k : ℕ) (L : List (Matrix (Fin n) (Fin n) ℤ)),
      (adjLoopC A p k (adjCoeff A k) L).val = (List.range (k + 1)).map (adjCoeff A) ++ L
  | 0, L => by simp [adjLoopC]
  | k + 1, L => by
    simp only [adjLoopC, val_bind, val_matMulC, val_addDiagC, hp, ← adjCoeff_rec]
    rw [val_adjLoopC A hp k, show List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] from
      List.range_succ, List.map_append, List.append_assoc]
    rfl

/-- **Correctness of the costed adjugate.** -/
theorem val_adjC (A : Matrix (Fin n) (Fin n) ℤ) : (adjC n A).val = (List.range n).map (adjCoeff A) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : adjCoeff A n = 1 := by simpa using adjCoeff_last A (by simp)
    simp only [adjC, val_bind]
    rw [← h1, val_adjLoopC A (fun j => by rw [val_berkC, berk_getD]), List.append_nil]

/-- `adj (X·I − A) = ∑_k X^k B_k` with `B_k` the `k`-th matrix computed by `adjC`. -/
theorem coeff_adjugate_eq_adjC (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (k : ℕ) :
    (adjugate (charmatrix A) i j).coeff k = ((adjC n A).val.getD k 0) i j := by
  rw [coeff_adjugate_charmatrix, val_adjC]
  by_cases hk : k < n
  · rw [getD_range_map _ _ _ _ hk]
  · rw [adjCoeff_eq_zero A (by simpa using hk), List.getD_eq_default _ _ (by simpa using hk)]

theorem adjugate_eq_sum_adjC (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    adjugate (charmatrix A) i j =
      ∑ k ∈ Finset.range n, monomial k (((adjC n A).val.getD k 0) i j) := by
  rw [adjugate_charmatrix_eq_sum, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [val_adjC, getD_range_map _ _ _ _ (by simpa using hk)]

lemma cost_adjLoopC_le (A : Matrix (Fin n) (Fin n) ℤ) {p : List ℤ}
    (hp : ∀ j, p.getD j 0 = A.charpoly.coeff j) {E Bb Q W : ℕ}
    (hA : ∀ i j, |A i j| ≤ E) (hB : ∀ k i j, |adjCoeff A k i j| ≤ Bb) (hQ : ∀ j, |p.getD j 0| ≤ Q)
    (hEW : E ≤ W) (hBW : Bb ≤ W) (hQW : Q ≤ W) (hEB : n * (E * Bb) ≤ W) :
    ∀ (k : ℕ) (L : List (Matrix (Fin n) (Fin n) ℤ)),
      (adjLoopC A p k (adjCoeff A k) L).cost ≤
        k * (n * (n * (n * (2 * opCost W))) + n * (n * opCost W))
  | 0, L => by simp [adjLoopC]
  | k + 1, L => by
    simp only [adjLoopC, cost_bind, val_matMulC]
    have c1 := cost_matMulC_le hA (hB (k + 1)) hEW hBW hEB
    have c2 := cost_addDiagC_le (B := A * adjCoeff A (k + 1)) (x := p.getD (k + 1) 0) (W := W)
      (fun i j => (abs_mul_apply_le hA (hB (k + 1)) i j).trans (by exact_mod_cast hEB))
      ((hQ _).trans (by exact_mod_cast hQW))
    have c3 := cost_adjLoopC_le A hp hA hB hQ hEW hBW hQW hEB k (adjCoeff A (k + 1) :: L)
    have hv : (addDiagC (A * adjCoeff A (k + 1)) (p.getD (k + 1) 0)).val = adjCoeff A k := by
      rw [val_addDiagC, hp, ← adjCoeff_rec]
    rw [hv, Nat.succ_mul]
    omega

/-- **Cost of the adjugate of `X·I − A`**, through `W`. -/
theorem cost_adjC_le (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E) :
    (adjC n A).cost ≤ 9 * (n + 1) ^ 4 * opCost (linW n E) := by
  cases n with
  | zero => simp [adjC]
  | succ n =>
    obtain ⟨b, hbdef⟩ : ∃ b, b = 2 * (n + 1 + 1) * (E + 1) := ⟨_, rfl⟩
    have hb : 2 * (n + 1 + 1) * (E + 1) ≤ b := hbdef.ge
    have hb1 := b_ge_one hb
    have hL : linW (n + 1) E = b ^ (2 * (n + 1) + 2) := by rw [linW, hbdef]
    have hp : ∀ j, (berkC (n + 1) A).val.getD j 0 = A.charpoly.coeff j := fun j => by
      rw [val_berkC, berk_getD]
    have c0 := cost_berkC_le (n + 1) A hA hb hL.ge
    have hBb : ∀ k i j, |adjCoeff A k i j| ≤ ((b ^ (n + 1) : ℕ) : ℤ) := fun k i j => by
      have := abs_adjCoeff_le_nat hA k i j
      rwa [Fintype.card_fin, ← hbdef] at this
    have hQ : ∀ j, |(berkC (n + 1) A).val.getD j 0| ≤ ((b ^ (n + 1) : ℕ) : ℤ) := fun j => by
      have := abs_charpoly_coeff_le_nat hA j
      rw [Fintype.card_fin, ← hbdef] at this
      rwa [hp]
    have hW : ∀ e ≤ 2 * (n + 1) + 2, b ^ e ≤ linW (n + 1) E := fun e he => by
      rw [hL]; exact Nat.pow_le_pow_right hb1 he
    have hEW : E ≤ linW (n + 1) E :=
      le_trans (le_trans (Nat.le_succ E) (b_ge_E hb)) (by simpa using hW 1 (by omega))
    have hBW : b ^ (n + 1) ≤ linW (n + 1) E := hW (n + 1) (by omega)
    have hEB : (n + 1) * (E * b ^ (n + 1)) ≤ linW (n + 1) E := by
      calc (n + 1) * (E * b ^ (n + 1)) ≤ b * (b * b ^ (n + 1)) :=
            Nat.mul_le_mul (le_trans (Nat.le_succ (n + 1)) (b_ge_m hb))
              (Nat.mul_le_mul_right _ (le_trans (Nat.le_succ E) (b_ge_E hb)))
        _ = b ^ (n + 1 + 2) := by ring
        _ ≤ linW (n + 1) E := hW _ (by omega)
    have c1 := cost_adjLoopC_le A hp hA hBb hQ hEW hBW hBW hEB n []
    have h1 : adjCoeff A n = 1 := by simpa using adjCoeff_last A (by simp)
    simp only [adjC, cost_bind]
    rw [← h1]
    set w := opCost (linW (n + 1) E)
    have e1 : n * ((n + 1) * ((n + 1) * ((n + 1) * (2 * w))) + (n + 1) * ((n + 1) * w))
        ≤ (2 * (n + 1) ^ 4 + (n + 1) ^ 3) * w := by
      calc _ ≤ (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (2 * w))) + (n + 1) * ((n + 1) * w)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ n)
        _ = (2 * (n + 1) ^ 4 + (n + 1) ^ 3) * w := by ring
    have e2 : 6 * (n + 1) ^ 4 + (2 * (n + 1) ^ 4 + (n + 1) ^ 3) ≤ 9 * (n + 1 + 1) ^ 4 := by
      have : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      have : (n + 1) ^ 4 ≤ (n + 1 + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
      omega
    calc _ ≤ 6 * (n + 1) ^ 4 * w + (2 * (n + 1) ^ 4 + (n + 1) ^ 3) * w :=
          Nat.add_le_add c0 (c1.trans e1)
      _ = (6 * (n + 1) ^ 4 + (2 * (n + 1) ^ 4 + (n + 1) ^ 3)) * w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ e2

theorem cost_adjC_explicit (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E) :
    (adjC n A).cost ≤
      9 * (n + 1) ^ 4 * ((2 * n + 2) * ((n + 1).size + (E + 1).size + 1) + 2) ^ 2 :=
  (cost_adjC_le A hA).trans (Nat.mul_le_mul_left _ (opCost_linW_le n E))

/-- **Cost of the adjugate, polynomial form:** `≤ 576 (n+1)⁸ (bits E + 1)²`. -/
theorem cost_adjC_poly (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E) :
    (adjC n A).cost ≤ 576 * (n + 1) ^ 8 * (E.size + 1) ^ 2 := by
  refine (cost_adjC_le A hA).trans ?_
  calc 9 * (n + 1) ^ 4 * opCost (linW n E) ≤ 9 * (n + 1) ^ 4 * (64 * (n + 1) ^ 4 * (E.size + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (opCost_linW_le_poly n E)
    _ = 576 * (n + 1) ^ 8 * (E.size + 1) ^ 2 := by ring

/-! ### The determinant -/

/-- **The determinant**, `(-1)^n · p_0`. -/
def detC (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Costed ℤ := do
  let p ← berkC n A
  if n % 2 = 0 then pure (p.getD 0 0) else subC 0 (p.getD 0 0)

theorem val_detC (A : Matrix (Fin n) (Fin n) ℤ) : (detC n A).val = A.det := by
  rw [det_eq_sign_charpoly_coeff, Fintype.card_fin]
  simp only [detC, val_bind, val_berkC, berk_getD]
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]; rfl
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]; simp

theorem cost_detC_le (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E) :
    (detC n A).cost ≤ 7 * (n + 1) ^ 4 * opCost (linW n E) := by
  have c0 := cost_berkC_le n A hA le_rfl (le_refl (linW n E))
  have hb1 : 1 ≤ 2 * (n + 1) * (E + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hp : |(berkC n A).val.getD 0 0| ≤ linW n E := by
    rw [val_berkC, berk_getD]
    refine (abs_charpoly_coeff_le_nat hA 0).trans ?_
    simp only [Fintype.card_fin]
    exact_mod_cast Nat.pow_le_pow_right hb1 (by omega)
  have c1 : (subC 0 ((berkC n A).val.getD 0 0)).cost ≤ opCost (linW n E) :=
    cost_subC_le (by simp) hp
  set w := opCost (linW n E)
  have e : 6 * n ^ 4 * w + w ≤ 7 * (n + 1) ^ 4 * w := by
    have h1 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
    have h2 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have h3 : 6 * n ^ 4 + 1 ≤ 7 * (n + 1) ^ 4 := by omega
    calc 6 * n ^ 4 * w + w = (6 * n ^ 4 + 1) * w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  simp only [detC, cost_bind]
  split_ifs
  · simp only [cost_pure]; omega
  · omega

theorem cost_detC_poly (A : Matrix (Fin n) (Fin n) ℤ) {E : ℕ} (hA : ∀ i j, |A i j| ≤ E) :
    (detC n A).cost ≤ 448 * (n + 1) ^ 8 * (E.size + 1) ^ 2 := by
  refine (cost_detC_le A hA).trans ?_
  calc 7 * (n + 1) ^ 4 * opCost (linW n E) ≤ 7 * (n + 1) ^ 4 * (64 * (n + 1) ^ 4 * (E.size + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (opCost_linW_le_poly n E)
    _ = 448 * (n + 1) ^ 8 * (E.size + 1) ^ 2 := by ring

end QuiverMutation.LinAlg
