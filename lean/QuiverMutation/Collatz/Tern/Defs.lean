import QuiverMutation.Collatz.Presentation

/-!
# The ternary Collatz presentation: interface definitions

`docs/collatz/BAND-BLUEPRINT.md`, §1 (INTERFACE; names fixed for the band agent).

Generators `Fin 6`: `a = 0, b = 1, t = 2, s = 3, c = 4, p = 5`.

* `liftW` (five-generator words), `carryRel = p a p⁻¹ a⁻³`, `pComm j = [p, g_j]`,
  **`ternRels`** (the 7 Collatz relators, the carry, `[p, t]`, `[p, s]`), `charged` (all but the carry);
* `ternA n` (the ternary spelling `W₃(n)` of `a^n`), `ternBn n` (`b_n`), **`ternWord n = [c, b_n]`**;
* `Z3 = ℤ[1/3] ⊂ ℚ`, the model `Γ = ℤ[1/3] ⋊ ℤ` of `BS(1,3)` (`aΓ`, `pΓ`, `pΓ aΓ pΓ⁻¹ = aΓ³`);
* **`lam3 k`** (`λ(k)`: the least length of a word in `a, p` equal to `a^k` in `Γ`);
* `CStepW`, `WWithin`, **`DeltaW n`** (`Δ(n)`: the `λ`-weighted undirected distance from `n` to `1`, with edge
  weights `2 λ(k) + 1` for `2k ↔ k` and `2k + 1 ↔ 6k + 4`).
-/

namespace Collatz.Tern

open WordProblem Multiplicative

/-! ### `ℤ[1/3]` and `BS(1,3)` -/

/-- `ℤ[1/3]` as a subring of `ℚ`. -/
def Z3 : Subring ℚ where
  carrier := {q | ∃ j : ℕ, ∃ m : ℤ, q * 3 ^ j = m}
  mul_mem' := by
    rintro x y ⟨j, m, hm⟩ ⟨j', m', hm'⟩
    exact ⟨j + j', m * m', by push_cast; rw [← hm, ← hm', pow_add]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨j, m, hm⟩ ⟨j', m', hm'⟩
    exact ⟨j + j', m * 3 ^ j' + m' * 3 ^ j, by push_cast; rw [← hm, ← hm', pow_add]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨j, m, hm⟩
    exact ⟨j, -m, by push_cast; rw [← hm]; ring⟩

theorem three_mem : (3 : ℚ) ∈ Z3 := ⟨0, 3, by norm_num⟩

theorem zpow_mul_mem (k : ℤ) {x : ℚ} (hx : x ∈ Z3) : (3 : ℚ) ^ k * x ∈ Z3 := by
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact Z3.mul_mem (Z3.pow_mem three_mem n) hx
  · obtain ⟨j, m, hm⟩ := hx
    refine ⟨j + (n + 1), m, ?_⟩
    have h3 : (3 : ℚ) ^ (n + 1) ≠ 0 := by positivity
    rw [zpow_negSucc, ← hm, pow_add (3 : ℚ) j (n + 1)]
    calc ((3 : ℚ) ^ (n + 1))⁻¹ * x * (3 ^ j * 3 ^ (n + 1))
        = x * 3 ^ j * ((3 : ℚ) ^ (n + 1))⁻¹ * 3 ^ (n + 1) := by ring
      _ = x * 3 ^ j := inv_mul_cancel_right₀ h3 _

/-- Multiplication by `3^k` on `ℤ[1/3]`. -/
noncomputable def mul3 (k : ℤ) (x : Z3) : Z3 := ⟨(3 : ℚ) ^ k * x, zpow_mul_mem k x.2⟩

theorem mul3_coe (k : ℤ) (x : Z3) : ((mul3 k x : Z3) : ℚ) = (3 : ℚ) ^ k * x := rfl

theorem mul3_mul3 (k k' : ℤ) (x : Z3) : mul3 k (mul3 k' x) = mul3 (k + k') x := by
  apply Subtype.ext
  simp only [mul3_coe, zpow_add₀ (three_ne_zero : (3 : ℚ) ≠ 0), mul_assoc]

theorem mul3_zero (x : Z3) : mul3 0 x = x := by
  apply Subtype.ext; simp [mul3_coe]

theorem mul3_add (k : ℤ) (x y : Z3) : mul3 k (x + y) = mul3 k x + mul3 k y := by
  apply Subtype.ext; simp [mul3_coe, mul_add]

/-- `ofAdd k` acts on `Multiplicative ℤ[1/3]` by `x ↦ 3^k x`. -/
noncomputable def sc3 : Multiplicative ℤ →* MulAut (Multiplicative Z3) where
  toFun k :=
    { toFun := fun x => ofAdd (mul3 (toAdd k) (toAdd x))
      invFun := fun x => ofAdd (mul3 (-toAdd k) (toAdd x))
      left_inv := fun x => by
        simp only [toAdd_ofAdd, mul3_mul3, neg_add_cancel, mul3_zero, ofAdd_toAdd]
      right_inv := fun x => by
        simp only [toAdd_ofAdd, mul3_mul3, add_neg_cancel, mul3_zero, ofAdd_toAdd]
      map_mul' := fun x y => by
        simp only [toAdd_mul, mul3_add, ofAdd_add] }
  map_one' := by
    ext x
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_one, mul3_zero, ofAdd_toAdd, MulAut.one_apply]
  map_mul' k k' := by
    ext x
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply, toAdd_mul, toAdd_ofAdd, mul3_mul3]

theorem sc3_apply (k : Multiplicative ℤ) (x : Multiplicative Z3) :
    sc3 k x = ofAdd (mul3 (toAdd k) (toAdd x)) := rfl

/-- The model `Γ = ℤ[1/3] ⋊ ℤ` of `BS(1,3) = ⟨a, p | p a p⁻¹ = a³⟩`. -/
abbrev Γ := Multiplicative Z3 ⋊[sc3] Multiplicative ℤ

/-- `a ∈ Γ`. -/
noncomputable def aΓ : Γ := SemidirectProduct.inl (ofAdd (1 : Z3))

/-- `p ∈ Γ`. -/
noncomputable def pΓ : Γ := SemidirectProduct.inr (ofAdd (1 : ℤ))

theorem aΓ_zpow (k : ℤ) : aΓ ^ k = SemidirectProduct.inl (ofAdd ((k : ℤ) : Z3)) := by
  rw [aΓ, ← map_zpow]
  congr 1
  apply toAdd.injective
  simp

theorem coe_three : ((3 : Z3) : ℚ) = 3 := by
  show ((Nat.cast 3 : Z3) : ℚ) = 3
  rw [SubringClass.coe_natCast]; norm_num

theorem pΓ_aΓ : pΓ * aΓ * pΓ⁻¹ = aΓ ^ (3 : ℤ) := by
  rw [aΓ_zpow, pΓ, aΓ, ← map_inv, ← SemidirectProduct.inl_aut]
  congr 1
  apply toAdd.injective
  apply Subtype.ext
  simp [sc3_apply, mul3_coe, coe_three]

/-! ### The presentation -/

/-- Five-generator words as six-generator words. -/
def liftW (w : Word 5) : Word 6 := w.map fun q => (Fin.castSucc q.1, q.2)

/-- The carry `p a p⁻¹ a⁻³`. -/
def carryRel : Word 6 := [(5, true), (0, true), (5, false), (0, false), (0, false), (0, false)]

/-- `[p, g_j] = p g_j p⁻¹ g_j⁻¹`. -/
def pComm (j : Fin 6) : Word 6 := [(5, true), (j, true), (5, false), (j, false)]

/-- The ten relators of the ternary Collatz group. -/
def ternRels : List (Word 6) := collatzRels.map liftW ++ [carryRel, pComm 2, pComm 3]

theorem ternRels_length : ternRels.length = 10 := rfl

/-- The charged relators: all but the carry. -/
def charged (r : Word 6) : Bool := decide (r ≠ carryRel)

/-- The ternary spelling `W₃(n) = a^{n % 3} · p W₃(n / 3) p⁻¹` of `a^n`. -/
def ternA : ℕ → Word 6
  | 0 => []
  | n + 1 => List.replicate ((n + 1) % 3) (0, true) ++
      (if (n + 1) / 3 = 0 then [] else (5, true) :: (ternA ((n + 1) / 3) ++ [(5, false)]))
decreasing_by omega

/-- `b_n = W₃(n) b W₃(n)⁻¹`. -/
def ternBn (n : ℕ) : Word 6 := ternA n ++ (1, true) :: invWord (ternA n)

/-- `[c, u] = c u c⁻¹ u⁻¹`. -/
def commC6 (u : Word 6) : Word 6 := (4, true) :: (u ++ ((4, false) :: invWord u))

/-- The target word `u_n = [c, b_n]`. -/
def ternWord (n : ℕ) : Word 6 := commC6 (ternBn n)

/-! ### `λ` -/

theorem exists_lamWord (k : ℤ) :
    ∃ L : ℕ, ∃ w : Word 2, w.length ≤ L ∧ evalW ![aΓ, pΓ] w = aΓ ^ k := by
  refine ⟨k.natAbs, List.replicate k.natAbs (0, decide (0 ≤ k)), by simp, ?_⟩
  rw [evalW_replicate]
  rcases le_or_gt 0 k with hk | hk
  · simp only [decide_eq_true hk, cond_true, Matrix.cons_val_zero]
    rw [← zpow_natCast, Int.natAbs_of_nonneg hk]
  · simp only [decide_eq_false (not_le.2 hk), cond_false, Matrix.cons_val_zero]
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos hk.le, neg_neg]

open Classical in
/-- `λ(k)`: the least length of a word in `a, p` equal to `a^k` in `BS(1,3)`. -/
noncomputable def lam3 (k : ℤ) : ℕ := Nat.find (exists_lamWord k)

open Classical in
theorem lam3_spec (k : ℤ) : ∃ w : Word 2, w.length ≤ lam3 k ∧ evalW ![aΓ, pΓ] w = aΓ ^ k :=
  Nat.find_spec (exists_lamWord k)

open Classical in
theorem lam3_le (k : ℤ) (w : Word 2) (hw : evalW ![aΓ, pΓ] w = aΓ ^ k) : lam3 k ≤ w.length :=
  Nat.find_min' (exists_lamWord k) ⟨w, le_rfl, hw⟩

/-! ### `Δ` -/

/-- A weighted Collatz step (`n = C(m)`): `2k ↦ k` and `2k + 1 ↦ 6k + 4` weigh `2 λ(k) + 1`. -/
def CStepW (m n : ℤ) (e : ℕ) : Prop :=
  (m = 2 * n ∧ e = 2 * lam3 n + 1) ∨ ∃ k, m = 2 * k + 1 ∧ n = 6 * k + 4 ∧ e = 2 * lam3 k + 1

/-- `n` is at weighted undirected distance at most `w` from `1`. -/
inductive WWithin : ℕ → ℤ → Prop
  | base : WWithin 0 1
  | mono {w : ℕ} {n : ℤ} : WWithin w n → WWithin (w + 1) n
  | step {w e : ℕ} {n n' : ℤ} : WWithin w n → (CStepW n n' e ∨ CStepW n' n e) → WWithin (w + e) n'

open Classical in
/-- `Δ(n)`: the `λ`-weighted undirected distance from `n` to `1` (`0` off the component of `1`). -/
noncomputable def DeltaW (n : ℤ) : ℕ := if h : ∃ w, WWithin w n then Nat.find h else 0

theorem deltaW_spec {n : ℤ} (h : ∃ w, WWithin w n) : WWithin (DeltaW n) n := by
  classical
  rw [DeltaW, dif_pos h]
  exact Nat.find_spec h

theorem deltaW_le {n : ℤ} {w : ℕ} (h : WWithin w n) : DeltaW n ≤ w := by
  classical
  rw [DeltaW, dif_pos ⟨w, h⟩]
  exact Nat.find_min' _ h

end Collatz.Tern
