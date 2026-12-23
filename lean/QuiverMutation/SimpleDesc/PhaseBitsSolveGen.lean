import QuiverMutation.SimpleDesc.PhaseBitsFold

/-!
# Bit sizes inside the Gaussian elimination `Affine.gsolve`, part 1: minors (Chio condensation)

`Affine.gsolve` eliminates the first variable with the first row `i` (found by `find?`) whose first entry is
nonzero, recursing on the reduced system `M' = elimA`-form, `r'`, and back-substitutes. The classical fact used
here (Bareiss; Chio's condensation): after `t` steps every entry of the reduced augmented matrix is
`(t+1)`-minor / `t`-minor of the original augmented matrix `[M | r]`. We carry it as an invariant:

* `elimA A i`: one elimination step on a rectangular matrix; `augA M r = [M | r]` (right-hand side = last column);
  `augA_red`: the reduced system of `gsolve` is `elimA (augA M r) i`;
* `chio`: `A i 0 · det (minor of elimA A i on rows f, columns g) = det (minor of A on rows i, σ∘f and columns
  0, succ∘g)` (row operations and expansion along the first column);
* `MInv A D β`: `D` is a nonzero integer, `|D| ≤ β`, and for every minor (at most as many rows as `A`, injective
  column selection) `D · det` is an integer of absolute value `≤ β`;
* `MInv.base`: for an integer system with `|M i j| ≤ a` (`1 ≤ a`) and `|r i| ≤ b`, `MInv (augA M r) 1 β` with
  `β = gbeta k a b = k!·a^k·max(b,1)` (a minor with an injective column selection contains at most one column of
  `r`: Laplace expansion along it);
* `MInv.step`: `MInv A D β → A i 0 ≠ 0 → MInv (elimA A i) (D·A i 0) β`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset Affine

/-! ### Fractions with bounded numerator and denominator -/

/-- `x` has denominator and absolute numerator at most `B`. -/
def RatB (x : ℚ) (B : ℤ) : Prop := (x.den : ℤ) ≤ B ∧ |x.num| ≤ B

lemma RatB.of_frac {x : ℚ} {D z B : ℤ} (hD : D ≠ 0) (hx : (z : ℚ) = D * x) (hDB : |D| ≤ B) (hzB : |z| ≤ B) :
    RatB x B := by
  obtain ⟨h1, h2⟩ := rat_den_num_le hD hx
  exact ⟨le_trans h1 hDB, le_trans h2 hzB⟩

lemma RatB.mono {x : ℚ} {B B' : ℤ} (h : RatB x B) (hB : B ≤ B') : RatB x B' :=
  ⟨le_trans h.1 hB, le_trans h.2 hB⟩

lemma RatB.abs_le {x : ℚ} {B : ℤ} (h : RatB x B) : |x| ≤ B := by
  have hd : (1 : ℚ) ≤ (x.den : ℚ) := by exact_mod_cast x.den_pos
  have e : |x| = |(x.num : ℚ)| / (x.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [abs_div, Nat.abs_cast]
  rw [e]
  calc |(x.num : ℚ)| / (x.den : ℚ) ≤ |(x.num : ℚ)| := div_le_self (abs_nonneg _) hd
    _ ≤ B := by rw [← Int.cast_abs]; exact_mod_cast h.2

/-! ### One elimination step and Chio's condensation -/

/-- One elimination step on a rectangular matrix with pivot row `i` and pivot column `0`. -/
def elimA {m q : ℕ} (A : Fin (m + 1) → Fin (q + 1) → ℚ) (i : Fin (m + 1)) : Fin m → Fin q → ℚ :=
  fun j l => A (i.succAbove j) l.succ - A (i.succAbove j) 0 / A i 0 * A i l.succ

/-- The minor of `A` on the rows `f` and the columns `g`. -/
def minorA {m q s : ℕ} (A : Fin m → Fin q → ℚ) (f : Fin s → Fin m) (g : Fin s → Fin q) :
    Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a b => A (f a) (g b)

/-- **Chio's condensation** (one Schur-complement step): `A i 0 · det(elimA A i)[f, g] = det A[i::σf, 0::succ g]`. -/
theorem chio {m q s : ℕ} (A : Fin (m + 1) → Fin (q + 1) → ℚ) (i : Fin (m + 1)) (hp : A i 0 ≠ 0)
    (f : Fin s → Fin m) (g : Fin s → Fin q) :
    A i 0 * (minorA (elimA A i) f g).det =
      (minorA A (Fin.cons i (i.succAbove ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))).det := by
  set B := minorA A (Fin.cons i (i.succAbove ∘ f)) (Fin.cons 0 (Fin.succ ∘ g)) with hB
  set c : Fin (s + 1) → ℚ := Fin.cons 0 (fun a => -(A (i.succAbove (f a)) 0 / A i 0)) with hc
  set B' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := Matrix.of fun a b => B a b + c a * B 0 b with hB'
  have h1 : B'.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc]) (fun a b => rfl)
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ a : Fin s, B' a.succ 0 = 0 := by
    intro a
    simp only [hB', hB, hc, minorA, of_apply, Fin.cons_succ, Fin.cons_zero, Function.comp]
    field_simp
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h00 : B' 0 0 = A i 0 := by simp [hB', hB, hc, minorA]
  rw [h00, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 2
  ext a b
  simp only [hB', hB, hc, minorA, elimA, of_apply, submatrix_apply, Fin.cons_succ, Fin.cons_zero,
    Function.comp]
  ring

/-! ### The minor invariant -/

/-- **The minor invariant**: `D ≠ 0`, `|D| ≤ β`, and for every minor of `A` with at most `m` rows and an injective
column selection, `D · det` is an integer of absolute value `≤ β`. -/
def MInv {m q : ℕ} (A : Fin m → Fin q → ℚ) (D β : ℤ) : Prop :=
  D ≠ 0 ∧ |D| ≤ β ∧ ∀ s, s ≤ m → ∀ (f : Fin s → Fin m) (g : Fin s → Fin q), Function.Injective g →
    ∃ z : ℤ, (z : ℚ) = D * (minorA A f g).det ∧ |z| ≤ β

lemma minorA_one {m q : ℕ} (A : Fin m → Fin q → ℚ) (j : Fin m) (l : Fin q) :
    (minorA A (fun _ : Fin 1 => j) (fun _ => l)).det = A j l := by
  rw [det_fin_one]; rfl

/-- Entries: `D · A j l` is an integer of absolute value `≤ β`. -/
lemma MInv.entry {m q : ℕ} {A : Fin m → Fin q → ℚ} {D β : ℤ} (h : MInv A D β) (j : Fin m) (l : Fin q) :
    ∃ z : ℤ, (z : ℚ) = D * A j l ∧ |z| ≤ β := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (fun h0 => by subst h0; exact j.elim0)
  obtain ⟨z, hz, hzb⟩ := h.2.2 1 hm (fun _ => j) (fun _ => l) (Function.injective_of_subsingleton _)
  exact ⟨z, by rw [hz, minorA_one], hzb⟩

lemma MInv.entry_ratB {m q : ℕ} {A : Fin m → Fin q → ℚ} {D β : ℤ} (h : MInv A D β) (j : Fin m) (l : Fin q) :
    RatB (A j l) β := by
  obtain ⟨z, hz, hzb⟩ := h.entry j l
  exact RatB.of_frac h.1 hz h.2.1 hzb

/-- **The invariant survives an elimination step**, with the new integer `D' = D · A i 0`. -/
theorem MInv.step {m q : ℕ} {A : Fin (m + 1) → Fin (q + 1) → ℚ} {D β : ℤ} (h : MInv A D β) {i : Fin (m + 1)}
    (hp : A i 0 ≠ 0) : ∃ D' : ℤ, (D' : ℚ) = D * A i 0 ∧ MInv (elimA A i) D' β := by
  obtain ⟨D', hD', hD'b⟩ := h.entry i 0
  obtain ⟨hD, -, hmin⟩ := h
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  refine ⟨D', hD', ?_, hD'b, fun s hs f g hg => ?_⟩
  · intro h0
    rw [h0, Int.cast_zero] at hD'
    exact mul_ne_zero hDq hp hD'.symm
  have hg' : Function.Injective (Fin.cons 0 (Fin.succ ∘ g) : Fin (s + 1) → Fin (q + 1)) := by
    refine Fin.cons_injective_iff.2 ⟨?_, (Fin.succ_injective _).comp hg⟩
    rintro ⟨a, ha⟩
    exact Fin.succ_ne_zero _ ha
  obtain ⟨z, hz, hzb⟩ := hmin (s + 1) (by omega) _ _ hg'
  refine ⟨z, ?_, hzb⟩
  rw [hz, ← chio A i hp f g, hD']
  ring

/-! ### The augmented matrix of an integer system -/

/-- The augmented matrix `[M | r]` (right-hand side in the last column). -/
def augA {k : ℕ} (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ) : Fin k → Fin (k + 1) → ℚ :=
  fun i => (Fin.snoc (M i) (r i) : Fin (k + 1) → ℚ)

/-- The integer augmented matrix. -/
def augZ {k : ℕ} (N : Fin k → Fin k → ℤ) (ρ : Fin k → ℤ) : Fin k → Fin (k + 1) → ℤ :=
  fun i => (Fin.snoc (N i) (ρ i) : Fin (k + 1) → ℤ)

lemma augA_cast {k : ℕ} (N : Fin k → Fin k → ℤ) (ρ : Fin k → ℤ) (i : Fin k) (j : Fin (k + 1)) :
    augA (fun i j => (N i j : ℚ)) (fun i => (ρ i : ℚ)) i j = (augZ N ρ i j : ℚ) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [augA, augZ]
  · simp [augA, augZ]

/-- The reduced matrix of `gsolve`. -/
def redM {k : ℕ} (M : Fin (k + 1) → Fin (k + 1) → ℚ) (i : Fin (k + 1)) : Fin k → Fin k → ℚ :=
  fun j l => M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ

/-- The reduced right-hand side of `gsolve`. -/
def redR {k : ℕ} (M : Fin (k + 1) → Fin (k + 1) → ℚ) (r : Fin (k + 1) → ℚ) (i : Fin (k + 1)) : Fin k → ℚ :=
  fun j => r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i

/-- The reduced augmented system is one elimination step of the augmented matrix. -/
lemma augA_red {k : ℕ} (M : Fin (k + 1) → Fin (k + 1) → ℚ) (r : Fin (k + 1) → ℚ) (i : Fin (k + 1)) :
    augA (redM M i) (redR M r i) = elimA (augA M r) i := by
  funext j l
  have h0 : ∀ x, (Fin.snoc (M x) (r x) : Fin (k + 1 + 1) → ℚ) 0 = M x 0 := fun x => by
    have : (0 : Fin (k + 1 + 1)) = Fin.castSucc 0 := rfl
    rw [this, Fin.snoc_castSucc]
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp only [augA, redR, elimA, Fin.snoc_last, Fin.succ_last, h0]
  · simp only [augA, redM, elimA, Fin.succ_castSucc, Fin.snoc_castSucc, h0]

lemma augA_zero {k : ℕ} (M : Fin (k + 1) → Fin (k + 1) → ℚ) (r : Fin (k + 1) → ℚ) (x : Fin (k + 1)) :
    augA M r x 0 = M x 0 := by
  have : (0 : Fin (k + 1 + 1)) = Fin.castSucc 0 := rfl
  rw [augA, this, Fin.snoc_castSucc]

lemma augA_castSucc {k : ℕ} (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ) (x l : Fin k) :
    augA M r x l.castSucc = M x l := by
  rw [augA, Fin.snoc_castSucc]

lemma augA_last {k : ℕ} (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ) (x : Fin k) :
    augA M r x (Fin.last k) = r x := by
  rw [augA, Fin.snoc_last]

/-! ### The base case: integer systems -/

/-- `|det B| ≤ s!·a^s` for integer entries `≤ a`. -/
lemma det_le_unif {s : ℕ} (B : Matrix (Fin s) (Fin s) ℤ) {a : ℤ} (hB : ∀ i j, |B i j| ≤ a) :
    |B.det| ≤ s.factorial * a ^ s := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := B) (x := a) (fun i j => by
    simp only [AbsoluteValue.abs_apply]; exact hB i j)
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

/-- Laplace expansion along a column bounded by `b` (the others by `a`): `|det B| ≤ s!·a^(s-1)·b`. -/
lemma det_le_col {s : ℕ} (B : Matrix (Fin s) (Fin s) ℤ) {a b : ℤ} (j0 : Fin s)
    (hB : ∀ i j, j ≠ j0 → |B i j| ≤ a) (hb : ∀ i, |B i j0| ≤ b) :
    |B.det| ≤ s.factorial * a ^ (s - 1) * b := by
  obtain _ | s := s
  · exact j0.elim0
  rw [det_succ_column B j0]
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 0)
  have hsub : ∀ i : Fin (s + 1), |(B.submatrix i.succAbove j0.succAbove).det| ≤ s.factorial * a ^ s := fun i =>
    det_le_unif _ fun x y => hB _ _ (Fin.succAbove_ne j0 y)
  calc |∑ i : Fin (s + 1), (-1) ^ (i + j0 : ℕ) * B i j0 * (B.submatrix i.succAbove j0.succAbove).det|
      ≤ ∑ i : Fin (s + 1), |(-1) ^ (i + j0 : ℕ) * B i j0 * (B.submatrix i.succAbove j0.succAbove).det| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (s + 1), b * (s.factorial * a ^ s) := sum_le_sum fun i _ => by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact mul_le_mul (hb i) (hsub i) (abs_nonneg _) hb0
    _ = (s + 1).factorial * a ^ (s + 1 - 1) * b := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ,
          Nat.add_sub_cancel]
        push_cast; ring

/-- The minor bound of an integer system: `k!·a^k·max(b,1)`. -/
def gbeta (k : ℕ) (a b : ℤ) : ℤ := k.factorial * a ^ k * max b 1

lemma gbeta_one {k : ℕ} {a b : ℤ} (ha : 1 ≤ a) : 1 ≤ gbeta k a b := by
  unfold gbeta
  have h1 : (1 : ℤ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have h2 : (1 : ℤ) ≤ a ^ k := one_le_pow₀ ha
  have h3 : (1 : ℤ) ≤ max b 1 := le_max_right _ _
  have h12 : (1 : ℤ) ≤ k.factorial * a ^ k := by nlinarith
  nlinarith

/-- **Base case**: the augmented matrix of an integer system with `|M i j| ≤ a` (`1 ≤ a`), `|r i| ≤ b` satisfies
the minor invariant with `D = 1` and `β = k!·a^k·max(b,1)`. -/
theorem MInv.base {k : ℕ} (N : Fin k → Fin k → ℤ) (ρ : Fin k → ℤ) {a b : ℤ} (ha : 1 ≤ a)
    (hN : ∀ i j, |N i j| ≤ a) (hρ : ∀ i, |ρ i| ≤ b) :
    MInv (augA (fun i j => (N i j : ℚ)) (fun i => (ρ i : ℚ))) 1 (gbeta k a b) := by
  refine ⟨one_ne_zero, by rw [abs_one]; exact gbeta_one ha, fun s hs f g hg => ?_⟩
  set BZ : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun x y => augZ N ρ (f x) (g y) with hBZ
  refine ⟨BZ.det, ?_, ?_⟩
  · have e : minorA (augA (fun i j => (N i j : ℚ)) (fun i => (ρ i : ℚ))) f g =
        (Int.castRingHom ℚ).mapMatrix BZ := by
      ext x y; simp [minorA, hBZ, augA_cast]
    rw [Int.cast_one, one_mul, e, ← RingHom.map_det]; rfl
  have hle : ∀ x (y : Fin (k + 1)), y ≠ Fin.last k → |augZ N ρ x y| ≤ a := fun x y hy => by
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hy
    simp only [augZ, Fin.snoc_castSucc]; exact hN x c
  have hlast : ∀ x, augZ N ρ x (Fin.last k) = ρ x := fun x => by simp [augZ]
  have ha0 : 0 ≤ a := by linarith
  have hfk : (s.factorial : ℤ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hs
  have hmax : (1 : ℤ) ≤ max b 1 := le_max_right _ _
  unfold gbeta
  by_cases hj : ∃ j0, g j0 = Fin.last k
  · obtain ⟨j0, hj0⟩ := hj
    have h1 := det_le_col BZ j0 (b := b)
      (fun x y hy => hle _ _ (fun h => hy (hg (h.trans hj0.symm))))
      (fun x => by simp only [hBZ, of_apply, hj0, hlast]; exact hρ _)
    calc |BZ.det| ≤ s.factorial * a ^ (s - 1) * b := h1
      _ ≤ s.factorial * a ^ (s - 1) * max b 1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ k.factorial * a ^ k * max b 1 := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul hfk (pow_le_pow_right₀ ha (by omega)) (by positivity) (by positivity)
  · push Not at hj
    have h1 := det_le_unif BZ (fun x y => hle _ _ (hj y))
    calc |BZ.det| ≤ s.factorial * a ^ s := h1
      _ ≤ k.factorial * a ^ k := mul_le_mul hfk (pow_le_pow_right₀ ha hs) (by positivity) (by positivity)
      _ ≤ k.factorial * a ^ k * max b 1 := le_mul_of_one_le_right (by positivity) hmax

/-! ### The levels of the recursion -/

/-- **The levels of `gsolve k M r`**: the systems `(M', r')` on which the recursion is called (the reduced system
`(redM M' i, redR M' r' i)` for the pivot row `i` returned by `find?`). -/
inductive GLevel {k : ℕ} (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ) :
    (k' : ℕ) → (Fin k' → Fin k' → ℚ) → (Fin k' → ℚ) → Prop
  | refl : GLevel M r k M r
  | step {k' : ℕ} {M' : Fin (k' + 1) → Fin (k' + 1) → ℚ} {r' : Fin (k' + 1) → ℚ} {i : Fin (k' + 1)} :
      GLevel M r (k' + 1) M' r' → (List.finRange (k' + 1)).find? (fun i => M' i 0 ≠ 0) = some i →
      GLevel M r k' (redM M' i) (redR M' r' i)

lemma GLevel.le {k : ℕ} {M : Fin k → Fin k → ℚ} {r : Fin k → ℚ} {k' : ℕ} {M' : Fin k' → Fin k' → ℚ}
    {r' : Fin k' → ℚ} (h : GLevel M r k' M' r') : k' ≤ k := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => omega

lemma pivot_ne {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {i : Fin (k + 1)}
    (hf : (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) = some i) : M i 0 ≠ 0 := by
  have := List.find?_some hf; simpa using this

/-- Injectivity passes to the reduced system (the argument inside `gsolve_spec`). -/
lemma inj_redM {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} (hM : Inj M) {i : Fin (k + 1)} (hi : M i 0 ≠ 0) :
    Inj (redM M i) := by
  intro x' hx'
  set x0 : ℚ := -(∑ l, M i l.succ * x' l) / M i 0
  have hrow : ∀ a, ∑ j, M a j * (Fin.cons x0 x' : Fin (k + 1) → ℚ) j = 0 := by
    intro a
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hi0 : M i 0 * x0 + ∑ l, M i l.succ * x' l = 0 := by
      simp only [x0]; field_simp; ring
    rcases row_cases i a with rfl | ⟨j, rfl⟩
    · exact hi0
    · have := hx' j
      simp only [redM, sub_mul, Finset.sum_sub_distrib] at this
      have e : ∑ l, M (i.succAbove j) 0 / M i 0 * M i l.succ * x' l =
          M (i.succAbove j) 0 / M i 0 * ∑ l, M i l.succ * x' l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [e] at this
      have e2 : M (i.succAbove j) 0 * x0 = M (i.succAbove j) 0 / M i 0 * (M i 0 * x0) := by
        field_simp
      rw [e2]
      have : M i 0 * x0 = -∑ l, M i l.succ * x' l := by linarith
      rw [this]; linarith
  have := hM _ hrow
  funext l
  have := congr_fun this l.succ
  simpa using this

/-- Along the levels: injectivity and the minor invariant (with some integer `D`). -/
theorem GLevel.inv {k : ℕ} {M : Fin k → Fin k → ℚ} {r : Fin k → ℚ} {D0 β : ℤ} (h0 : MInv (augA M r) D0 β)
    (hinj : Inj M) {k' : ℕ} {M' : Fin k' → Fin k' → ℚ} {r' : Fin k' → ℚ} (h : GLevel M r k' M' r') :
    Inj M' ∧ ∃ D, MInv (augA M' r') D β := by
  induction h with
  | refl => exact ⟨hinj, D0, h0⟩
  | step _ hf ih =>
    obtain ⟨hI, D, hD⟩ := ih
    have hp := pivot_ne hf
    refine ⟨inj_redM hI hp, ?_⟩
    rw [augA_red]
    obtain ⟨D', -, hD'⟩ := hD.step (i := _) (by rw [augA_zero]; exact hp)
    exact ⟨D', hD'⟩

/-! ### Cramer's rule at a level -/

lemma det_ne_of_inj {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) (hM : Inj M) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
  exact hv0 (hM v (fun i => by have := congr_fun hv i; simpa [mulVec, dotProduct] using this))

lemma cramer_q {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) (hM : Inj M) {r x : Fin k → ℚ}
    (hx : ∀ i, ∑ j, M i j * x j = r i) (j : Fin k) : M.det * x j = (M.updateCol j r).det := by
  have hcr : M.det • x = cramer M r := by
    apply Inj.unique hM
    intro i
    have h1 := congr_fun (mulVec_cramer M r) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, ← hx i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have := congr_fun hcr j
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [this, cramer_apply]

/-- **Solutions at a level**: `Δ · gsolve k M r j` is an integer of absolute value `≤ β`, for one nonzero integer
`Δ = D · det M` with `|Δ| ≤ β`. -/
theorem MInv.sol {k : ℕ} {M : Fin k → Fin k → ℚ} {r : Fin k → ℚ} {D β : ℤ} (h : MInv (augA M r) D β)
    (hinj : Inj M) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧ |Δ| ≤ β ∧ ∀ j, ∃ z : ℤ, (z : ℚ) = Δ * gsolve k M r j ∧ |z| ≤ β := by
  have hx := gsolve_spec k M r hinj
  have eM : minorA (augA M r) id Fin.castSucc = M := by
    ext a b; simp only [minorA, of_apply, id, augA_castSucc]
  obtain ⟨Δ, hΔ, hΔb⟩ := h.2.2 k le_rfl id Fin.castSucc (Fin.castSucc_injective k)
  rw [eM] at hΔ
  have hdet := det_ne_of_inj M hinj
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast h.1
  refine ⟨Δ, fun h0 => ?_, hΔb, fun j => ?_⟩
  · rw [h0, Int.cast_zero] at hΔ; exact mul_ne_zero hDq hdet hΔ.symm
  set gj : Fin k → Fin (k + 1) := fun b => if b = j then Fin.last k else b.castSucc with hgj
  have hginj : Function.Injective gj := by
    intro b b' hbb
    simp only [hgj] at hbb
    split_ifs at hbb with h1 h2 h2
    · rw [h1, h2]
    · exact absurd hbb.symm (Fin.castSucc_ne_last _)
    · exact absurd hbb (Fin.castSucc_ne_last _)
    · exact Fin.castSucc_injective k hbb
  have eU : minorA (augA M r) id gj = Matrix.updateCol M j r := by
    ext a b
    simp only [minorA, of_apply, id, hgj, updateCol_apply]
    split_ifs
    · exact augA_last M r a
    · exact augA_castSucc M r a b
  obtain ⟨z, hz, hzb⟩ := h.2.2 k le_rfl id gj hginj
  refine ⟨z, ?_, hzb⟩
  rw [hz, eU, ← cramer_q M hinj hx j, hΔ]
  ring

end QuiverMutation.SimpleDesc.Phase
