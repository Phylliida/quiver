import QuiverMutation.SimpleDesc.PhaseBitsSolveGen

/-!
# Bit sizes inside `Affine.gsolve`, part 2: every value of every level

`StepB M r i B` lists every rational that `gsolve` computes (or tests) at a level `(M, r)` of size `k + 1` with
pivot row `i`, and asserts that each has denominator and absolute numerator at most `B` (`RatB`):

* the entries `M j l` and `r j` (operands of the pivot tests `M j 0 ≠ 0`);
* the elimination: the quotients `M (σj) 0 / M i 0`, the products `· * M i l.succ` and `· * r i`, the reduced
  entries `redM M i j l`, `redR M r i j` (the differences);
* the back substitution, with `x' = gsolve k (redM M i) (redR M r i)` (the recursive call): `x' l`, the products
  `M i l.succ * x' l`, every partial sum `∑ l ∈ S, M i l.succ * x' l` (any `S`, so any summation order), the
  differences `r i − ∑ l ∈ S, …`, the final quotient `(r i − ∑ l, …) / M i 0`, and the output `gsolve (k+1) M r`.

`MInv.stepB`: under the minor invariant (`MInv (augA M r) D β`) and injectivity, `StepB M r i (K·β²)` for every
`K ≥ k + 2` (entries, quotients, reduced entries and solutions are `z/w` with `|z|, |w| ≤ β`; products and sums
have the common denominator `D·Δ'` with `|D·Δ'| ≤ β²`).

**`gsolve_bits`** (headline): for an injective integer system with `|M i j| ≤ a` (`1 ≤ a`) and `|r i| ≤ b`, at
every level of the recursion (`GLevel`), `StepB` holds with the uniform bound
`gB k a b = (k+1)·(k!·a^k·max(b,1))²`. `GLevel.find_some`: on such systems the pivot search never fails, so these
levels are all the work `gsolve` does.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset Affine

/-- **Every value computed at one level of `gsolve`** (size `k + 1`, pivot row `i`) has denominator and absolute
numerator `≤ B`. -/
def StepB {k : ℕ} (M : Fin (k + 1) → Fin (k + 1) → ℚ) (r : Fin (k + 1) → ℚ) (i : Fin (k + 1)) (B : ℤ) : Prop :=
  (∀ j l, RatB (M j l) B) ∧ (∀ j, RatB (r j) B) ∧
  (∀ j : Fin k, RatB (M (i.succAbove j) 0 / M i 0) B ∧ RatB (M (i.succAbove j) 0 / M i 0 * r i) B ∧
    RatB (redR M r i j) B ∧
    ∀ l : Fin k, RatB (M (i.succAbove j) 0 / M i 0 * M i l.succ) B ∧ RatB (redM M i j l) B) ∧
  (∀ l : Fin k, RatB (gsolve k (redM M i) (redR M r i) l) B ∧
    RatB (M i l.succ * gsolve k (redM M i) (redR M r i) l) B) ∧
  (∀ S : Finset (Fin k), RatB (∑ l ∈ S, M i l.succ * gsolve k (redM M i) (redR M r i) l) B ∧
    RatB (r i - ∑ l ∈ S, M i l.succ * gsolve k (redM M i) (redR M r i) l) B) ∧
  RatB ((r i - ∑ l, M i l.succ * gsolve k (redM M i) (redR M r i) l) / M i 0) B ∧
  (∀ j, RatB (gsolve (k + 1) M r j) B)

lemma StepB.mono {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {r : Fin (k + 1) → ℚ} {i : Fin (k + 1)} {B B' : ℤ}
    (h : StepB M r i B) (hB : B ≤ B') : StepB M r i B' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨fun j l => (h1 j l).mono hB, fun j => (h2 j).mono hB,
    fun j => ⟨(h3 j).1.mono hB, (h3 j).2.1.mono hB, (h3 j).2.2.1.mono hB,
      fun l => ⟨((h3 j).2.2.2 l).1.mono hB, ((h3 j).2.2.2 l).2.mono hB⟩⟩,
    fun l => ⟨(h4 l).1.mono hB, (h4 l).2.mono hB⟩, fun S => ⟨(h5 S).1.mono hB, (h5 S).2.mono hB⟩, h6.mono hB,
    fun j => (h7 j).mono hB⟩

/-- A product of two fractions `z₁/D₁ · z₂/D₂` with all four integers `≤ β`. -/
lemma RatB.mul_frac {x y : ℚ} {D1 D2 z1 z2 β : ℤ} (h1 : D1 ≠ 0) (h2 : D2 ≠ 0) (hx : (z1 : ℚ) = D1 * x)
    (hy : (z2 : ℚ) = D2 * y) (b1 : |D1| ≤ β) (b2 : |D2| ≤ β) (c1 : |z1| ≤ β) (c2 : |z2| ≤ β) :
    RatB (x * y) (β ^ 2) := by
  have hβ : 0 ≤ β := le_trans (abs_nonneg _) b1
  refine RatB.of_frac (D := D1 * D2) (z := z1 * z2) (mul_ne_zero h1 h2) ?_ ?_ ?_
  · push_cast; rw [hx, hy]; ring
  · rw [abs_mul, sq]; exact mul_le_mul b1 b2 (abs_nonneg _) hβ
  · rw [abs_mul, sq]; exact mul_le_mul c1 c2 (abs_nonneg _) hβ

lemma quot_eq {D a p : ℚ} (hp : p ≠ 0) : D * a = D * p * (a / p) := by
  field_simp

/-- **All values of one level**, under the minor invariant: `StepB M r i (K·β²)` for `K ≥ k + 2`. -/
theorem MInv.stepB {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {r : Fin (k + 1) → ℚ} {D β : ℤ}
    (h : MInv (augA M r) D β) (hinj : Inj M) {i : Fin (k + 1)}
    (hf : (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) = some i) {K : ℤ} (hK : (k : ℤ) + 2 ≤ K) :
    StepB M r i (K * β ^ 2) := by
  have hD0 := h.1
  have hDb := h.2.1
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have hβ1 : 1 ≤ β := le_trans (Int.one_le_abs hD0) hDb
  have hB : β ≤ K * β ^ 2 := by nlinarith
  have hB2 : β ^ 2 ≤ K * β ^ 2 := by nlinarith
  have hp := pivot_ne hf
  set x' := gsolve k (redM M i) (redR M r i) with hx'
  have hinj' := inj_redM hinj hp
  obtain ⟨D', -, h'⟩ := h.step (i := i) (by rw [augA_zero]; exact hp)
  rw [← augA_red] at h'
  have eM : ∀ j l, ∃ z : ℤ, (z : ℚ) = D * M j l ∧ |z| ≤ β := fun j l => by
    have := h.entry j l.castSucc; rwa [augA_castSucc] at this
  have er : ∀ j, ∃ z : ℤ, (z : ℚ) = D * r j ∧ |z| ≤ β := fun j => by
    have := h.entry j (Fin.last _); rwa [augA_last] at this
  choose zM hzM hzMb using eM
  choose zr hzr hzrb using er
  obtain ⟨Δ', hΔ'0, hΔ'b, hy⟩ := h'.sol hinj'
  choose y hy hyb using hy
  obtain ⟨Δ, hΔ0, hΔb, hw⟩ := h.sol hinj
  have hzp0 : zM i 0 ≠ 0 := by
    intro h0; have := hzM i 0; rw [h0, Int.cast_zero] at this; exact mul_ne_zero hDq hp this.symm
  -- quotients `M (σj) 0 / M i 0 = zM (σj) 0 / zM i 0`
  have hq : ∀ j : Fin k, ((zM (i.succAbove j) 0 : ℤ) : ℚ) = (zM i 0 : ℚ) * (M (i.succAbove j) 0 / M i 0) :=
    fun j => by rw [hzM, hzM]; exact quot_eq hp
  have hDΔ : |D * Δ'| ≤ β ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hDb hΔ'b (abs_nonneg _) (by linarith)
  have hcard : ∀ S : Finset (Fin k), (S.card : ℤ) ≤ k := fun S => by
    have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
  -- partial sums: common denominator `D·Δ'`
  have hsum : ∀ S : Finset (Fin k), ((∑ l ∈ S, zM i l.succ * y l : ℤ) : ℚ) =
      (D * Δ' : ℤ) * ∑ l ∈ S, M i l.succ * x' l := fun S => by
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hzM, hy]; ring
  have hsumb : ∀ S : Finset (Fin k), |∑ l ∈ S, zM i l.succ * y l| ≤ k * β ^ 2 := fun S => by
    calc |∑ l ∈ S, zM i l.succ * y l| ≤ ∑ l ∈ S, |zM i l.succ * y l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ S, β ^ 2 := sum_le_sum fun l _ => by
          rw [abs_mul, sq]; exact mul_le_mul (hzMb _ _) (hyb l) (abs_nonneg _) (by linarith)
      _ = S.card * β ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * β ^ 2 := mul_le_mul_of_nonneg_right (hcard S) (by positivity)
  have hDΔ0 : D * Δ' ≠ 0 := mul_ne_zero hD0 hΔ'0
  have e0 : gsolve (k + 1) M r 0 = (r i - ∑ l, M i l.succ * x' l) / M i 0 := by
    simp only [gsolve, hf, Fin.cons_zero]
    rfl
  refine ⟨fun j l => (RatB.of_frac hD0 (hzM j l) hDb (hzMb j l)).mono hB,
    fun j => (RatB.of_frac hD0 (hzr j) hDb (hzrb j)).mono hB,
    fun j => ⟨(RatB.of_frac hzp0 (hq j) (hzMb _ _) (hzMb _ _)).mono hB,
      (RatB.mul_frac hzp0 hD0 (hq j) (hzr i) (hzMb _ _) hDb (hzMb _ _) (hzrb _)).mono hB2, ?_,
      fun l => ⟨(RatB.mul_frac hzp0 hD0 (hq j) (hzM i l.succ) (hzMb _ _) hDb (hzMb _ _) (hzMb _ _)).mono hB2,
        ?_⟩⟩,
    fun l => ⟨(RatB.of_frac hΔ'0 (hy l) hΔ'b (hyb l)).mono hB,
      (RatB.mul_frac hD0 hΔ'0 (hzM i l.succ) (hy l) hDb hΔ'b (hzMb _ _) (hyb l)).mono hB2⟩,
    fun S => ⟨?_, ?_⟩, ?_, fun j => ?_⟩
  · have := h'.entry_ratB j (Fin.last _); rw [augA_last] at this; exact this.mono hB
  · have := h'.entry_ratB j l.castSucc; rw [augA_castSucc] at this; exact this.mono hB
  · refine RatB.of_frac hDΔ0 (hsum S) (le_trans hDΔ hB2) (le_trans (hsumb S) ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine RatB.of_frac (z := zr i * Δ' - ∑ l ∈ S, zM i l.succ * y l) hDΔ0 ?_ (le_trans hDΔ hB2) ?_
    · rw [Int.cast_sub, hsum S]; push_cast; rw [hzr]; ring
    · have h1 : |zr i * Δ'| ≤ β ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hzrb i) hΔ'b (abs_nonneg _) (by linarith)
      have h2 := abs_sub (zr i * Δ') (∑ l ∈ S, zM i l.succ * y l)
      have h3 := hsumb S
      nlinarith
  · obtain ⟨z, hz, hzb⟩ := hw 0
    rw [← e0]; exact (RatB.of_frac hΔ0 hz hΔb hzb).mono hB
  · obtain ⟨z, hz, hzb⟩ := hw j
    exact (RatB.of_frac hΔ0 hz hΔb hzb).mono hB

/-- On an injective system the pivot search succeeds at every level of size `≥ 1`. -/
lemma find_some_of_inj {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} (hM : Inj M) :
    ∃ i, (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) = some i := by
  rcases hf : (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with _ | i
  · exfalso
    have h0 : ∀ i, M i 0 = 0 := fun i => by
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      simpa using this
    have := hM (Pi.single 0 1) (fun i => by
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]; simp [h0 i])
    have h1 := congr_fun this 0
    simp at h1
  · exact ⟨i, rfl⟩

/-- The uniform bound `(k+1)·(k!·a^k·max(b,1))²`. -/
def gB (k : ℕ) (a b : ℤ) : ℤ := (k + 1) * gbeta k a b ^ 2

/-- **Bit sizes inside the Gaussian elimination `gsolve`** (Bareiss / Chio: the entries after elimination are
ratios of minors of `[M | r]`). For an injective integer system `M x = r` with `|M i j| ≤ a` (`1 ≤ a`) and
`|r i| ≤ b`, at every level `(M', r')` of the recursion of `gsolve k M r` (size `k' + 1`, pivot row `i` chosen by
`find?`), every value computed there (`StepB`: entries, pivot quotients, products, reduced entries and
right-hand sides, the recursive solution, the back-substitution products, partial sums and differences, the
final quotient, the level's output) has denominator and absolute numerator at most
`gB k a b = (k+1)·(k!·a^k·max(b,1))²`. -/
theorem gsolve_bits {k : ℕ} (N : Fin k → Fin k → ℤ) (ρ : Fin k → ℤ) {a b : ℤ} (ha : 1 ≤ a)
    (hN : ∀ i j, |N i j| ≤ a) (hρ : ∀ i, |ρ i| ≤ b) (hinj : Inj fun i j => (N i j : ℚ))
    {k' : ℕ} {M : Fin (k' + 1) → Fin (k' + 1) → ℚ} {r : Fin (k' + 1) → ℚ}
    (hl : GLevel (fun i j => (N i j : ℚ)) (fun i => (ρ i : ℚ)) (k' + 1) M r) {i : Fin (k' + 1)}
    (hf : (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i) :
    StepB M r i (gB k a b) := by
  obtain ⟨hI, D, hD⟩ := hl.inv (MInv.base N ρ ha hN hρ) hinj
  have hk := hl.le
  exact hD.stepB hI hf (by omega)

/-- On an injective system every level of size `≥ 1` has a pivot (the `none` branch of `gsolve` is never taken). -/
theorem GLevel.find_some {k : ℕ} {M0 : Fin k → Fin k → ℚ} {r0 : Fin k → ℚ} (hinj : Inj M0) {k' : ℕ}
    {M : Fin (k' + 1) → Fin (k' + 1) → ℚ} {r : Fin (k' + 1) → ℚ} (hl : GLevel M0 r0 (k' + 1) M r) :
    ∃ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i := by
  -- injectivity along the levels
  have hI : Inj M := by
    suffices H : ∀ {k'' : ℕ} {M' : Fin k'' → Fin k'' → ℚ} {r' : Fin k'' → ℚ}, GLevel M0 r0 k'' M' r' → Inj M' from
      H hl
    intro k'' M' r' h
    induction h with
    | refl => exact hinj
    | step _ hf ih => exact inj_redM ih (pivot_ne hf)
  exact find_some_of_inj hI

end QuiverMutation.SimpleDesc.Phase
