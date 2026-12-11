import QuiverMutation.SkewUG.RootTestCS
import QuiverMutation.DecideCost

/-!
# The cost of the symmetrizable real-root test (SKEWAFF2)

`rootTestCS A v : Costed Bool` is `rootTestS` with a step counter (`val_rootTestCS`), so it decides `IsRR A v` for
every symmetrizable GCM (**`rootTestCS_iff`**), and on every input (any integer matrix `A`) it takes at most
`RPS n (size X)` steps when `|v_i| ≤ X` (**`cost_rootTestCS_le`**), a polynomial:
`RPS n s ≤ 10^8 (n+2)^35 (n+s+2)` (**`cost_rootTestCS_poly`**). The bound does not depend on the entries of `A`.

## Cost model

Unit-cost RAM as in `DecideCost.lean`, extended as in the template's affine macro (`Affine/MacroF.lean`, whose
`preCostF` charges the rational Gaussian elimination `gsolve` per operation): an addition, subtraction,
multiplication, division, comparison, `round`, `gcd`/`lcm` of two integers or rationals costs one step; reading an
entry is free; vectors are materialized (a functional vector stored as an array). Every loop of the algorithm
other than the phase loop has a fuel that is a polynomial in `n`, so each phase is charged once with an upper bound
`cPhaseS n` for all its loops at full fuel (`tick` before the computation); the phases are a loop of the monad.
The docstrings of the step counts list what is counted, with `B = n + 1` (every component has `m ≤ n` nodes, and
all fuels are monotone in `m`).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Costed

variable {n : ℕ}

/-! ### Step counts -/

/-- The fuels of the terminal test, at `k ≤ n` nodes: `N1 ≤ B^10 + 1`, `N2 ≤ (4 N1 + 1) B^10 + 1`. -/
def N1n (n : ℕ) : ℕ := (n + 1) ^ 10 + 1
def N2n (n : ℕ) : ℕ := (4 * N1n n + 1) * (n + 1) ^ 10 + 1

/-- Steps of the terminal test `termS` (`k ≤ n` nodes, `B = n + 1`):
* the support, `resM`, `resV`: `3B²`;
* one step of the greedy descent `descG`: the simple-root test (`k²` comparisons), `firstPos` (sorting the nodes
  `k²`, the pairings `2k²`, `k` comparisons), the reflection (`4k`), the list cell: `≤ 10B²`; `descG` with fuel
  `N1` runs twice (`.1` and `.2`), with fuel `N2` once, each with at most fuel `+ 1` steps;
* `findPair` on the `≤ N1 + 1` visited states: `≤ (N1+1)²` pairs, each a difference and the null test
  (`2k² + 3k ≤ 5B²`);
* `jumpK` (`4B²`), the jumped vector (`2B`) and the final comparison (`1`). -/
def cTermS (n : ℕ) : ℕ :=
  3 * (n + 1) ^ 2 + 20 * (n + 1) ^ 2 * (N1n n + 1) + 5 * (n + 1) ^ 2 * (N1n n + 1) ^ 2 + 4 * (n + 1) ^ 2 +
    2 * (n + 1) + 10 * (n + 1) ^ 2 * (N2n n + 1) + 1

/-- The fuels of the fast path at `m ≤ n` nodes: `Kper m ≤ Kn`, descent fuel `Fk m k ≤ FkN` (`k ≤ Kper m`),
`Dcap m ≤ 13 B^10`, `Ftail m ≤ FtN`. -/
def Kn (n : ℕ) : ℕ := 4 * (n + 1) ^ 10
def FkN (n : ℕ) : ℕ := (Kn n + 2) * (n + 1) ^ 10
def FtN (n : ℕ) : ℕ := (2 * (n + 1) * Kn n * (13 * (n + 1) ^ 10) + 1) * (n + 1) ^ 10 + 1

/-- Steps of the affine fast path `fastS` on `m ≤ n` nodes (`B = n + 1`):
* the null vector: `lastCol` (`2m²`), `gsolve` (`≤ B³`: level `j` finds a pivot, forms the reduced system with
  `3j² + 3j` operations, and back-substitutes with `2j + 2`), `nullQ`, `denL`, `clearD`, `gcdL`, `primV`
  (`7m`): `≤ 10B³`; `nullOK`: `6B²`; the level and its test: `3`;
* the shears: for each node `a` and each `k ≤ Kper m`, the vector `e_a + kδ` (`2m + 1`), the descent `descW`
  (per step the simple-root test `m²`, `firstPos` `3m² + m`, the reflection `4m`: `≤ 11B²`, at most `FkN + 1`
  steps), the word (`3 (FkN + 1) + 2`): `≤ 15 B² (FkN + 2)` per `k`; the `isSome` tests `B`;
* `Σ δ`, the right-hand side and `gsolve` for `cvS`, the exponents (`6m`): `B³ + 11B`;
* the prefix: per node two `spowTot` (a word of length `≤ 2FkN + 4`: the shift `S` and its check `4m|w| + 2m`,
  two register plays `6m|w|`, the closed form `3m + 4`, the reversal `|w|`): `≤ 27 B (2FkN + 5)` per node;
* the tail: `≤ FtN + 1` steps, each a scan of lexicographic signs (`4m`), two firings (`4m`), a register update
  (`2m`), so `≤ 11B`; the final sum `B`. -/
def cFastS (n : ℕ) : ℕ :=
  10 * (n + 1) ^ 3 + 6 * (n + 1) ^ 2 + 3 + (n + 1) * Kn n * 15 * (n + 1) ^ 2 * (FkN n + 2) + (n + 1) +
    (n + 1) ^ 3 + 11 * (n + 1) + 27 * (n + 1) ^ 2 * (2 * FkN n + 5) + 11 * (n + 1) * (FtN n + 1) + (n + 1)

/-- Steps of the fold of one component (`foldC` with `compS`): the closure `compS` (`n` closure steps of
`2n² + n`): `3B³`; the sorted node list (`B²`) and `gtOf` (`B`); the PD simulation with fuel `B^8 + 1` (per step
the pairings of the component `(2n + 1) m` and a reflection `4n`: `≤ 7B²`; the final test `3B²`), the positions
(`2B²`), the fast path, the subtraction of the totals (`3B²`). -/
def cFoldC (n : ℕ) : ℕ :=
  3 * (n + 1) ^ 3 + (n + 1) ^ 2 + (n + 1) + 7 * (n + 1) ^ 2 * ((n + 1) ^ 8 + 2) + 3 * (n + 1) ^ 2 +
    2 * (n + 1) ^ 2 + cFastS n + 3 * (n + 1) ^ 2

/-- Steps of a phase: the pairings `A x` (`2B²`), the terminal condition and the small set (`3B²`), the terminal
test, the fold of `T` (for each of the `n` nodes a membership test `B` and a component fold), the test
`0 ≤ x' ≤ x` (`2B`). Both branches are charged. -/
def cPhaseS (n : ℕ) : ℕ :=
  5 * (n + 1) ^ 2 + 2 * (n + 1) + cTermS n + (n + 1) * ((n + 1) + cFoldC n)

/-! ### The costed test -/

variable (A : Matrix (Fin n) (Fin n) ℤ)

/-- The phases, with fuel and step counter. -/
def loopCS : ℕ → (Fin n → ℤ) → Costed Bool
  | 0, _ => pure false
  | f + 1, x => do
    tick (cPhaseS n)
    if ∀ i, 0 < x i → -10000 * pairC A x i ≤ x i then pure (termS A x)
    else
      match foldT A (smallT A x) x with
      | none => pure false
      | some x' => if ∀ j, 0 ≤ x' j ∧ x' j ≤ x j then loopCS f x' else pure false

/-- **The costed real-root test.** Steps before the phases: two sign tests and a negation (`3n`), the height
(`n`), and (`4`); the fuel: the bit length of the height (`4 size + 4`, as in `RootTest.rootTestC`). -/
def rootTestCS (v : Fin n → ℤ) : Costed Bool := do
  tick (4 * n + 4)
  if ∀ i, 0 ≤ v i then do
    tick (4 * Nat.size (ht v).toNat + 4)
    loopCS A (fuelS v) v
  else if ∀ i, v i ≤ 0 then do
    tick (4 * Nat.size (ht (-v)).toNat + 4)
    loopCS A (fuelS (-v)) (-v)
  else pure false

lemma val_loopCS : ∀ (f : ℕ) (x : Fin n → ℤ), (loopCS A f x).val = loopS A f x := by
  intro f
  induction f with
  | zero => intro x; rfl
  | succ f ih =>
    intro x
    simp only [loopCS, loopS, val_bind]
    split_ifs with h1
    · rfl
    · rcases foldT A (smallT A x) x with _ | x'
      · rfl
      · simp only
        split_ifs
        · exact ih _
        · rfl

/-- **The costed test computes `rootTestS`.** -/
theorem val_rootTestCS (v : Fin n → ℤ) : (rootTestCS A v).val = rootTestS A v := by
  simp only [rootTestCS, rootTestS, val_bind]
  split_ifs
  · exact val_loopCS A _ _
  · exact val_loopCS A _ _
  · rfl

variable {A} in
/-- **Correctness of the costed real-root test** (symmetrizable GCM `A`, any vector `v`). -/
theorem rootTestCS_iff {d : Fin n → ℤ} (h : SGCM A d) (v : Fin n → ℤ) :
    (rootTestCS A v).val = true ↔ IsRR A v := by
  rw [val_rootTestCS]; exact rootTestS_iff h v

lemma cost_loopCS_le : ∀ (f : ℕ) (x : Fin n → ℤ), (loopCS A f x).cost ≤ f * cPhaseS n := by
  intro f
  induction f with
  | zero => intro x; simp [loopCS]
  | succ f ih =>
    intro x
    simp only [loopCS, cost_bind]
    have htick : (tick (cPhaseS n)).cost = cPhaseS n := rfl
    rw [htick]
    split_ifs with h1
    · simp only [cost_pure]; rw [Nat.succ_mul]; omega
    · rcases foldT A (smallT A x) x with _ | x'
      · simp only [cost_pure]; rw [Nat.succ_mul]; omega
      · simp only
        split_ifs
        · have := ih x'; rw [Nat.succ_mul]; omega
        · simp only [cost_pure]; rw [Nat.succ_mul]; omega

/-! ### The bound -/

lemma size_mul_leS (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma size_le_selfS (a : ℕ) : Nat.size a ≤ a := Nat.size_le.2 Nat.lt_two_pow_self

lemma size_ht_le {x : Fin n → ℤ} {X : ℕ} (hx : ∀ i, 0 ≤ x i) (hX : ∀ i, x i ≤ X) :
    Nat.size (ht x).toNat ≤ n + Nat.size X := by
  have h1 : ht x ≤ ((n * X : ℕ) : ℤ) := by
    calc ht x ≤ ∑ _i : Fin n, (X : ℤ) := Finset.sum_le_sum fun i _ => hX i
      _ = ((n * X : ℕ) : ℤ) := by simp
  have h0 : 0 ≤ ht x := Finset.sum_nonneg fun i _ => hx i
  have h2 : (ht x).toNat ≤ n * X := by omega
  calc Nat.size (ht x).toNat ≤ Nat.size (n * X) := Nat.size_le_size h2
    _ ≤ Nat.size n + Nat.size X := size_mul_leS n X
    _ ≤ n + Nat.size X := Nat.add_le_add_right (size_le_selfS n) _

/-- The step bound: `s` is the bit length of the largest entry. -/
def RPS (n s : ℕ) : ℕ := 8 * n + 8 + 4 * s + (n * (KdS * (n + s) + 1) + 1) * cPhaseS n

/-- **The cost of the real-root test** (every integer matrix `A`, every `v` with `|v_i| ≤ X`). -/
theorem cost_rootTestCS_le (v : Fin n → ℤ) {X : ℕ} (hv : ∀ i, |v i| ≤ X) :
    (rootTestCS A v).cost ≤ RPS n (Nat.size X) := by
  have key : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ X) →
      (tick (4 * Nat.size (ht x).toNat + 4)).cost + (loopCS A (fuelS x) x).cost ≤
        4 * (n + Nat.size X) + 4 + (n * (KdS * (n + Nat.size X) + 1) + 1) * cPhaseS n := by
    intro x hx hX
    have hs := size_ht_le hx hX
    have h1 : (tick (4 * Nat.size (ht x).toNat + 4)).cost = 4 * Nat.size (ht x).toNat + 4 := rfl
    have h2 := cost_loopCS_le A (fuelS x) x
    have h3 : fuelS x ≤ n * (KdS * (n + Nat.size X) + 1) + 1 := by
      unfold fuelS
      have := Nat.mul_le_mul_left KdS hs
      have := Nat.mul_le_mul_left n (Nat.add_le_add_right this 1)
      omega
    have h4 := Nat.mul_le_mul_right (cPhaseS n) h3
    omega
  simp only [rootTestCS, cost_bind]
  have h0 : (tick (4 * n + 4)).cost = 4 * n + 4 := rfl
  rw [h0]
  unfold RPS
  split_ifs with h1 h2
  · have := key v h1 fun i => (le_abs_self _).trans (hv i)
    simp only [cost_bind] at this ⊢
    omega
  · have hn : ∀ i, 0 ≤ (-v) i := fun i => by simp only [Pi.neg_apply]; linarith [h2 i]
    have := key (-v) hn fun i => by simpa using (neg_le_abs (v i)).trans (hv i)
    simp only [cost_bind] at this ⊢
    omega
  · simp only [cost_pure]; omega


/-! ### A polynomial bound -/

lemma cPhaseS_le (n : ℕ) : cPhaseS n ≤ 2500 * (n + 1) ^ 34 := by
  simp only [cPhaseS, cTermS, cFoldC, cFastS, N2n, N1n, FtN, FkN, Kn]
  generalize hB : n + 1 = B
  have hB1 : 1 ≤ B := by omega
  have hk : ∀ k ≤ 34, B ^ k ≤ B ^ 34 := fun k hk => Nat.pow_le_pow_right hB1 hk
  have h1 : B ≤ B ^ 34 := by simpa using hk 1 (by norm_num)
  have h0 : 1 ≤ B ^ 34 := Nat.one_le_pow _ _ hB1
  ring_nf
  linarith [hk 2 (by norm_num), hk 3 (by norm_num), hk 4 (by norm_num), hk 10 (by norm_num),
    hk 11 (by norm_num), hk 12 (by norm_num), hk 13 (by norm_num), hk 14 (by norm_num), hk 20 (by norm_num),
    hk 21 (by norm_num), hk 22 (by norm_num), hk 23 (by norm_num), hk 24 (by norm_num), hk 31 (by norm_num),
    hk 32 (by norm_num), hk 33 (by norm_num), hk 5 (by norm_num), hk 6 (by norm_num), hk 7 (by norm_num),
    hk 8 (by norm_num), hk 9 (by norm_num), hk 15 (by norm_num), hk 16 (by norm_num), hk 17 (by norm_num),
    hk 18 (by norm_num), hk 19 (by norm_num), hk 25 (by norm_num), hk 26 (by norm_num), hk 27 (by norm_num),
    hk 28 (by norm_num), hk 29 (by norm_num), hk 30 (by norm_num)]

lemma RPS_le (n s : ℕ) : RPS n s ≤ 10 ^ 8 * (n + 2) ^ 35 * (n + s + 2) := by
  unfold RPS
  have hc := cPhaseS_le n
  have hK : KdS = 20000 := rfl
  rw [hK]
  have hp1 : (n + 1) ^ 34 ≤ (n + 2) ^ 34 := Nat.pow_le_pow_left (by omega) 34
  have hp0 : 1 ≤ (n + 2) ^ 34 := Nat.one_le_pow _ _ (by omega)
  have hf : n * (20000 * (n + s) + 1) + 1 ≤ 20001 * ((n + 2) * (n + s + 2)) := by nlinarith
  have e : (n + 2) ^ 35 = (n + 2) ^ 34 * (n + 2) := pow_succ _ _
  calc 8 * n + 8 + 4 * s + (n * (20000 * (n + s) + 1) + 1) * cPhaseS n
      ≤ 8 * (n + s + 2) * (n + 2) ^ 34 + 20001 * ((n + 2) * (n + s + 2)) * (2500 * (n + 2) ^ 34) := by
        have h1 : 8 * n + 8 + 4 * s ≤ 8 * (n + s + 2) * (n + 2) ^ 34 := by nlinarith
        have h2 : (n * (20000 * (n + s) + 1) + 1) * cPhaseS n ≤
            20001 * ((n + 2) * (n + s + 2)) * (2500 * (n + 2) ^ 34) :=
          Nat.mul_le_mul hf (hc.trans (Nat.mul_le_mul_left _ hp1))
        omega
    _ ≤ 10 ^ 8 * (n + 2) ^ 35 * (n + s + 2) := by
        rw [e]
        have : 8 * (n + s + 2) * (n + 2) ^ 34 ≤ (n + 2) ^ 34 * (n + 2) * (n + s + 2) * 8 := by
          nlinarith [Nat.zero_le ((n + 2) ^ 34 * (n + s + 2))]
        nlinarith [Nat.zero_le ((n + 2) ^ 34 * (n + 2) * (n + s + 2))]

/-- **The real-root test is polynomial**: at most `10^8 (n+2)^35 (n + size X + 2)` steps when `|v_i| ≤ X`, for
every integer matrix `A`. -/
theorem cost_rootTestCS_poly (v : Fin n → ℤ) {X : ℕ} (hv : ∀ i, |v i| ≤ X) :
    (rootTestCS A v).cost ≤ 10 ^ 8 * (n + 2) ^ 35 * (n + Nat.size X + 2) :=
  (cost_rootTestCS_le A v hv).trans (RPS_le n _)

end SkewUG

end QuiverMutation
