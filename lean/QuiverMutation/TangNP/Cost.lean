import QuiverMutation.TangNP.Reduction
import QuiverMutation.DecideCost

/-!
# Tang's reduction runs in polynomial time (cost model of `DecideCost.lean`)

Tang (hexagon:2611.00163), Theorem `thm:strong-np`: "The reduction is polynomial also when the matrix
entries are given in unary."

Cost model: the library's `Costed` monad (`DecideCost.lean`): unit-cost integer RAM, steps counted by
`tick k` next to a computation that takes at most `k` steps when done naively.

* `tangReduceC I`: the reduction as a costed program producing the two matrices as lists of rows.
  - It first tests `K = 0` (one step) and then whether every element lies in some triple, by scanning,
    for each of the `3K` elements, the list of `m₀` triples with at most `3` comparisons per triple
    (`coveredC`, `val_coveredC`, `cost_coveredC_le`).
  - In the main case it writes the `N²` entries of each matrix. Computing one entry costs at most
    `m₀ + 64` steps (`entryCost`): decoding the two indices of `Fin N` into Tang's vertex types (at most
    eight comparisons, subtractions, divisions or remainders each), evaluating Tang's case formula for the
    entry (at most sixteen arithmetic operations: the entries are `0, ±a/2, ±a, ±a²K/2, ±2M, 2aM, 2aKM,
    aM, aKM, ±G`), and deciding `e ∈ E_i` (a bounds check `i < m₀`, at most `m₀` steps to fetch the
    `i`-th triple of the list, and at most three comparisons in a three-element set).
* **`tangReduceC_val`**: the program outputs exactly `tangReduce I` (as lists of rows).
* **`tangReduceC_cost`**: at most `10⁵ (m₀ + K + 1)³` steps.
* **`unarySize_le`**: the total size of the output with entries written in unary is at most
  `10⁶ (m₀ + K + 1)⁵`.
-/

namespace TangNP

open QuiverMutation Matrix Tang

/-- Map a costed function over a list. -/
def mapC {α β : Type} (f : α → Costed β) : List α → Costed (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← mapC f l
    pure (b :: bs)

lemma val_mapC {α β : Type} (f : α → Costed β) (l : List α) :
    (mapC f l).val = l.map fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapC, ih]

lemma cost_mapC {α β : Type} (f : α → Costed β) (l : List α) :
    (mapC f l).cost = (l.map fun a => (f a).cost).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapC, ih]

/-- `l.any p`, running every test. -/
def anyC {α : Type} : List α → (α → Costed Bool) → Costed Bool
  | [], _ => pure false
  | a :: l, p => do
    let b ← p a
    let c ← anyC l p
    pure (b || c)

lemma val_anyC {α : Type} (l : List α) (p : α → Costed Bool) :
    (anyC l p).val = l.any fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [anyC, ih]

lemma cost_anyC_le {α : Type} (l : List α) (p : α → Costed Bool) (c : ℕ)
    (h : ∀ a ∈ l, (p a).cost ≤ c) : (anyC l p).cost ≤ l.length * c := by
  induction l with
  | nil => simp [anyC]
  | cons a l ih =>
    simp only [anyC, Costed.cost_bind, Costed.cost_pure, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.succ_mul]
    omega

lemma sum_map_le {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.succ_mul]; omega

lemma sum_map_const {α : Type} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- A matrix as the list of its rows. -/
def toRows {N : ℕ} (A : Mat N) : List (List ℤ) :=
  (List.finRange N).map fun i => (List.finRange N).map fun j => A i j

/-- Writing all entries of a matrix, `k` steps per entry. -/
def rowsC {N : ℕ} (A : Mat N) (k : ℕ) : Costed (List (List ℤ)) :=
  mapC (fun i => mapC (fun j => do tick k; pure (A i j)) (List.finRange N)) (List.finRange N)

lemma val_rowsC {N : ℕ} (A : Mat N) (k : ℕ) : (rowsC A k).val = toRows A := by
  simp [rowsC, val_mapC, toRows]

lemma cost_rowsC {N : ℕ} (A : Mat N) (k : ℕ) : (rowsC A k).cost = N * (N * k) := by
  simp only [rowsC, cost_mapC, Costed.cost_bind, cost_tick, Costed.cost_pure, add_zero,
    sum_map_const, List.length_finRange]

namespace X3C

variable (I : X3C)

/-- The steps for one output entry (see the module docstring). -/
def entryCost : ℕ := I.sets.length + 64

/-- Does every element lie in some triple: for each element scan the list (three comparisons per
triple). -/
def coveredC : Costed Bool :=
  mapC (fun e => anyC I.sets fun s => do tick 3; pure (decide (e ∈ s))) (List.finRange (3 * I.q))
    >>= fun l => pure (l.all id)

lemma val_coveredC : I.coveredC.val = decide I.Covered := by
  simp only [coveredC, Costed.val_bind, Costed.val_pure, val_mapC, val_anyC, Costed.val_bind,
    val_tick]
  rw [Bool.eq_iff_iff]
  simp [Covered, List.all_map]

lemma cost_coveredC_le : I.coveredC.cost ≤ 3 * I.q * (3 * I.sets.length) := by
  simp only [coveredC, Costed.cost_bind, Costed.cost_pure, add_zero, cost_mapC]
  have hin : ∀ e ∈ List.finRange (3 * I.q),
      (anyC I.sets fun s => do tick 3; pure (decide (e ∈ s))).cost ≤ I.sets.length * 3 := by
    intro e _
    apply cost_anyC_le
    intro s _
    simp only [Costed.cost_bind, cost_tick, Costed.cost_pure, add_zero, le_refl]
  have := sum_map_le _ _ _ hin
  rw [List.length_finRange] at this
  calc _ ≤ 3 * I.q * (I.sets.length * 3) := this
    _ = 3 * I.q * (3 * I.sets.length) := by ring

end X3C

/-- **Tang's reduction as a costed program.** -/
def tangReduceC (I : X3C) : Costed (List (List ℤ) × List (List ℤ)) := do
  tick 1
  if I.q = 0 then pure (toRows (0 : Mat 2), toRows (0 : Mat 2))
  else do
    let c ← I.coveredC
    if c then do
      let A ← rowsC I.src I.entryCost
      let B ← rowsC I.tgt I.entryCost
      pure (A, B)
    else pure (toRows (0 : Mat 2), toRows edge2)

/-- **The program computes Tang's reduction.** -/
theorem tangReduceC_val (I : X3C) :
    (tangReduceC I).val = (toRows (tangReduce I).2.1, toRows (tangReduce I).2.2) := by
  by_cases hq : I.q = 0
  · rw [tangReduce_q0 I hq]; simp [tangReduceC, hq]
  by_cases hc : I.Covered
  · rw [tangReduce_main I hq hc]
    simp [tangReduceC, hq, I.val_coveredC, hc, val_rowsC]
  · rw [tangReduce_unc I hq hc]
    simp [tangReduceC, hq, I.val_coveredC, hc]

/-- **Polynomial running time**: at most `10⁵ (m₀ + K + 1)³` steps. -/
theorem tangReduceC_cost (I : X3C) :
    (tangReduceC I).cost ≤ 100000 * (I.sets.length + I.q + 1) ^ 3 := by
  set s := I.sets.length + I.q + 1 with hs
  have hs1 : 1 ≤ s := by omega
  have hs3 : s * s ≤ s ^ 3 := by
    rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ hs1
  have hss : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hcov := I.cost_coveredC_le
  have hcov' : I.coveredC.cost ≤ 9 * s ^ 3 := by
    have h1 : 3 * I.q * (3 * I.sets.length) ≤ 9 * (s * s) := by
      have : I.q ≤ s := by omega
      have : I.sets.length ≤ s := by omega
      calc 3 * I.q * (3 * I.sets.length) = 9 * (I.q * I.sets.length) := by ring
        _ ≤ 9 * (s * s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ‹I.q ≤ s› ‹I.sets.length ≤ s›)
    omega
  have hm : I.m ≤ I.sets.length + 2 * I.q + 7 := by unfold X3C.m; omega
  have hN : I.N ≤ 23 * s := by unfold X3C.N; omega
  have hE : I.entryCost ≤ 64 * s := by unfold X3C.entryCost; omega
  have hNE : I.N * (I.N * I.entryCost) ≤ 33856 * s ^ 3 := by
    have h1 : I.N * (I.N * I.entryCost) ≤ 23 * s * (23 * s * (64 * s)) :=
      Nat.mul_le_mul hN (Nat.mul_le_mul hN hE)
    have h2 : 23 * s * (23 * s * (64 * s)) = 33856 * s ^ 3 := by ring
    omega
  by_cases hq : I.q = 0
  · simp only [tangReduceC, hq, if_true, Costed.cost_bind, cost_tick, Costed.cost_pure]
    omega
  simp only [tangReduceC, hq, if_false, Costed.cost_bind, cost_tick]
  split_ifs
  · simp only [Costed.cost_bind, Costed.cost_pure, cost_rowsC]
    omega
  · simp only [Costed.cost_pure]
    omega

/-- The size of a list of rows with entries written in unary. -/
def unarySize (L : List (List ℤ)) : ℕ := (L.map fun r => (r.map fun x => x.natAbs + 1).sum).sum

lemma unarySize_toRows_le {N : ℕ} (A : Mat N) (B : ℕ) (hB : ∀ i j, (A i j).natAbs ≤ B) :
    unarySize (toRows A) ≤ N * (N * (B + 1)) := by
  unfold unarySize toRows
  rw [List.map_map]
  have := sum_map_le (List.finRange N) ((fun r => (r.map fun x => x.natAbs + 1).sum) ∘
      fun i => (List.finRange N).map fun j => A i j) (N * (B + 1)) (by
    intro i _
    simp only [Function.comp, List.map_map]
    have := sum_map_le (List.finRange N) ((fun x => x.natAbs + 1) ∘ fun j => A i j) (B + 1)
      (fun j _ => by simp only [Function.comp]; exact Nat.add_le_add_right (hB i j) 1)
    rwa [List.length_finRange] at this)
  rwa [List.length_finRange] at this

/-- **Unary output size**: at most `10⁶ (m₀ + K + 1)⁵` (Tang: "The reduction is polynomial also when
the matrix entries are given in unary"). -/
theorem unarySize_le (I : X3C) :
    unarySize (toRows (tangReduce I).2.1) ≤ 1000000 * (I.sets.length + I.q + 1) ^ 5 ∧
      unarySize (toRows (tangReduce I).2.2) ≤ 1000000 * (I.sets.length + I.q + 1) ^ 5 := by
  set s := I.sets.length + I.q + 1 with hs
  have hs1 : 1 ≤ s := by omega
  set B := 400 * (I.q + 1) ^ 3 with hBdef
  have hBs : B ≤ 400 * s ^ 3 := by
    have : I.q + 1 ≤ s := by omega
    have := Nat.pow_le_pow_left this 3
    omega
  have hent : ∀ (i j : Fin (tangReduce I).1),
      ((tangReduce I).2.1 i j).natAbs ≤ B ∧ ((tangReduce I).2.2 i j).natAbs ≤ B := by
    intro i j
    obtain ⟨h1, h2⟩ := tangReduce_entry_le I i j
    have hc : ((B : ℕ) : ℤ) = 400 * ((I.q : ℤ) + 1) ^ 3 := by rw [hBdef]; push_cast; ring
    rw [← Int.natCast_natAbs, ← hc] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hN : (tangReduce I).1 ≤ 23 * s := by have := tangReduce_order I; omega
  have key : ∀ A : Mat (tangReduce I).1, (∀ i j, (A i j).natAbs ≤ B) →
      unarySize (toRows A) ≤ 1000000 * s ^ 5 := by
    intro A hA
    have h1 := unarySize_toRows_le A B hA
    have h2 : (tangReduce I).1 * ((tangReduce I).1 * (B + 1)) ≤ 23 * s * (23 * s * (400 * s ^ 3 + 1)) :=
      Nat.mul_le_mul hN (Nat.mul_le_mul hN (by omega))
    have h3 : 23 * s * (23 * s * (400 * s ^ 3 + 1)) ≤ 1000000 * s ^ 5 := by
      have e1 : 23 * s * (23 * s * (400 * s ^ 3 + 1)) = 211600 * s ^ 5 + 529 * s ^ 2 := by ring
      have e2 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    omega
  exact ⟨key _ fun i j => (hent i j).1, key _ fun i j => (hent i j).2⟩

end TangNP
