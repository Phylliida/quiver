import QuiverMutation.DecideExp

/-!
# How many steps the bounded decision procedure takes

`decideC B : Costed Bool` is the decision procedure of `DecideExp.lean` and of
`mutation_acyclic_bounded.py`, with a step counter. As in the Python file, the certificate box is
the closed form `X = (n + β + 2)^{5(n+3)⁴}` (`certBox`), `β = max |b_ij|`.

* `decideC_correct`: `(decideC B).val = true ↔ MutationAcyclic B` (axiom: `speyerThomas`).
* `decideC_cost`: `(decideC B).cost ≤ (n + β + 2)^{13(n+3)⁶}` (no axioms).

So the procedure answers `YES` or `NO` after at most `(n + β + 2)^{13(n+3)⁶}` steps.

## Cost model

Unit-cost integer RAM: an addition, subtraction, multiplication, negation, comparison, `max` or
`|·|` of two integers costs one step, whatever their size; reading an entry is free. Values are
computed by ordinary Lean functions, and steps are counted by a `tick k` next to each computation
(the "tick" or "time credit" method). A `tick k` is placed only where the computation next to it
takes at most `k` steps when done naively; each docstring lists the counts. The loops — the rounds
of the breadth-first search, the scans of finite sets, the root descent (whose length depends on
the data) — are loops of the monad, so `bind` adds up their steps. A scan of a finite set `s`
(`anyF`) does not stop early: it costs, summed over `s`, the steps to produce an element plus the
steps of the test.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Counting steps -/

/-- A value together with the number of steps spent computing it. -/
structure Costed (α : Type) where
  val : α
  cost : ℕ

namespace Costed

instance : Monad Costed where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

variable {α β : Type}

@[simp] lemma val_pure (a : α) : (pure a : Costed α).val = a := rfl
@[simp] lemma cost_pure (a : α) : (pure a : Costed α).cost = 0 := rfl
@[simp] lemma val_bind (x : Costed α) (f : α → Costed β) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma cost_bind (x : Costed α) (f : α → Costed β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl

end Costed

open Costed

/-- `k` steps. -/
def tick (k : ℕ) : Costed Unit := ⟨(), k⟩

@[simp] lemma val_tick (k : ℕ) : (tick k).val = () := rfl
@[simp] lemma cost_tick (k : ℕ) : (tick k).cost = k := rfl

/-- `l.all p`, running every test. -/
def allC {α : Type} : List α → (α → Costed Bool) → Costed Bool
  | [], _ => pure true
  | a :: l, p => do
    let b ← p a
    let c ← allC l p
    pure (b && c)

lemma val_allC {α : Type} (l : List α) (p : α → Costed Bool) :
    (allC l p).val = l.all fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [allC, ih]

lemma cost_allC_le {α : Type} (l : List α) (p : α → Costed Bool) (c : ℕ)
    (h : ∀ a ∈ l, (p a).cost ≤ c) : (allC l p).cost ≤ l.length * c := by
  induction l with
  | nil => simp [allC]
  | cons a l ih =>
    simp only [allC, cost_bind, cost_pure, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.succ_mul]
    omega

/-- Scan the finite set `s` for an element passing `p`; producing an element costs `w` steps.
The scan does not stop early. -/
def anyF {α : Type} (s : Finset α) (w : ℕ) (p : α → Costed Bool) : Costed Bool :=
  ⟨decide (∃ a ∈ s, (p a).val = true), ∑ a ∈ s, (w + (p a).cost)⟩

lemma cost_anyF_le {α : Type} (s : Finset α) (w : ℕ) (p : α → Costed Bool) (c : ℕ)
    (h : ∀ a ∈ s, (p a).cost ≤ c) : (anyF s w p).cost ≤ s.card * (w + c) := by
  unfold anyF
  calc ∑ a ∈ s, (w + (p a).cost) ≤ ∑ _a ∈ s, (w + c) :=
        Finset.sum_le_sum fun a ha => Nat.add_le_add_left (h a ha) w
    _ = s.card * (w + c) := by simp

/-- `k` rounds of `f`. -/
def iterC {α : Type} (f : α → Costed α) : ℕ → α → Costed α
  | 0, a => pure a
  | k + 1, a => do
    let b ← iterC f k a
    f b

lemma val_iterC {α : Type} (f : α → Costed α) (k : ℕ) (a : α) :
    (iterC f k a).val = (fun x => (f x).val)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterC, ih, Function.iterate_succ_apply']

lemma cost_iterC_le {α : Type} (f : α → Costed α) (k : ℕ) (a : α) (c : ℕ)
    (h : ∀ j < k, (f ((fun x => (f x).val)^[j] a)).cost ≤ c) : (iterC f k a).cost ≤ k * c := by
  induction k with
  | zero => simp [iterC]
  | succ k ih =>
    simp only [iterC, cost_bind]
    rw [val_iterC]
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h k (by omega)
    rw [Nat.succ_mul]
    omega

/-! ### The root test -/

/-- `rootDescent` with steps. Per round: the test for a simple vector (`n²`), `S v` (`2n²`) and
the search for a positive coordinate (`n`); then the reflection, which is
`v - (S v)_i e_i` by `reflMat_mulVec` (`2n`). -/
def rootDescentC (S : Mat n) : ℕ → Vec n → Costed Bool
  | 0, _ => pure false
  | fuel + 1, v => do
    tick (3 * n * n + n)
    if ∃ i, v = simple i then pure true
    else match (List.finRange n).find? (fun i => 0 < (S *ᵥ v) i) with
      | some i => do
        tick (2 * n)
        rootDescentC S fuel (reflMat S (simple i) *ᵥ v)
      | none => pure false

lemma val_rootDescentC (S : Mat n) :
    ∀ fuel v, (rootDescentC S fuel v).val = rootDescent S fuel v
  | 0, v => rfl
  | fuel + 1, v => by
    simp only [rootDescentC, rootDescent, val_bind]
    split_ifs with h
    · rfl
    · split
      · rename_i i hi; simp [hi, val_rootDescentC S fuel]
      · rename_i hi; simp [hi]

lemma cost_rootDescentC_le (S : Mat n) :
    ∀ fuel v, (rootDescentC S fuel v).cost ≤ fuel * (3 * n * n + 3 * n)
  | 0, v => by simp [rootDescentC]
  | fuel + 1, v => by
    have hA : 3 * n * n + 3 * n ≤ (fuel + 1) * (3 * n * n + 3 * n) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
    simp only [rootDescentC, cost_bind, cost_tick]
    split_ifs with h
    · simp only [cost_pure]; omega
    · split
      · rename_i i _
        simp only [cost_bind, cost_tick]
        have := cost_rootDescentC_le S fuel (reflMat S (simple i) *ᵥ v)
        calc _ ≤ (3 * n * n + 3 * n) + fuel * (3 * n * n + 3 * n) := by omega
          _ = (fuel + 1) * (3 * n * n + 3 * n) := by ring
      · simp only [cost_pure]; omega

/-- `isRealRootB` with steps: two sign tests, the height and the negation (`5n`). -/
def isRealRootC (S : Mat n) (v : Vec n) : Costed Bool := do
  tick (5 * n)
  if Nonneg v then rootDescentC S (height v).toNat v
  else if Nonpos v then rootDescentC S (height (-v)).toNat (-v)
  else pure false

lemma val_isRealRootC (S : Mat n) (v : Vec n) : (isRealRootC S v).val = isRealRootB S v := by
  simp only [isRealRootC, isRealRootB, val_bind]
  split_ifs <;> simp [val_rootDescentC]

lemma height_toNat_le {X : ℕ} {v : Vec n} (h : ∀ i, |v i| ≤ X) : (height v).toNat ≤ n * X := by
  have : height v ≤ (n * X : ℕ) := by
    calc height v ≤ ∑ _i : Fin n, (X : ℤ) := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h i)
      _ = (n * X : ℕ) := by simp
  omega

lemma cost_isRealRootC_le (S : Mat n) {X : ℕ} {v : Vec n} (h : ∀ i, |v i| ≤ X) :
    (isRealRootC S v).cost ≤ 5 * n + n * X * (3 * n * n + 3 * n) := by
  have h' : ∀ i, |(-v) i| ≤ X := fun i => by simpa using h i
  have e1 := height_toNat_le h
  have e2 := height_toNat_le h'
  simp only [isRealRootC, cost_bind, cost_tick]
  split_ifs
  · have := cost_rootDescentC_le S (height v).toNat v
    have := Nat.mul_le_mul_right (3 * n * n + 3 * n) e1
    omega
  · have := cost_rootDescentC_le S (height (-v)).toNat (-v)
    have := Nat.mul_le_mul_right (3 * n * n + 3 * n) e2
    omega
  · simp

/-! ### The certificate check -/

/-- Steps of `Certificate.check` other than the root tests: `cartan B⁰` (`2n²`), skew-symmetry
(`2n²`), upper labelling (`2n²`: an index test and a sign test per entry); obtuseness, for each
of `n²` pairs: the index test `a ≠ b` (`1`), four sign tests (`4n`), the form `(r_a, r_b)`
(`2n² + 2n`) and a comparison (`1`); positive vectors first, for each of `n²` pairs the index test
(`1`) and two sign tests (`2n`); the two products of `n` reflections, each starting from the
identity (`n²`), each reflection `1 - v (vS)` (`4n²`) multiplied in (`2n³`); the matrix
comparison (`n²`); the exchange matrix, for each of `n²` entries `B⁰ r_b` (`2n²`), a dot product
(`2n`) and a comparison (`1`). -/
def checkBase (n : ℕ) : ℕ :=
  2 * n * n + 2 * n * n + 2 * n * n + n * n * (6 * n + 2 * n * n + 2) + n * n * (2 * n + 1) +
    2 * (n * n + n * (4 * n * n + 2 * n * n * n)) + n * n + n * n * (2 * n * n + 2 * n + 1)

/-- `Certificate.check` with steps. -/
def checkC (c : Certificate n) (B : Mat n) : Costed Bool := do
  tick (checkBase n)
  let roots ← allC (List.finRange n) fun a => isRealRootC (cartan c.B0) (c.r a)
  pure (decide (IsSkew c.B0) && decide (UpperLabelled c.B0) && roots &&
    decide (∀ a b, a ≠ b → SameSign (c.r a) (c.r b) → bil (cartan c.B0) (c.r a) (c.r b) ≤ 0) &&
    decide (∀ a b, a < b → ¬ (Nonpos (c.r a) ∧ Nonneg (c.r b))) &&
    decide (reflProd (cartan c.B0) c.r = coxeter c.B0) &&
    decide (∀ a b, B (c.σ a) (c.σ b) = c.r a ⬝ᵥ (c.B0 *ᵥ c.r b)))

lemma val_checkC (c : Certificate n) (B : Mat n) : (checkC c B).val = c.check B := by
  simp only [checkC, val_bind, val_pure, val_allC, val_isRealRootC]
  rfl

lemma cost_checkC_le {X : ℕ} (c : Certificate n) (B : Mat n) (hr : c.r ∈ matBox n X) :
    (checkC c B).cost ≤ checkBase n + n * (5 * n + n * X * (3 * n * n + 3 * n)) := by
  simp only [checkC, cost_bind, cost_tick, cost_pure]
  have := cost_allC_le (List.finRange n) (fun a => isRealRootC (cartan c.B0) (c.r a)) _
    fun a _ => cost_isRealRootC_le (cartan c.B0) fun i => mem_matBox.1 hr a i
  simp only [List.length_finRange] at this
  omega

/-- `certSearch` with steps: producing a matrix of the box costs `n²` steps, a permutation `n`. -/
def certSearchC (X : ℕ) (M : Mat n) : Costed Bool :=
  anyF (matBox n X) (n * n) fun B0 =>
    anyF (matBox n X) (n * n) fun r =>
      anyF (Finset.univ : Finset (Equiv.Perm (Fin n))) n fun σ =>
        checkC ⟨B0, r, σ⟩ M

lemma val_certSearchC (X : ℕ) (M : Mat n) : (certSearchC X M).val = certSearch X M := by
  unfold certSearchC certSearch anyF
  exact decide_eq_decide.2 (by simp [val_checkC])

/-! ### The breadth-first search and the procedure -/

/-- One round of the breadth-first search, on duplicate-free lists. The output list starts as a
copy of `S` (`n²` per element; charged below as `n²` per pair, since `n ≥ 1` when `n² > 0`).
Then for each of the `|S| n` pairs `(M, k)`: the mutation (`12n²`: per entry two index tests, two
negations, four `max`, two products, two sums), the box test (`2n²`), the scan of the output list,
which has at most `|S|(n + 1)` entries (`n²` each), and the insertion (`1`). -/
def bfsStepC (K : ℕ) (S : Finset (Mat n)) : Costed (Finset (Mat n)) := do
  tick (S.card * n * (15 * n * n + S.card * (n + 1) * (n * n) + 1))
  pure (bfsStep K S)

@[simp] lemma val_bfsStepC (K : ℕ) (S : Finset (Mat n)) : (bfsStepC K S).val = bfsStep K S := rfl

/-- The certificate box of `mutation_acyclic_bounded.py`. -/
def certBox (n β : ℕ) : ℕ := (n + β + 2) ^ (5 * (n + 3) ^ 4)

/-- **The decision procedure, with steps.** First `β = max |b_ij|` (`2n²`), `K` (`1`), the
exponent `5(n+3)⁴` (`8`), `X` (`5(n+3)⁴` products) and the number of rounds `(2K+1)^{n²} + 1`
(`n² + 3`); then the breadth-first search inside the box `K`, and the certificate search with
entries `≤ X` at each quiver found. -/
def decideC (B : Mat n) : Costed Bool := do
  tick (3 * n * n + 5 * (n + 3) ^ 4 + 12)
  let K := max (maxAbs B) 2
  let R ← iterC (bfsStepC K) ((2 * K + 1) ^ (n * n) + 1) {B}
  anyF R (n * n) fun M => certSearchC (certBox n (maxAbs B)) M

lemma val_decideC (B : Mat n) : (decideC B).val =
    decide (∃ M ∈ reach (max (maxAbs B) 2) B, certSearch (certBox n (maxAbs B)) M = true) := by
  simp only [decideC, val_bind, anyF, val_iterC, val_bfsStepC, val_certSearchC]
  rfl

/-- **Correctness.** `decideC B` answers `true` exactly for mutation-acyclic `B`. -/
theorem decideC_correct {B : Mat n} (hB : IsSkew B) :
    (decideC B).val = true ↔ MutationAcyclic B := by
  rw [val_decideC, decide_eq_true_iff]
  constructor
  · rintro ⟨M, hM, hc⟩
    obtain ⟨l, rfl⟩ := exists_seq_of_mem_reach hM
    obtain ⟨ks, hks⟩ := mutationAcyclic_of_certSearch hc
    exact ⟨l ++ ks, by rwa [mutateSeq_append]⟩
  · intro h
    obtain ⟨M, hr, hd⟩ := smallSeed' n B hB h (maxAbs B) (abs_le_maxAbs B)
    exact ⟨M, mem_reach hr, certSearch_of_smallData (smallData_mono hd (certBound'_le n _))⟩

/-! ### The step bound -/

section Steps

private lemma pw_mul {q x y a c : ℕ} (hx : x ≤ q ^ a) (hy : y ≤ q ^ c) : x * y ≤ q ^ (a + c) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

private lemma pw_mono {q a c x : ℕ} (hq : 2 ≤ q) (hx : x ≤ q ^ a) (h : a ≤ c) : x ≤ q ^ c :=
  hx.trans (Nat.pow_le_pow_right (by omega) h)

private lemma pw_add {q x y a : ℕ} (hq : 2 ≤ q) (hx : x ≤ q ^ a) (hy : y ≤ q ^ a) :
    x + y ≤ q ^ (a + 1) := by
  rw [pow_succ]
  calc x + y ≤ q ^ a + q ^ a := Nat.add_le_add hx hy
    _ = q ^ a * 2 := by ring
    _ ≤ q ^ a * q := Nat.mul_le_mul_left _ hq

private lemma nest_le {m b f w : ℕ} (hb : 1 ≤ b) (hf : 1 ≤ f) :
    m + b * (m + b * (m + f * w)) ≤ b * (b * (f * (3 * m + w))) := by
  have e1 : 1 ≤ b * b * f := Nat.mul_pos (Nat.mul_pos hb hb) hf
  have e2 : b ≤ b * b * f := (Nat.le_mul_of_pos_right b hb).trans (Nat.le_mul_of_pos_right _ hf)
  have e3 : b * b ≤ b * b * f := Nat.le_mul_of_pos_right _ hf
  nlinarith [Nat.mul_le_mul_left m e1, Nat.mul_le_mul_left m e2, Nat.mul_le_mul_left m e3]

/-- Steps of the breadth-first search: every intermediate set has at most `(2K+1)^{n²} + 1`
elements (`iter_sub`). -/
lemma cost_bfs_le (K : ℕ) (B : Mat n) (j : ℕ) :
    (iterC (bfsStepC K) j {B}).cost ≤ j * (((2 * K + 1) ^ (n * n) + 1) * n *
      (15 * n * n + ((2 * K + 1) ^ (n * n) + 1) * (n + 1) * (n * n) + 1)) := by
  refine cost_iterC_le _ _ _ _ fun i _ => ?_
  have hc : ((bfsStep K)^[i] {B}).card ≤ (2 * K + 1) ^ (n * n) + 1 :=
    (Finset.card_le_card (iter_sub K B i)).trans (card_insert_matBox_le K B)
  simp only [bfsStepC, cost_bind, cost_tick, cost_pure, add_zero, val_bind, val_pure]
  gcongr

/-- Steps of the certificate search at one quiver. -/
lemma cost_certSearchC_le (X : ℕ) (M : Mat n) :
    (certSearchC X M).cost ≤ (matBox n X).card * (n * n + (matBox n X).card * (n * n +
      n.factorial * (n + (checkBase n + n * (5 * n + n * X * (3 * n * n + 3 * n)))))) := by
  unfold certSearchC
  refine cost_anyF_le _ _ _ _ fun B0 _ => cost_anyF_le _ _ _ _ fun r hr => ?_
  have := cost_anyF_le (Finset.univ : Finset (Equiv.Perm (Fin n))) n _ _
    fun σ _ => cost_checkC_le ⟨B0, r, σ⟩ M hr
  simpa [Finset.card_univ, Fintype.card_perm] using this

private lemma expo_facts (n : ℕ) {P : Prop}
    (k : ∀ t, n ≤ t → n * n ≤ t ^ 2 → t ^ 4 * (n * n) ≤ t ^ 6 → 9 ≤ t ^ 2 → 9 * t ^ 2 ≤ t ^ 4 →
      9 * t ^ 4 ≤ t ^ 6 → t ≤ t ^ 2 → t = n + 3 → P) : P := by
  have f6 : 9 ≤ (n + 3) ^ 2 :=
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (n + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have f2 : n * n ≤ (n + 3) ^ 2 := by nlinarith
  refine k (n + 3) (by omega) f2 ?_ f6 ?_ ?_ (by nlinarith) rfl
  · calc (n + 3) ^ 4 * (n * n) ≤ (n + 3) ^ 4 * (n + 3) ^ 2 := Nat.mul_le_mul_left _ f2
      _ = (n + 3) ^ 6 := by ring
  · calc 9 * (n + 3) ^ 2 ≤ (n + 3) ^ 2 * (n + 3) ^ 2 := Nat.mul_le_mul_right _ f6
      _ = (n + 3) ^ 4 := by ring
  · calc 9 * (n + 3) ^ 4 ≤ (n + 3) ^ 2 * (n + 3) ^ 4 := Nat.mul_le_mul_right _ f6
      _ = (n + 3) ^ 6 := by ring

private lemma expo_init (n : ℕ) : 3 * n * n + 5 * (n + 3) ^ 4 + 12 ≤ 12 * (n + 3) ^ 6 :=
  expo_facts n fun t _ f2 _ f6 f5 f4 _ ht => by subst ht; nlinarith

private lemma expo_bfs (n : ℕ) :
    3 * (n * n) + 1 + ((3 * (n * n) + 1 + 1) + (3 * (n * n) + 1 + 7)) ≤ 12 * (n + 3) ^ 6 :=
  expo_facts n fun t _ f2 _ f6 f5 f4 _ ht => by subst ht; nlinarith

private lemma expo_search (n : ℕ) :
    (3 * (n * n) + 1) + ((5 * (n + 3) ^ 4 + 2) * (n * n) +
      ((5 * (n + 3) ^ 4 + 2) * (n * n) + (n + (5 * (n + 3) ^ 4 + 10)))) ≤ 12 * (n + 3) ^ 6 :=
  expo_facts n fun t hn f2 f1 f6 f5 f4 f7 ht => by subst ht; nlinarith

/-- The number of rounds of the breadth-first search. -/
private lemma rounds_le {n K q : ℕ} (hq : 2 ≤ q) (hK : 2 * K + 1 ≤ q ^ 3) :
    (2 * K + 1) ^ (n * n) + 1 ≤ q ^ (3 * (n * n) + 1) := by
  have h1 : (2 * K + 1) ^ (n * n) ≤ q ^ (3 * (n * n)) :=
    calc (2 * K + 1) ^ (n * n) ≤ (q ^ 3) ^ (n * n) := Nat.pow_le_pow_left hK _
      _ = q ^ (3 * (n * n)) := by rw [← pow_mul]
  exact pw_add hq h1 (Nat.one_le_pow _ _ (by omega))

private lemma bfs_total {n K q : ℕ} (hq : 2 ≤ q) (hnq : n + 2 ≤ q) (hK : 2 * K + 1 ≤ q ^ 3) :
    ((2 * K + 1) ^ (n * n) + 1) * (((2 * K + 1) ^ (n * n) + 1) * n *
      (15 * n * n + ((2 * K + 1) ^ (n * n) + 1) * (n + 1) * (n * n) + 1)) ≤
      q ^ (12 * (n + 3) ^ 6) := by
  have hL := rounds_le (n := n) hq hK
  generalize (2 * K + 1) ^ (n * n) + 1 = L at hL ⊢
  have i1 : 15 * n * n + 1 ≤ q ^ (3 * (n * n) + 1 + 6) := by
    have h16 : 16 ≤ q ^ 4 :=
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
    have hl : 1 ≤ q ^ (3 * (n * n) + 1) := Nat.one_le_pow _ _ (by omega)
    have hqq : (n + 2) * (n + 2) ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnq hnq
    have e : q ^ (3 * (n * n) + 1 + 6) = q ^ (3 * (n * n) + 1) * (q ^ 2 * q ^ 4) := by
      rw [← pow_add, ← pow_add]
    rw [e]
    nlinarith [Nat.mul_le_mul hqq h16, Nat.mul_le_mul_right (q ^ 2 * q ^ 4) hl]
  have i2 : L * (n + 1) * (n * n) ≤ q ^ (3 * (n * n) + 1 + 6) := by
    have h1 : n + 1 ≤ q ^ 1 := by rw [pow_one]; omega
    have h2 : n * n ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact pw_mono hq (pw_mul (pw_mul hL h1) h2) (by omega)
  have i3 : 15 * n * n + L * (n + 1) * (n * n) + 1 ≤ q ^ (3 * (n * n) + 1 + 7) :=
    calc 15 * n * n + L * (n + 1) * (n * n) + 1
        = (15 * n * n + 1) + L * (n + 1) * (n * n) := by ring
      _ ≤ _ := pw_add hq i1 i2
  have hn1 : n ≤ q ^ 1 := by rw [pow_one]; omega
  exact pw_mono hq (pw_mul hL (pw_mul (pw_mul hL hn1) i3)) (expo_bfs n)

private lemma search_total {n q r : ℕ} (hq : 2 ≤ q) (hnq : n ≤ q)
    (hr : r ≤ q ^ (3 * (n * n) + 1)) :
    r * (n * n + (matBox n (q ^ (5 * (n + 3) ^ 4))).card * (n * n +
      (matBox n (q ^ (5 * (n + 3) ^ 4))).card * (n * n + n.factorial * (n + (checkBase n +
        n * (5 * n + n * q ^ (5 * (n + 3) ^ 4) * (3 * n * n + 3 * n))))))) ≤
      q ^ (12 * (n + 3) ^ 6) := by
  have hexp := expo_search n
  generalize 5 * (n + 3) ^ 4 = E at hexp ⊢
  have hX1 : 1 ≤ q ^ E := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ q ^ 2 := by nlinarith
  have hX2 : 2 * q ^ E + 1 ≤ q ^ (E + 2) := by rw [pow_add]; nlinarith
  have h64 : 64 ≤ q ^ 6 :=
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ q ^ 6 := Nat.pow_le_pow_left hq 6
  have e10 : q ^ 6 * (q ^ 4 * q ^ E) = q ^ (E + 10) := by
    rw [← pow_add, ← pow_add]; ring_nf
  generalize q ^ E = X at hX1 hX2 e10 ⊢
  have hb : (matBox n X).card ≤ q ^ ((E + 2) * (n * n)) :=
    calc _ ≤ (2 * X + 1) ^ (n * n) := card_matBox_le n X
      _ ≤ (q ^ (E + 2)) ^ (n * n) := Nat.pow_le_pow_left hX2 _
      _ = _ := by rw [← pow_mul]
  have hb1 : 1 ≤ (matBox n X).card := Finset.card_pos.2 ⟨0, mem_matBox.2 fun i j => by simp⟩
  have hf : n.factorial ≤ q ^ n := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hnq n)
  have hcc : 3 * (n * n) + (n + (checkBase n + n * (5 * n + n * X * (3 * n * n + 3 * n)))) ≤
      q ^ (E + 10) := by
    have p1 : n ≤ q ^ 4 := hnq.trans (Nat.le_self_pow (by norm_num) q)
    have p2 : n ^ 2 ≤ q ^ 4 :=
      (Nat.pow_le_pow_left hnq 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    have p3 : n ^ 3 ≤ q ^ 4 :=
      (Nat.pow_le_pow_left hnq 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    have p4 : n ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hnq 4
    have p5 : q ^ 4 ≤ q ^ 4 * X := Nat.le_mul_of_pos_right _ hX1
    have p6 : n ^ 3 * X ≤ q ^ 4 * X := Nat.mul_le_mul_right X p3
    have p7 : n ^ 4 * X ≤ q ^ 4 * X := Nat.mul_le_mul_right X p4
    have s1 : 3 * (n * n) + (n + (checkBase n + n * (5 * n + n * X * (3 * n * n + 3 * n)))) ≤
        64 * (q ^ 4 * X) := by
      unfold checkBase; nlinarith
    rw [← e10]
    exact s1.trans (Nat.mul_le_mul_right _ h64)
  have hnest := nest_le (m := n * n) (w := n + (checkBase n +
    n * (5 * n + n * X * (3 * n * n + 3 * n)))) hb1 (Nat.factorial_pos n)
  exact (Nat.mul_le_mul_left r hnest).trans
    (pw_mono hq (pw_mul hr (pw_mul hb (pw_mul hb (pw_mul hf hcc)))) hexp)

/-- **The step bound.** The procedure stops after at most `(n + β + 2)^{13(n+3)⁶}` steps,
`β = max |b_ij|`. -/
theorem decideC_cost (B : Mat n) :
    (decideC B).cost ≤ (n + maxAbs B + 2) ^ (13 * (n + 3) ^ 6) := by
  have hdec : (decideC B).cost = (3 * n * n + 5 * (n + 3) ^ 4 + 12) +
      ((iterC (bfsStepC (max (maxAbs B) 2)) ((2 * max (maxAbs B) 2 + 1) ^ (n * n) + 1) {B}).cost +
       (anyF (reach (max (maxAbs B) 2) B) (n * n) (certSearchC (certBox n (maxAbs B)))).cost) := by
    simp only [decideC, cost_bind, cost_tick, val_iterC, val_bfsStepC]
    rfl
  rw [hdec]
  have hq : 2 ≤ n + maxAbs B + 2 := by omega
  have hK : 2 * max (maxAbs B) 2 + 1 ≤ (n + maxAbs B + 2) ^ 3 := by
    have h4 : 4 ≤ (n + maxAbs B + 2) ^ 2 := by nlinarith
    have h3 : (n + maxAbs B + 2) ^ 3 = (n + maxAbs B + 2) * (n + maxAbs B + 2) ^ 2 := by ring
    have h5 := Nat.mul_le_mul_left (n + maxAbs B + 2) h4
    have : 2 * max (maxAbs B) 2 + 1 ≤ 2 * maxAbs B + 5 := by omega
    omega
  have hA := (expo_init n).trans (Nat.lt_pow_self (n := 12 * (n + 3) ^ 6) (by omega : 1 < n + maxAbs B + 2)).le
  have hB := (cost_bfs_le (max (maxAbs B) 2) B _).trans (bfs_total hq (by omega) hK)
  have hR := (card_reach_le (max (maxAbs B) 2) B).trans (rounds_le (n := n) hq hK)
  have hS := (cost_anyF_le _ _ _ _ fun M _ => cost_certSearchC_le (certBox n (maxAbs B)) M).trans
    (search_total hq (by omega) hR)
  generalize (n + maxAbs B + 2) = q at hq hA hB hS ⊢
  have h4 : 3 ≤ q ^ 2 := by nlinarith
  have h6 : 2 ≤ (n + 3) ^ 6 :=
    calc 2 ≤ 3 ^ 6 := by norm_num
      _ ≤ (n + 3) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  calc _ ≤ 3 * q ^ (12 * (n + 3) ^ 6) := by omega
    _ ≤ q ^ 2 * q ^ (12 * (n + 3) ^ 6) := Nat.mul_le_mul_right _ h4
    _ = q ^ (12 * (n + 3) ^ 6 + 2) := by rw [← pow_add, add_comm]
    _ ≤ q ^ (13 * (n + 3) ^ 6) := Nat.pow_le_pow_right (by omega) (by omega)

end Steps

end QuiverMutation
