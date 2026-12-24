import QuiverMutation.SimpleDesc.PhaseCostKDefs

/-!
# PHASE with bit costs (definitions)

The costed PHASE variants `descendPhKC` and `descendPhKLC` of `PhaseCostKDefs.lean` count operations in the unit-cost
model of `DecideCost.lean`. Here every counted operation is also charged by the **size of its operands**.

## The cost model (schoolbook arithmetic, bit operations)

* `BC α` is `Costed α` with one more field `mx`: `bind` adds the operation counts and takes the maximum of `mx`.
  `btick k X` stands for `k` unit operations **all of whose operands and results have absolute value at most `X`**
  (for a rational: numerator and denominator). `BC.toC` forgets `mx`; it is a monad morphism (`rfl`).
* The instrumented programs `…KB` below are the programs `…KC` of `PhaseCostKDefs.lean` (and the helpers of
  `PhaseCostDefs.lean`, `PhaseCostComp.lean` they call) with every `tick k` replaced by `btick k X`, where `X` is an
  explicit expression in the values read at that point. `PhaseBitCostVal.lean` proves `(…KB …).toC = …KC …`, so the
  values and the operation counts are exactly PCOST's.
* Integer ticks use `X = opX b = 64 (b + 1)^4`, where `b` is the sum of the ℓ¹ magnitudes (`nrmZ`, `nrmM`, `natAbs`)
  of the data read by the tick (and `n`, which bounds every label, list length and counter compared there). Every
  operand or result of those operations is a read entry, a product of at most four read entries, a sum of such
  products over a set of indices, or at most `32` times one of these (the constants of `hcheck`), hence at most
  `opX b` in absolute value. Rational ticks (the solver `gsolveB` and the rounding in `foldTB`) add
  `hq q = |num q| + den q` for every rational operand and result (including the prefix sums of the back
  substitution).
* A unit operation on operands of at most `B` bits (`B = Nat.size X`) costs at most `uBill B = 32 (B + 1)²` bit
  operations: an integer addition, subtraction or comparison costs `≤ 2B + 1`, a schoolbook multiplication or
  division `≤ (B + 1)²`; a rational operation forms the unreduced numerator and denominator (`≤ 3` products and one
  sum of `B`-bit integers, `≤ 4(B + 1)²`), reduces by their gcd (Euclid's algorithm on integers of `m = 2B + 1` bits
  with schoolbook division: at most `2m + 2` division steps, the quotients have at most `m + 2m + 2` bits in total,
  so `≤ 5(m + 1)² = 20(B + 1)²`), and divides twice exactly (`≤ 8(B + 1)²`).
* `bitCost x = x.cost * uBill (Nat.size x.mx)`: every operation is charged at the largest operand size met in the
  run, an upper bound for the bit operations of the run.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ}

/-! ### The monad -/

/-- A value, the number of unit operations spent, and a bound for every operand and result met. -/
structure BC (α : Type) where
  val : α
  cost : ℕ
  mx : ℕ

namespace BC

instance : Monad BC where
  pure a := ⟨a, 0, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost, max x.mx (f x.val).mx⟩

variable {α β : Type}

@[simp] lemma val_pure (a : α) : (pure a : BC α).val = a := rfl
@[simp] lemma cost_pure (a : α) : (pure a : BC α).cost = 0 := rfl
@[simp] lemma mx_pure (a : α) : (pure a : BC α).mx = 0 := rfl
@[simp] lemma val_bind (x : BC α) (f : α → BC β) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma cost_bind (x : BC α) (f : α → BC β) : (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] lemma mx_bind (x : BC α) (f : α → BC β) : (x >>= f).mx = max x.mx (f x.val).mx := rfl

/-- Forget the operand bound. -/
def toC (x : BC α) : Costed α := ⟨x.val, x.cost⟩

@[simp] lemma toC_pure (a : α) : (pure a : BC α).toC = pure a := rfl
@[simp] lemma toC_bind (x : BC α) (f : α → BC β) : (x >>= f).toC = x.toC >>= fun a => (f a).toC := rfl
@[simp] lemma toC_val (x : BC α) : x.toC.val = x.val := rfl
@[simp] lemma toC_cost (x : BC α) : x.toC.cost = x.cost := rfl

end BC

/-- `k` unit operations whose operands and results are at most `X` in absolute value. -/
def btick (k X : ℕ) : BC Unit := ⟨(), k, X⟩

@[simp] lemma toC_btick (k X : ℕ) : (btick k X).toC = tick k := rfl
@[simp] lemma val_btick (k X : ℕ) : (btick k X).val = () := rfl
@[simp] lemma cost_btick (k X : ℕ) : (btick k X).cost = k := rfl
@[simp] lemma mx_btick (k X : ℕ) : (btick k X).mx = X := rfl

/-! ### Magnitudes and charges -/

/-- ℓ¹ magnitude of an integer vector. -/
def nrmZ (v : Vec n) : ℕ := ∑ i, (v i).natAbs

/-- ℓ¹ magnitude of an integer matrix. -/
def nrmM (M : Mat n) : ℕ := ∑ i, ∑ j, (M i j).natAbs

/-- ℓ¹ magnitude of an integer vector on the listed labels. -/
def nrmL (l : List (Fin n)) (v : Vec n) : ℕ := (l.map fun m => (v m).natAbs).sum

/-- Bound for entries, products of at most four entries and their sums, from the ℓ¹ magnitude `b`. -/
def opX (b : ℕ) : ℕ := 64 * (b + 1) ^ 4

/-- Size of a rational: numerator plus denominator. -/
def hq (q : ℚ) : ℕ := q.num.natAbs + q.den

/-- Bit operations of one unit operation on operands of at most `B` bits. -/
def uBill (B : ℕ) : ℕ := 32 * (B + 1) ^ 2

/-- **Bit cost**: every counted operation charged at the largest operand size of the run. -/
def bitCost {α : Type} (x : BC α) : ℕ := x.cost * uBill (Nat.size x.mx)

/-- Magnitude of a call context: `n`, the pairing matrix and the heights (with the call height `H = h_y`). -/
def Ctx.cmag (c : Ctx n) : ℕ := n + nrmM c.G + nrmZ c.h

/-! ### Gaussian elimination, growth loop, components -/

/-- Operands of the elimination step of `gsolve` (pivot row `i`): entries, right-hand side, quotients, products,
reduced entries and reduced right-hand side. -/
def redX {k : ℕ} (M : Fin (k + 1) → Fin (k + 1) → ℚ) (r : Fin (k + 1) → ℚ) (i : Fin (k + 1)) : ℕ :=
  (∑ j, ∑ l, hq (M j l)) + (∑ j, hq (r j)) +
    ∑ j : Fin k, (hq (M (i.succAbove j) 0 / M i 0) + hq (M (i.succAbove j) 0 / M i 0 * r i) +
      hq (r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i) +
      ∑ l : Fin k, (hq (M (i.succAbove j) 0 / M i 0 * M i l.succ) +
        hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ)))

/-- Operands of the back substitution of `gsolve` (pivot row `i`, solution `x'` of the reduced system): entries,
right-hand side, `x'`, the products, every prefix sum and its difference with `r_i`, and the final quotient. -/
def backX {k : ℕ} (M : Fin (k + 1) → Fin (k + 1) → ℚ) (r : Fin (k + 1) → ℚ) (i : Fin (k + 1))
    (x' : Fin k → ℚ) : ℕ :=
  (∑ j, ∑ l, hq (M j l)) + (∑ j, hq (r j)) + (∑ l, (hq (x' l) + hq (M i l.succ * x' l))) +
    (∑ t : Fin (k + 1), (hq (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l) +
      hq (r i - ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l))) +
    hq ((r i - ∑ l, M i l.succ * x' l) / M i 0)

/-- `gsolveC` with operand bounds. -/
def gsolveB : (k : ℕ) → (Fin k → Fin k → ℚ) → (Fin k → ℚ) → BC (Fin k → ℚ)
  | 0, _, _ => pure Fin.elim0
  | k + 1, M, r => do
    btick (k + 1) (∑ j, hq (M j 0))
    match (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with
    | none => pure fun _ => 0
    | some i => do
      btick (3 * k * k + 3 * k) (redX M r i)
      let x' ← gsolveB k (fun j l => M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ)
        (fun j => r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i)
      btick (2 * k + 2) (backX M r i x')
      pure (Fin.cons ((r i - ∑ l, M i l.succ * x' l) / M i 0) x')

/-- `growLoopC` with operand bounds (`g = G b`, marks `b`). -/
def growLoopB (G : Mat n) (A : Finset (Fin n)) : ℕ → Vec n → Vec n → BC (GO n)
  | 0, _, _ => pure .oof
  | k + 1, b, g => do
    btick (2 * n) (opX (n + nrmZ g))
    match (List.finRange n).find? (fun l => decide (l ∈ A) && decide (g l < 0)) with
    | none => pure (.ok b)
    | some l => do
      btick 1 (opX (n + nrmZ b))
      if b l = 6 then pure .indef
      else do
        btick (n + 1) (opX (n + nrmZ b + nrmZ g + nrmM G))
        growLoopB G A k (b + ev l) (fun m => g m + G m l)

/-- `frontLoopC` with operand bounds (adjacency tests read `G`; set operations on labels). -/
def frontLoopB (G : Mat n) (A : Finset (Fin n)) :
    ℕ → Finset (Fin n) × Finset (Fin n) → BC (Finset (Fin n) × Finset (Fin n))
  | 0, PR => pure PR
  | k + 1, PR => do
    btick (n * (PR.2 \ PR.1).card + 2 * n) (opX (n + nrmM G))
    frontLoopB G A k (frontStep G A PR)

/-- `compKC` with operand bounds. -/
def compKB (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : BC (Finset (Fin n)) := do
  let PR ← frontLoopB G A n (∅, {j})
  pure PR.2

/-! ### The phase with budgets -/

namespace Ctx

variable (c : Ctx n)

/-- Continue after `cont`. -/
def bindKB (r : PO n × KS) (f : Vec n → KS → BC (PO n × KS)) : BC (PO n × KS) :=
  match r with
  | (.cont W, s) => f W s
  | r => pure r

/-- `fireKC` with operand bounds: the budget test (`fc ≤ 4n²`), the update of `W` and the height check. -/
def fireKB (W : Vec n) (i : Fin n) (a : ℤ) (s : KS) (k : Vec n → KS → BC (PO n × KS)) : BC (PO n × KS) := do
  btick 1 (opX (n + s.fc))
  if fireBud n ≤ s.fc then pure (.rej, s)
  else do
    btick (2 * n + 10) (opX (c.cmag + nrmZ W + a.natAbs))
    match hcheck c.H (c.ht (W + a • ev i)) with
    | .cont => k (W + a • ev i) ⟨s.fc + 1, s.fs⟩
    | .stop ε => pure (.stop (W + a • ev i) ε, ⟨s.fc + 1, s.fs⟩)
    | .rej => pure (.rej, ⟨s.fc + 1, s.fs⟩)

/-- `sweepKC` with operand bounds. -/
def sweepKB : List (Fin n) → Vec n → KS → BC (PO n × KS)
  | [], W, s => pure (.cont W, s)
  | i :: l, W, s => do
    btick (2 * n + 1) (opX (c.cmag + nrmZ W))
    c.fireKB W i (c.p W i) s (sweepKB l)

/-- `pdSortKC` with operand bounds. -/
def pdSortKB (C : Finset (Fin n)) : ℕ → Vec n → Vec n → KS → BC (PO n × KS)
  | 0, _, _, s => pure (.oof, s)
  | f + 1, W, pv, s => do
    btick (2 * n) (opX (n + nrmZ pv))
    match (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < pv l)) with
    | none => pure (.cont W, s)
    | some l => do
      btick (2 * n) (opX (c.cmag + nrmZ pv))
      c.fireKB W l (pv l) s (fun W' s' => pdSortKB C f W' (c.updP pv (pv l) l) s')

/-- `corrLoopKC` with operand bounds (pairings read on `Jl` only). -/
def corrLoopKB (Jl : List (Fin n)) : ℕ → Vec n → Vec n → BC (Option (Vec n))
  | 0, _, _ => pure none
  | f + 1, W, pv => do
    btick Jl.length (opX (n + nrmL Jl pv))
    match Jl.find? (fun l => decide (0 < pv l)) with
    | none => pure (some W)
    | some l => do
      btick (2 * Jl.length + 1) (opX (c.cmag + nrmZ W + nrmL Jl pv))
      corrLoopKB Jl f (W + pv l • ev l) (fun m => if m ∈ Jl then pv m - pv l * c.G l m else pv m)

/-- The rounded coefficients of the fold from the solution `w` (as in `foldTC`). -/
def fOfW (J : Finset (Fin n)) (d W : Vec n) (w : Fin (c.delList J d).length → ℚ) : Vec n := fun l =>
  match (List.finRange (c.delList J d).length).find? (fun a => (c.delList J d).get a = l) with
  | some a => roundQ (w a / (c.lev J d W : ℚ))
  | none => 0

/-- Operands of the second tick of the fold: the pairings, the level, the rationals `w_a`, `w_a/L`, `w_a/L + 1/2`,
the rounded coefficients `f`, the coefficient `cc` and the marks. -/
def foldX (J : Finset (Fin n)) (d W pv : Vec n) (w : Fin (c.delList J d).length → ℚ) : ℕ :=
  opX (c.cmag + nrmZ pv + (c.lev J d W).natAbs + nrmZ (c.fOfW J d W w) +
      ((∑ l ∈ J, pv l * c.fOfW J d W w l) - c.lev J d W *
        ((∑ l ∈ J, ∑ m ∈ J, c.fOfW J d W w l * c.G l m * c.fOfW J d W w m) / 2)).natAbs + nrmZ d) +
    ∑ a, (hq (w a) + hq (w a / (c.lev J d W : ℚ)) + hq (w a / (c.lev J d W : ℚ) + 1 / 2))

/-- `foldTC` with operand bounds. -/
def foldTB (J : Finset (Fin n)) (d W pv : Vec n) : BC (Vec n) := do
  btick (4 * n) (opX (n + nrmZ d))
  let F := c.delList J d
  let k := F.length
  let w ← gsolveB k (fun a b => (c.G (F.get a) (F.get b) : ℚ)) (fun a => (pv (F.get a) : ℚ))
  btick (n * (k + 3) + 3 * n * n + 6 * n + 3) (c.foldX J d W pv w)
  let L := c.lev J d W
  let f : Vec n := fun l => match (List.finRange k).find? (fun a => F.get a = l) with
    | some a => roundQ (w a / (L : ℚ))
    | none => 0
  let cc := (∑ l ∈ J, pv l * f l) - L * ((∑ l ∈ J, ∑ m ∈ J, f l * c.G l m * f m) / 2)
  pure (L • f + cc • d)

/-- The label of the reflection branch. -/
def reflI (J : Finset (Fin n)) (W : Vec n) : Fin n :=
  ((List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < c.p W l))).getD c.y

/-- The coefficient `k` of the reflection branch. -/
def reflK (J : Finset (Fin n)) (d W : Vec n) : ℤ :=
  (c.ht W - 2 * c.h (c.reflI J W)) / (2 * ∑ l ∈ J, d l * c.h l)

/-- The vector `β = e_i + k d` of the reflection branch. -/
def reflB (J : Finset (Fin n)) (d W : Vec n) : Vec n := ev (c.reflI J W) + c.reflK J d W • d

/-- The amount `a = βᵀ p` of the reflection branch. -/
def reflA (J : Finset (Fin n)) (d W : Vec n) : ℤ := ∑ l, c.reflB J d W l * c.p W l

/-- Operands of the reflection branch and its height check. -/
def reflX (J : Finset (Fin n)) (d W : Vec n) : ℕ :=
  opX (c.cmag + nrmZ W + nrmZ (c.p W) + nrmZ d + (c.reflK J d W).natAbs + nrmZ (c.reflB J d W) +
    (c.reflA J d W).natAbs + nrmZ (W + c.reflA J d W • c.reflB J d W))

/-- `affOpKC` with operand bounds. -/
def affOpKB (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (s : KS) : BC (PO n × KS) := do
  btick (n * (2 * n + 1) + n) (opX (c.cmag + nrmZ W))
  if ∀ l ∈ J, c.p W l ≤ 0 then pure (.cont W, s)
  else do
    btick (2 * n + 1) (opX (c.cmag + nrmZ W + nrmZ d))
    if 0 < c.lev J d W then do
      btick (n + 1) (opX (n + s.fs))
      if n < s.fs + J.card then pure (.rej, s)
      else do
        let t ← c.foldTB J d W (c.p W)
        btick (n * (2 * n + 1) + 2 * n) (opX (c.cmag + nrmZ W + nrmZ t))
        let r ← c.corrLoopKB (jList J) fc (W + t) (c.p (W + t))
        match r with
        | none => pure (.oof, ⟨s.fc, s.fs + J.card⟩)
        | some W' => do
          btick (2 * n + 9) (opX (c.cmag + nrmZ W'))
          pure (c.chk W', ⟨s.fc, s.fs + J.card⟩)
    else do
      btick (12 * n + 13) (c.reflX J d W)
      pure (c.affOp J d fc W, s)

/-- `sortCompKC` with operand bounds. -/
def sortCompKB (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) (s : KS) : BC (PO n × KS) := do
  btick (n * (2 * n + 1)) (opX (c.cmag + nrmZ b))
  if ∀ l ∈ C, gb c.G b l = 0 then do
    btick n (opX (n + nrmZ b))
    c.affOpKB C (marks C b) F.corr W s
  else do
    btick (n * (2 * n + 1)) (opX (c.cmag + nrmZ W))
    c.pdSortKB C F.pd W (c.p W) s

/-- `sortAllKC` with operand bounds. -/
def sortAllKB (F : Fuel) (A : Finset (Fin n)) (b : Vec n) : List (Fin n) → Vec n → KS → BC (PO n × KS)
  | [], W, s => pure (.cont W, s)
  | j :: l, W, s => do
    let C ← compKB c.G A j
    let r ← c.sortCompKB F C b W s
    bindKB r (sortAllKB F A b l)

/-- `chooseJC` with operand bounds. -/
def chooseJB (A : Finset (Fin n)) (W : Vec n) : BC (Option (Fin n)) := do
  btick (n * (2 * n + 1) + 2 * n * n + 8 * n) (opX (c.cmag + nrmZ W))
  pure (c.chooseJ A W)

/-- `insertAllC` with operand bounds. -/
def insertAllB (F : Fuel) : List (Fin n) → Finset (Fin n) → Vec n → BC (GO n)
  | [], _, b => pure (.ok b)
  | j :: l, A, b => do
    btick (n * (2 * n + 1)) (opX (n + nrmM c.G + nrmZ b))
    let r ← growLoopB c.G (insert j A) F.grow (Function.update b j 1)
      (fun m => gb c.G (Function.update b j 1) m)
    match r with
    | .ok b' => insertAllB F l (insert j A) b'
    | .indef => pure .indef
    | .oof => pure .oof

/-- `enlargeKC` with operand bounds. -/
def enlargeKB (F : Fuel) : ℕ → Finset (Fin n) → Vec n → Vec n → KS → BC (PO n × KS)
  | 0, _, _, _, s => pure (.oof, s)
  | f + 1, A, b, W, s => do
    let oj ← c.chooseJB A W
    match oj with
    | none => pure (.stop W 1, s)
    | some j => do
      btick (2 * n + 1) (opX (c.cmag + nrmZ W))
      c.fireKB W j (c.p W j) s fun W₁ s₁ => do
        btick (n * (2 * n + 1)) (opX (n + nrmM c.G + nrmZ b))
        let g ← growLoopB c.G (insert j A) F.grow (Function.update b j 1)
          (fun m => gb c.G (Function.update b j 1) m)
        match g with
        | .oof => pure (.oof, s₁)
        | .indef => pure (.reset W₁ (insert j A), s₁)
        | .ok b' => do
          let C ← compKB c.G (insert j A) j
          let r ← c.sortCompKB F C b' W₁ s₁
          bindKB r (enlargeKB F f (insert j A) b')

/-- `phaseKSC` with operand bounds. -/
def phaseKSB (F : Fuel) (W : Vec n) : BC (PO n × KS) := do
  btick (n * (2 * n + 1) + 3 * n) (opX (c.cmag + nrmZ W))
  if c.posList W = [] then pure (.stop W 1, ⟨0, 0⟩)
  else do
    let r ← c.sweepKB (c.posList W) W ⟨0, 0⟩
    bindKB r fun W₁ s₁ => do
      btick n (opX n)
      let g ← c.insertAllB F (c.posList W) ∅ 0
      match g with
      | .oof => pure (.oof, s₁)
      | .indef => pure (.reset W₁ (c.posList W).toFinset, s₁)
      | .ok b => do
        let r' ← c.sortAllKB F (c.posList W).toFinset b (c.posList W) W₁ s₁
        bindKB r' (c.enlargeKB F F.enl (c.posList W).toFinset b)

/-- `phaseKC` with operand bounds. -/
def phaseKB (F : Fuel) (W : Vec n) : BC (PO n) := do
  let r ← c.phaseKSB F W
  pure r.1

end Ctx

/-! ### The outer machinery -/

section GenericB

variable (phB : Ctx n → Vec n → BC (PO n))

/-- `callLoopGC` with operand bounds. -/
def callLoopGB (c : Ctx n) : ℕ → Vec n → BC (Ctx.CO n)
  | 0, _ => pure .oof
  | k + 1, W => do
    let r ← phB c W
    match r with
    | .cont W' => pure (.ok W' 1)
    | .stop W' ε => pure (.ok W' ε)
    | .reset W' _ => callLoopGB c k W'
    | .rej => pure .rej
    | .oof => pure .oof

/-- `stepPhGC` with operand bounds: the pair choice reads `E` and `h`; the close-pair arithmetic also reads the
pair-division quotient; the new column reads the total `W` of the call. -/
def stepPhGB (F : Fuel) (E : Mat n) (h : Vec n) : BC (SO n) := do
  btick (9 * n * n + 1) (opX (n + nrmM E + nrmZ h))
  match choosePair E h with
  | none => pure .done
  | some (x, y) =>
    if h x = h y then pure .reject
    else do
      btick (n * n + 3 * n + 10) (opX (n + nrmM E + nrmZ h + (h x / (h y - h x)).natAbs))
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then pure (closeMove E h x y)
      else do
        let r ← callLoopGB phB c F.phases 0
        match r with
        | .ok W ε => do
          btick (2 * n) (opX (n + nrmZ W + ε.natAbs))
          pure (.next (colOp y (ε • (ev y - W))))
        | .rej => pure .reject
        | .oof => pure .oof

/-- `loopPhGC` with operand bounds: the frame write reads `M`, `E`, `Mᵀ E` and `h`. -/
def loopPhGB (F : Fuel) : ℕ → Mat n → Vec n → BC (Res n)
  | 0, _, _ => pure .outOfFuel
  | f + 1, E, h => do
    let s ← stepPhGB phB F E h
    match s with
    | .done => pure (.ok E h)
    | .reject => pure .rejected
    | .next M => do
      btick (4 * n ^ 3 + 2 * n ^ 2) (opX (n + nrmM M + nrmM E + nrmM (Mᵀ * E) + nrmZ h))
      loopPhGB F f (Mᵀ * E * M) (h ᵥ* M)
    | .oof => pure .outOfFuel

/-- `descendPhGC` with operand bounds: the zero test and the sign normalization read `U` and `h₀`. -/
def descendPhGB (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : BC (Res n) := do
  btick (n + 4 * n ^ 3 + 2 * n ^ 2) (opX (n + nrmM U + nrmZ h₀))
  if (List.finRange n).any fun j => decide (h₀ j = 0) then pure .rejected
  else loopPhGB phB F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)

/-- `callLoopLGC` with operand bounds (the budget test reads the remaining budget `N`). -/
def callLoopLGB (c : Ctx n) : ℕ → ℕ → Vec n → BC (Ctx.CO n × ℕ)
  | 0, _, _ => pure (.oof, 0)
  | _ + 1, 0, _ => do btick 1 (opX 0); pure (.rej, 0)
  | k + 1, N + 1, W => do
    btick 1 (opX (N + 1))
    let r ← phB c W
    match r with
    | .cont W' => pure (.ok W' 1, 1)
    | .stop W' ε => pure (.ok W' ε, 1)
    | .reset W' _ => do
      let q ← callLoopLGB c k N W'
      pure (q.1, q.2 + 1)
    | .rej => pure (.rej, 1)
    | .oof => pure (.oof, 1)

/-- `stepPhLGC` with operand bounds. -/
def stepPhLGB (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) : BC (SO n × ℕ) := do
  btick (9 * n * n + 1) (opX (n + nrmM E + nrmZ h))
  match choosePair E h with
  | none => pure (.done, 0)
  | some (x, y) =>
    if h x = h y then pure (.reject, 0)
    else do
      btick (n * n + 3 * n + 10) (opX (n + nrmM E + nrmZ h + (h x / (h y - h x)).natAbs))
      let c : Ctx n := ⟨E, h, y⟩
      if ∀ j, c.inS j → symA E y j ≤ 0 then pure (closeMove E h x y, 0)
      else do
        let r ← callLoopLGB phB c F.phases N 0
        match r with
        | (.ok W ε, m) => do
          btick (2 * n) (opX (n + nrmZ W + ε.natAbs))
          pure (.next (colOp y (ε • (ev y - W))), m)
        | (.rej, m) => pure (.reject, m)
        | (.oof, m) => pure (.oof, m)

/-- `loopPhLGC` with operand bounds (the frame write and the subtraction `N − m`). -/
def loopPhLGB (F : Fuel) : ℕ → Mat n → Vec n → ℕ → BC (Res n × ℕ)
  | 0, _, _, _ => pure (.outOfFuel, 0)
  | f + 1, E, h, N => do
    let s ← stepPhLGB phB F E h N
    match s with
    | (.done, m) => pure (.ok E h, m)
    | (.reject, m) => pure (.rejected, m)
    | (.next M, m) => do
      btick (4 * n ^ 3 + 2 * n ^ 2 + 1) (opX (n + nrmM M + nrmM E + nrmM (Mᵀ * E) + nrmZ h + N + m))
      let q ← loopPhLGB F f (Mᵀ * E * M) (h ᵥ* M) (N - m)
      pure (q.1, m + q.2)
    | (.oof, m) => pure (.outOfFuel, m)

/-- `descendPhLRunGC` with operand bounds. -/
def descendPhLRunGB (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : BC (Res n × ℕ) := do
  btick (n + 4 * n ^ 3 + 2 * n ^ 2) (opX (n + nrmM U + nrmZ h₀))
  if (List.finRange n).any fun j => decide (h₀ j = 0) then pure (.rejected, 0)
  else loopPhLGB phB F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) N

end GenericB

/-- **`descendPhK` with bit costs.** -/
def descendPhKB (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) : BC (Res n) :=
  descendPhGB (fun c W => c.phaseKB F W) F U h₀ fuel

/-- **`descendPhKL` with bit costs.** -/
def descendPhKLB (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) : BC (Res n) := do
  let r ← descendPhLRunGB (fun c W => c.phaseKB F W) F U h₀ fuel N
  pure r.1

end QuiverMutation.SimpleDesc.Phase
