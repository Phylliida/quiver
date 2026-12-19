import QuiverMutation.Paper.Descent.Thm58
import QuiverMutation.LinAlg.Cost
import QuiverMutation.MatArr

/-!
# Theorem 8.3, step 6: Algorithm 5.2 with bit costs

Paper: "Recognizing mutation-acyclic quivers in polynomial time" (draft 4), proof of Theorem 8.3, paragraph
*Step 6*: "We keep the current vectors and the matrix of contacts. A crossing replaces at most two vectors and at
most two rows and columns of the contact matrix by combinations of old entries with coefficients of `O(Z)` bits".

`descentG mb cap U w` runs Algorithm 5.2 (`alg:descent`, formalized as the relation `Step` of
`Paper/Descent/Defs.lean`) on a state `TSt n` holding the labelled basis (`DState`: slots and vectors), the
heights `h_ℓ = w v_ℓ` and the matrix of contacts `C ℓ ℓ' = (v_ℓ, v_ℓ')_U`. The inputs `U`, `w` are used only to
set up the initial state; afterwards heights and contacts are *updated* by the crossings, never recomputed.

* `descentC U w` (output `W`), `descentVC U w` (output `W` and `V = WᵀUW`, read off the contact matrix),
  `descentCapC U w K` (the variant of Remark 8.4 that abandons the run as soon as a vector entry or a contact
  exceeds `K` in absolute value). `descentCB`, `descentCapCB` take the multiplication bill as a parameter.
* Recursion: the run has no counter; `loopC` takes as fuel `Ω + 1` rounds (`Omega w`, Theorem 5.8) and `sweepC`
  takes `n` calls of a move per sweep. This fuel is a device for structural recursion only:
  `Paper/TimeD/Val.lean` proves (from `thm_5_8`) that it is never exhausted.

## Charging rules (the cost model of Theorem 8.3: schoolbook arithmetic, bit operations)

The cost is the `cost` field of the `Costed` monad (`DecideCost.lean`); `bits a = (Int.natAbs a).size`.
* multiplication `a · b` and floor division `⌊a / b⌋` of integers: `mb (bits a + 1) (bits b + 1)`, where `mb` is
  the multiplication bill; Theorem 8.3 uses `mulBill a b = a · b` (schoolbook). Every multiplication and division
  of the descent is charged through `mb` (`mulT`, `divT`), and its first operand is always the small one
  (a height, a coefficient `k`, `k+1`, `k+2`, `c ≤ h̄`, or a sign);
* addition, subtraction (`LinAlg.addC`, `LinAlg.subC`) and comparison (`ltT`, `eqT`) of `a, b`:
  `bits a + bits b + 1`; comparing `|a|` with a cap `K`: `bits a + size K + 1`;
* bit lengths: computing `bl(h)` costs `bits h + 1`; the bit-loss test of a move compares `bl(h'_ℓ)` with `bl(h_ℓ)`
  for every label: `2 (bits h_ℓ + bits h'_ℓ + 1)` each (`lossC`);
* step 2 (choosing the pair, `chooseC`): for each ordered pair `(x, y)` of labels, the sign test of `c(x, y)`,
  the priorities `(bl(h_x), x)`, `(bl(h_y), y)` and their comparison, and the slot distance (numbers of at most
  `bits h + size n` bits); three passes: `chooseBill = 3 Σ_{x,y} (bits c(x,y) + bits h_x + bits h_y + 2 size n + 3)`;
* a move: `4 (size n + 1)` for the slot bookkeeping (the slot of the traveller, the neighbouring slot, the
  interchange of two slots);
* moving data (reading an entry, building a vector, a matrix, an array, the output matrix) is free.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits addC subC)
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}

/-! ### The multiplication bill and the costed operations -/

/-- **The multiplication bill** (schoolbook): multiplying (or dividing) an `a`-bit by a `b`-bit integer costs
`a · b` bit operations. -/
def mulBill (a b : ℕ) : ℕ := a * b

/-- Costed multiplication, charged by the bill `mb`. -/
def mulT (mb : ℕ → ℕ → ℕ) (a b : ℤ) : Costed ℤ := ⟨a * b, mb (bits a + 1) (bits b + 1)⟩

/-- Costed floor division, charged by the bill `mb`. -/
def divT (mb : ℕ → ℕ → ℕ) (a b : ℤ) : Costed ℤ := ⟨a / b, mb (bits a + 1) (bits b + 1)⟩

/-- Costed comparison `a < b`. -/
def ltT (a b : ℤ) : Costed Bool := ⟨decide (a < b), bits a + bits b + 1⟩

/-- Costed equality test `a = b`. -/
def eqT (a b : ℤ) : Costed Bool := ⟨decide (a = b), bits a + bits b + 1⟩

/-- `α x - β y`: two multiplications and a subtraction. -/
def combT (mb : ℕ → ℕ → ℕ) (α β x y : ℤ) : Costed ℤ := do
  let p ← mulT mb α x
  let q ← mulT mb β y
  subC p q

/-- A family of `n × n` integers, entries computed independently (costs add up). -/
def famC (f : Fin n → Fin n → Costed ℤ) : Costed (Fin n → Fin n → ℤ) :=
  ⟨fun i j => (f i j).val, ∑ i, ∑ j, (f i j).cost⟩

/-- A vector, entries computed independently. -/
def vecT (f : Fin n → Costed ℤ) : Costed (Fin n → ℤ) := ⟨fun i => (f i).val, ∑ i, (f i).cost⟩

/-! ### Updates of a crossing -/

/-- The changes made by a crossing: `upd i = some (α, β, p, q)` replaces the item of label `i` (its vector, its
height, its row or its column of contacts) by `α x_p - β x_q`; `upd i = none` keeps it. -/
abbrev Upd (n : ℕ) := Fin n → Option (ℤ × ℤ × Fin n × Fin n)

/-- The update applied to the rows of a family (vectors as rows, or the contact matrix). -/
def rowUpd (upd : Upd n) (M : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ := fun i j =>
  match upd i with
  | none => M i j
  | some (α, β, p, q) => α * M p j - β * M q j

/-- The update applied to the columns. -/
def colUpd (upd : Upd n) (M : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ := fun i j =>
  match upd j with
  | none => M i j
  | some (α, β, p, q) => α * M i p - β * M i q

/-- The update applied to a row of numbers (the heights). -/
def vecUpd (upd : Upd n) (x : Fin n → ℤ) : Fin n → ℤ := fun i =>
  match upd i with
  | none => x i
  | some (α, β, p, q) => α * x p - β * x q

/-- Costed `rowUpd`: only the changed rows are computed. -/
def rowUpdC (mb : ℕ → ℕ → ℕ) (upd : Upd n) (M : Fin n → Fin n → ℤ) : Costed (Fin n → Fin n → ℤ) :=
  famC fun i j =>
    match upd i with
    | none => pure (M i j)
    | some (α, β, p, q) => combT mb α β (M p j) (M q j)

/-- Costed `colUpd`: only the changed columns are computed. -/
def colUpdC (mb : ℕ → ℕ → ℕ) (upd : Upd n) (M : Fin n → Fin n → ℤ) : Costed (Fin n → Fin n → ℤ) :=
  famC fun i j =>
    match upd j with
    | none => pure (M i j)
    | some (α, β, p, q) => combT mb α β (M i p) (M i q)

/-- Costed `vecUpd`. -/
def vecUpdC (mb : ℕ → ℕ → ℕ) (upd : Upd n) (x : Fin n → ℤ) : Costed (Fin n → ℤ) :=
  vecT fun i =>
    match upd i with
    | none => pure (x i)
    | some (α, β, p, q) => combT mb α β (x p) (x q)

/-- A division (Definition 5.1) of `u` and `v` with `k = ⌊a/(b-a)⌋`, `k₁ = k + 1`, `k₂ = k + 2`:
`v_u ← k₁ v_u - k v_v`, `v_v ← k₁ v_v - k₂ v_u`. -/
def divUpd (u v : Fin n) (k k₁ k₂ : ℤ) : Upd n := fun i =>
  if i = v then some (k₁, k₂, v, u) else if i = u then some (k₁, k, u, v) else none

/-- A reflection (Definition 5.1) `v_v ← η (v_v - c v_u)`: `v_v - c v_u` if `η = 1` (`pos`), else `c v_u - v_v`. -/
def reflUpd (u v : Fin n) (c : ℤ) (pos : Bool) : Upd n := fun i =>
  if i = v then (if pos then some (1, c, v, u) else some (c, 1, u, v)) else none

/-! ### The state -/

/-- The state kept by the costed descent: the labelled basis, the heights and the contact matrix. -/
structure TSt (n : ℕ) where
  st : DState n
  h : Fin n → ℤ
  C : Fin n → Fin n → ℤ

/-- The state of the run whose basis is `st`: heights `ht w st`, contacts `con U st`. -/
def liftT (U : Mat n) (w : Vec n) (st : DState n) : TSt n := ⟨st, st.ht w, st.con U⟩

/-! ### Definition 5.1: the crossing -/

/-- The test of Definition 5.1, costed: `a < b` and (5.1) `a² + b² > c a b` (computed as `b (a c)`). -/
def gapC (mb : ℕ → ℕ → ℕ) (a b c : ℤ) : Costed Bool := do
  let t₁ ← ltT a b
  let ac ← mulT mb a c
  let acb ← mulT mb b ac
  let a2 ← mulT mb a a
  let b2 ← mulT mb b b
  let s ← addC a2 b2
  let t₂ ← ltT acb s
  pure (t₁ && t₂)

/-- Division (`c = 2` and `b < 2a`, then `k = ⌊a/(b-a)⌋`, `k + 1`, `k + 2`) or reflection (the sign `η` from
`a c < b`), costed. -/
def updC (mb : ℕ → ℕ → ℕ) (a b c : ℤ) (u v : Fin n) : Costed (Upd n) := do
  let d₁ ← eqT c 2
  let a₂ ← addC a a
  let d₂ ← ltT b a₂
  if d₁ && d₂ then
    let d ← subC b a
    let k ← divT mb a d
    let k₁ ← addC k 1
    let k₂ ← addC k 2
    pure (divUpd u v k k₁ k₂)
  else
    let ac ← mulT mb a c
    let e ← ltT ac b
    pure (reflUpd u v c e)

/-- The crossing of the labels `p, q` with `u` the one of smaller height and `v` the other one. Order of the work:
the test (5.1); division or reflection; the new heights and their signs; only then the new vectors and the new
contacts (rows, then columns). `none`: the crossing fails. -/
def crossUVC (mb : ℕ → ℕ → ℕ) (T : TSt n) (p q u v : Fin n) : Costed (Option (TSt n)) := do
  let ok ← gapC mb (T.h u) (T.h v) (T.C u v)
  if ok then
    let upd ← updC mb (T.h u) (T.h v) (T.C u v) u v
    let h' ← vecUpdC mb upd T.h
    let pu ← ltT 0 (h' u)
    let pv ← ltT 0 (h' v)
    if pu && pv then
      let V' ← rowUpdC mb upd T.st.v
      let R ← rowUpdC mb upd T.C
      let C' ← colUpdC mb upd R
      pure (some ⟨⟨(T.st.swapSlots p q).slot, arrMat (matArr V')⟩, arrVec (vecArr h'), arrMat (matArr C')⟩)
    else pure none
  else pure none

/-- **Definition 5.1** (`def:crossing`), costed, on the kept state: the labels `p, q` are in neighbouring slots
with positive contact; `u` is the one of smaller height (`p` on a tie). -/
def crossC (mb : ℕ → ℕ → ℕ) (T : TSt n) (p q : Fin n) : Costed (Option (TSt n)) := do
  let sw ← ltT (T.h q) (T.h p)
  if sw then crossUVC mb T p q q p else crossUVC mb T p q p q

/-! ### The cap of Remark 8.4 -/

/-- The cap test after a crossing of `p, q` (only their vectors and their rows and columns of contacts change):
every such entry is at most `K` in absolute value. No test without a cap. -/
def capChkC (cap : Option ℕ) (T : TSt n) (p q : Fin n) : Costed Bool :=
  match cap with
  | none => pure true
  | some K =>
    ⟨decide (∀ i, |T.st.v p i| ≤ K ∧ |T.st.v q i| ≤ K ∧ |T.C p i| ≤ K ∧ |T.C q i| ≤ K ∧
        |T.C i p| ≤ K ∧ |T.C i q| ≤ K),
      ∑ i, (bits (T.st.v p i) + bits (T.st.v q i) + bits (T.C p i) + bits (T.C q i) + bits (T.C i p) +
        bits (T.C i q) + 6 * (Nat.size K + 1))⟩

/-- The cap test of the initial state: every entry. -/
def capAllC (cap : Option ℕ) (T : TSt n) : Costed Bool :=
  match cap with
  | none => pure true
  | some K =>
    ⟨decide ((∀ ℓ i, |T.st.v ℓ i| ≤ K) ∧ ∀ ℓ ℓ', |T.C ℓ ℓ'| ≤ K),
      ∑ ℓ, ∑ i, (bits (T.st.v ℓ i) + bits (T.C ℓ i) + 2 * (Nat.size K + 1))⟩

/-! ### One move -/

/-- The bit-loss test: does some height lose a binary digit? -/
def lossC (h h' : Fin n → ℤ) : Costed Bool :=
  ⟨decide (∃ ℓ, bitLen (h' ℓ) < bitLen (h ℓ)), ∑ ℓ, 2 * (bits (h ℓ) + bits (h' ℓ) + 1)⟩

/-- The result of one costed move. -/
inductive MResC (n : ℕ) where
  | arrive
  | fail
  /-- the cap of Remark 8.4 was exceeded -/
  | abandon
  | next (T : TSt n)
  | stop (T : TSt n)

/-- **One move** of the traveller `t` towards the slot `g` (step 3 of Algorithm 5.2): pass the label `z` in the
next slot; fail if `c(t, z) < 0`, interchange if `c(t, z) = 0`, cross if `c(t, z) > 0`; a crossing that decreases
a bit length interrupts the sweep. -/
def moveC (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (t g : Fin n) (T : TSt n) : Costed (MResC n) := do
  tick (4 * (Nat.size n + 1))
  if T.st.pos t = g then pure .arrive else
    let z := T.st.slot (nbSlot (T.st.pos t) g)
    let neg ← ltT (T.C t z) 0
    if neg then pure .fail else
      let zero ← eqT (T.C t z) 0
      if zero then pure (.next ⟨T.st.swapSlots t z, T.h, T.C⟩) else
        let r ← crossC mb T t z
        match r with
        | none => pure .fail
        | some T' => do
          let ok ← capChkC cap T' t z
          if ok then
            let loss ← lossC T.h T'.h
            if loss then pure (.stop T') else pure (.next T')
          else pure .abandon

/-- **Step 3, a sweep** of the traveller `t` to the goal slot `g`, with fuel `f` (moves). `some T`: return to
step 2 (completed or interrupted sweep); `none`: the procedure fails (or is abandoned). -/
def sweepC (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (t g : Fin n) : ℕ → TSt n → Costed (Option (TSt n))
  | 0, _ => pure none
  | f + 1, T => do
    let r ← moveC mb cap t g T
    match r with
    | .arrive => pure (some T)
    | .next T' => sweepC mb cap t g f T'
    | .stop T' => pure (some T')
    | .fail => pure none
    | .abandon => pure none

/-! ### Step 2 -/

/-- The priority of a label as a number: `bl(h_ℓ) · n + ℓ` (lexicographic in `(bl(h_ℓ), ℓ)`). -/
def prioK (h : Fin n → ℤ) (ℓ : Fin n) : ℕ := bitLen (h ℓ) * n + ℓ.val

/-- `x` is a partner of `y`. -/
def partnerB (h : Fin n → ℤ) (C : Fin n → Fin n → ℤ) (x y : Fin n) : Bool :=
  decide (prioK h x < prioK h y ∧ 0 < C x y)

/-- **Step 2**: `y` is the label of lowest priority that has a partner, `x` the partner of `y` nearest to it
(on a tie, the one of lower priority). -/
def pickPair (st : DState n) (h : Fin n → ℤ) (C : Fin n → Fin n → ℤ) : Option (Fin n × Fin n) :=
  match ((List.finRange n).filter fun y => (List.finRange n).any fun x => partnerB h C x y).argmin
      (prioK h) with
  | none => none
  | some y =>
    match ((List.finRange n).filter fun x => partnerB h C x y).argmin (fun x => st.dist x y) with
    | none => none
    | some x₀ =>
      match ((List.finRange n).filter fun x => partnerB h C x y && st.dist x y == st.dist x₀ y).argmin
          (prioK h) with
      | none => none
      | some x => some (x, y)

/-- The bill of step 2 (see the charging rules). -/
def chooseBill (h : Fin n → ℤ) (C : Fin n → Fin n → ℤ) : ℕ :=
  3 * ∑ x, ∑ y, (bits (C x y) + bits (h x) + bits (h y) + 2 * Nat.size n + 3)

/-- Step 2, costed. -/
def chooseC (T : TSt n) : Costed (Option (Fin n × Fin n)) := do
  tick (chooseBill T.h T.C)
  pure (pickPair T.st T.h T.C)

/-! ### Algorithm 5.2 -/

/-- Steps 2–4 of Algorithm 5.2 with fuel `f` (rounds). `some T`: stopped in step 2 at `T`; `none`: failed (or
abandoned). -/
def loopC (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) : ℕ → TSt n → Costed (Option (TSt n))
  | 0, _ => pure none
  | f + 1, T => do
    let ch ← chooseC T
    match ch with
    | none => pure (some T)
    | some (x, y) => do
      let e ← eqT (T.h x) (T.h y)
      if e then pure none else
        let sw ← ltT (T.h y) (T.h x)
        let r ← sweepC mb cap (if sw then y else x) (T.st.pos (if sw then x else y)) n T
        match r with
        | none => pure none
        | some T' => loopC mb cap f T'

/-- **Step 1**: `v_ℓ = sgn(w_ℓ) e_ℓ` in slot `ℓ`, heights `|w_ℓ|`, contacts `sgn(w_i) sgn(w_j) (U_ij + U_ji)`. -/
def initC (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (U : Mat n) (w : Vec n) : Costed (Option (TSt n)) := do
  tick (∑ ℓ, 2 * (bits (w ℓ) + 1))
  let C ← famC fun i j => do
    let g ← addC (U i j) (U j i)
    let e ← mulT mb (Int.sign (w i)) (Int.sign (w j))
    mulT mb e g
  let T : TSt n := ⟨initState w, fun ℓ => |w ℓ|, arrMat (matArr C)⟩
  let ok ← capAllC cap T
  if ok then pure (some T) else pure none

/-- **Algorithm 5.2** with costs, on the kept state; the fuel `Ω + 1` is never exhausted (`Val.lean`). -/
def descentG (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (U : Mat n) (w : Vec n) : Costed (Option (TSt n)) := do
  let r ← initC mb cap U w
  match r with
  | none => pure none
  | some T => loopC mb cap (Omega w + 1) T

/-- `V = WᵀUW` read off the contact matrix of the final state: `V_ab = c(slot a, slot b)` for `a < b`, `1` on the
diagonal, `0` below (Proposition 2.3: the matrix of `χ_U` in the current basis is upper unitriangular). -/
def vOfT (T : TSt n) : Mat n :=
  Matrix.of fun a b => if a < b then T.C (T.st.slot a) (T.st.slot b) else if a = b then 1 else 0

/-- Algorithm 5.2 with costs and multiplication bill `mb`; output `W` (`none`: fails). -/
def descentCB (mb : ℕ → ℕ → ℕ) (U : Mat n) (w : Vec n) : Costed (Option (Mat n)) := do
  let r ← descentG mb none U w
  pure (r.map fun T => outW T.st)

/-- **Algorithm 5.2 with bit costs** (schoolbook): output `W`, or `none` if the procedure fails. -/
def descentC (U : Mat n) (w : Vec n) : Costed (Option (Mat n)) := descentCB mulBill U w

/-- Algorithm 5.2 with bit costs, returning `W` and `V = WᵀUW` (read off the contacts, at no cost). -/
def descentVC (U : Mat n) (w : Vec n) : Costed (Option (Mat n × Mat n)) := do
  let r ← descentG mulBill none U w
  pure (r.map fun T => (outW T.st, vOfT T))

/-- The abandoning variant of Remark 8.4 with multiplication bill `mb`: Algorithm 5.2, but stop with `none` as
soon as some vector entry or contact exceeds `K` in absolute value. -/
def descentCapCB (mb : ℕ → ℕ → ℕ) (U : Mat n) (w : Vec n) (K : ℕ) : Costed (Option (Mat n)) := do
  let r ← descentG mb (some K) U w
  pure (r.map fun T => outW T.st)

/-- **The abandoning variant of Remark 8.4** (schoolbook bill). -/
def descentCapC (U : Mat n) (w : Vec n) (K : ℕ) : Costed (Option (Mat n)) := descentCapCB mulBill U w K

end QuiverMutation.Paper
