import QuiverMutation.Spectral

/-!
# The dyadic descent `_Frame(U, weights, error).reduce()`: computable definitions and statements

`docs/dyadic-descent/DESCENT-PROOF.md` §1 (specification) and §7 (interface). A faithful transcription of
`_Frame` in `docs/dyadic-descent/src-zip/mutation_acyclic_dyadic.py`:

* `FState`: slot order (`order a` = label in slot `a`), heights `h`, error bounds `e`, contacts `G`
  (labels are permanent, only slots move);
* `shorterD` (`shorter`), `crossCore`/`crossD` (`cross`, with the division at `c = 2, b < 2a` and the bit-loss flag),
  `sweepD` (`sweep`), `nextPairD` (`next_pair`), `reduceLoop` (`reduce`, with explicit fuel and the
  repeated-completed-pair guard cleared on bit loss), `initD` (`__init__`), `outV` (the returned matrix);
* `reduceD U w err : Outcome n` — `ok V`, `more` (`_MorePrecision`) or `obstruct` (`_Obstruction`).

The fuel `fuelD w = (1 + Σᵢ bitlength wᵢ)(n(n-1)/2 + 1) + 1` never runs out (`TerminatesStmt`).

Statements (proved in the other files of this directory, collected in `CheckAxioms.lean`):
* `SoundStmt` (every input with `U` upper unitriangular): an `ok V` result is upper unitriangular,
  obtuse, and `Lᵀ V L = U` for an integral `L` whose columns are real roots of `V + Vᵀ`;
* `CompleteStmt` (chamber setting `Chamber U φ`, integer weights within `err` of the real heights `φ`):
  never `obstruct`; never `more` when `err = 0`; every `ok V` has a connected quiver `Vᵀ - V`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix

variable {n : ℕ}

/-- The outcome of `_Frame(U, w, err).reduce()`. -/
inductive Outcome (n : ℕ) where
  /-- `reduce()` returned the matrix `V`. -/
  | ok (V : Mat n)
  /-- `_MorePrecision` was raised. -/
  | more
  /-- `_Obstruction` was raised. -/
  | obstruct

/-- The two exceptions. -/
inductive Exc where
  | more
  | obstruct
  deriving DecidableEq

/-- Python's `int.bit_length` (of the absolute value). -/
def bitLen (m : ℤ) : ℕ := Nat.size m.natAbs

/-- The state of a `_Frame`. Slot `a` holds the label `order a`. -/
structure FState (n : ℕ) where
  order : Equiv.Perm (Fin n)
  h : Fin n → ℤ
  e : Fin n → ℤ
  G : Fin n → Fin n → ℤ

/-- The sign used to orient `e_i` (`1 if x > 0 else -1`). -/
def sgnW (x : ℤ) : ℤ := if 0 < x then 1 else -1

/-- `__init__`. `min(h, default=1) <= error` raises `MorePrecision`. -/
def initD (U : Mat n) (w : Fin n → ℤ) (err : ℕ) : Except Exc (FState n) :=
  if (if n = 0 then (1 : ℤ) ≤ err else ∃ i, |w i| ≤ (err : ℤ)) then .error .more
  else .ok { order := 1, h := fun i => |w i|, e := fun _ => (err : ℤ),
             G := fun i j => sgnW (w i) * sgnW (w j) * (U i j + U j i) }

/-- `shorter(i, j)`: the shorter and the taller label of a pair, with the gap checks. -/
def shorterD (st : FState n) (i j : Fin n) : Except Exc (Fin n × Fin n) :=
  let x := if st.h j < st.h i then j else i
  let y := if st.h j < st.h i then i else j
  let a := st.h x
  let b := st.h y
  let e := st.e x
  let f := st.e y
  let c := st.G x y
  if b - a ≤ e + f then
    if e ≠ 0 ∧ (∀ z, st.G x z = st.G y z) then .error .obstruct else .error .more
  else if a * a + b * b ≤ c * a * b then
    if (a + e) ^ 2 + (b + f) ^ 2 ≤ c * (a - e) * (b - f) then .error .obstruct else .error .more
  else .ok (x, y)

/-- The coefficients `(p, q, r, s, contact)` of `cross` for heights `a < b` and contact `c`: new
`x = p x + q y`, new `y = r x + s y`. -/
def crossCoeffs (a b c : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  if c = 2 ∧ b < 2 * a then
    let k := a / (b - a)
    (k + 1, -k, -k - 2, k + 1, -2)
  else
    let η : ℤ := if b > c * a then 1 else -1
    (1, 0, -η * c, η, -η * c)

/-- The contact update of `cross` (diagonal untouched). -/
def crossG (G : Fin n → Fin n → ℤ) (x y : Fin n) (p q r s contact : ℤ) : Fin n → Fin n → ℤ :=
  fun u v =>
    if u = v then G u v
    else if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then contact
    else if u = x then p * G x v + q * G y v
    else if u = y then r * G x v + s * G y v
    else if v = x then p * G x u + q * G y u
    else if v = y then r * G x u + s * G y u
    else G u v

/-- The update of `cross` for the shorter label `x` and the taller label `y`. -/
def crossCore (st : FState n) (x y : Fin n) : Except Exc (Bool × FState n) :=
  match crossCoeffs (st.h x) (st.h y) (st.G x y) with
  | (p, q, r, s, contact) =>
    let a := st.h x
    let b := st.h y
    let ex := |p| * st.e x + |q| * st.e y
    let ey := |r| * st.e x + |s| * st.e y
    let hx := p * a + q * b
    let hy := r * a + s * b
    if hx ≤ ex ∨ hy ≤ ey then .error .more
    else .ok (decide (bitLen hx < bitLen a ∨ bitLen hy < bitLen b),
      { order := st.order,
        h := Function.update (Function.update st.h x hx) y hy,
        e := Function.update (Function.update st.e x ex) y ey,
        G := crossG st.G x y p q r s contact })

/-- `cross(i, j)`: returns the bit-loss flag and the new state. -/
def crossD (st : FState n) (i j : Fin n) : Except Exc (Bool × FState n) :=
  match shorterD st i j with
  | .error ex => .error ex
  | .ok (x, y) => crossCore st x y

/-- The neighbouring slot in direction `right`. -/
def nbSlot (pos : Fin n) (right : Bool) : Option (Fin n) :=
  if right then (if h : pos.val + 1 < n then some ⟨pos.val + 1, h⟩ else none)
  else (if h : 0 < pos.val then some ⟨pos.val - 1, by omega⟩ else none)

/-- The loop of `sweep`: the traveller `t` takes `k` more steps in direction `right`. -/
def sweepLoop (t : Fin n) (right : Bool) : ℕ → FState n → Except Exc (Bool × FState n)
  | 0, st => .ok (false, st)
  | k + 1, st =>
    match nbSlot (st.order.symm t) right with
    | none => .ok (false, st)
    | some q =>
      let z := st.order q
      let c := st.G t z
      if c < 0 then .error .obstruct
      else
        let st1 : FState n :=
          { st with order := (Equiv.swap (st.order.symm t) q).trans st.order }
        if 0 < c then
          match crossD st1 t z with
          | .error ex => .error ex
          | .ok (true, st2) => .ok (true, st2)
          | .ok (false, st2) => sweepLoop t right k st2
        else sweepLoop t right k st1

/-- `sweep(x, y)`: walk the shorter endpoint through the other; `true` iff a bit was lost. -/
def sweepD (st : FState n) (x y : Fin n) : Except Exc (Bool × FState n) :=
  match shorterD st x y with
  | .error ex => .error ex
  | .ok (t, g) =>
    let pos := st.order.symm t
    let goal := st.order.symm g
    let right := decide (pos < goal)
    sweepLoop t right (if right then goal.val - pos.val else pos.val - goal.val) st

/-- The priority `(bitlength h, label)`, encoded as a natural number. -/
def prio (st : FState n) (l : Fin n) : ℕ := bitLen (st.h l) * n + l.val

/-- `|pos x - pos y|`. -/
def slotDist (st : FState n) (x y : Fin n) : ℕ :=
  Int.natAbs ((st.order.symm x).val - (st.order.symm y).val : ℤ)

/-- The positive partners of lower priority of `y`. -/
def partners (st : FState n) (y : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun x => decide (prio st x < prio st y ∧ 0 < st.G x y)

/-- `next_pair()`: the least-priority label `y` with a positive partner of lower priority, and its nearest
such partner (ties: lowest priority). -/
def nextPairD (st : FState n) : Option (Fin n × Fin n) :=
  match ((List.finRange n).filter fun y => !(partners st y).isEmpty).argmin (prio st) with
  | none => none
  | some y =>
    match (partners st y).argmin (fun x => toLex (slotDist st x y, prio st x)) with
    | none => none
    | some x => some (x, y)

/-- The loop of `reduce()`, with explicit fuel (`none` = out of fuel). -/
def reduceLoop : ℕ → FState n → List (Fin n × Fin n) → Option (Except Exc (FState n))
  | 0, _, _ => none
  | fuel + 1, st, comp =>
    match nextPairD st with
    | none => some (.ok st)
    | some (x, y) =>
      match sweepD st x y with
      | .error ex => some (.error ex)
      | .ok (true, st') => reduceLoop fuel st' []
      | .ok (false, st') =>
        if (x, y) ∈ comp then some (.error .obstruct) else reduceLoop fuel st' ((x, y) :: comp)

/-- The returned matrix: the strict upper triangle of `G` in slot order, `1` on the diagonal. -/
def outV (st : FState n) : Mat n := fun a b =>
  if a < b then st.G (st.order a) (st.order b) else if a = b then 1 else 0

/-- The fuel: `(1 + Σᵢ bitlength wᵢ)(n(n-1)/2 + 1) + 1` iterations of the loop of `reduce()`. -/
def fuelD (w : Fin n → ℤ) : ℕ := (1 + ∑ i, bitLen (w i)) * (n * (n - 1) / 2 + 1) + 1

/-- **`_Frame(U, w, err).reduce()`**. -/
def reduceD (U : Mat n) (w : Fin n → ℤ) (err : ℕ) : Outcome n :=
  match initD U w err with
  | .error .more => .more
  | .error .obstruct => .obstruct
  | .ok st =>
    match reduceLoop (fuelD w) st [] with
    | some (.ok st') => .ok (outV st')
    | some (.error .more) => .more
    | some (.error .obstruct) => .obstruct
    | none => .obstruct

/-! ### Statements -/

/-- **Termination** (every input): the fuel `fuelD w` never runs out. -/
def TerminatesStmt : Prop :=
  ∀ {n : ℕ} (U : Mat n) (w : Fin n → ℤ) (err : ℕ) (st : FState n),
    initD U w err = .ok st → reduceLoop (fuelD w) st [] ≠ none

/-- **Soundness** (every input with `U` upper unitriangular, any weights and error). -/
def SoundStmt : Prop :=
  ∀ {n : ℕ} (U : Mat n) (w : Fin n → ℤ) (err : ℕ) (V : Mat n), IsUnitri U → reduceD U w err = .ok V →
    IsUnitri V ∧ (∀ i j, i < j → V i j ≤ 0) ∧
      ∃ L : Mat n, Lᵀ * V * L = U ∧ ∀ k, IsRealRoot (V + Vᵀ) (L *ᵥ simple k)

/-- **The chamber setting** (`DESCENT-PROOF.md` §5.1): the input basis is a frame of real roots of a
connected acyclic `Q0`, and the real covector `φ` is positive on the simple roots `L0⁻¹ e_v`. -/
structure Chamber (U : Mat n) (φ : Fin n → ℝ) where
  Q0 : Mat n
  skew : IsSkew Q0
  up : UpperLabelled Q0
  conn : IsConnected Q0
  L0 : Mat n
  gram : L0ᵀ * companion Q0 * L0 = U
  roots : ∀ k, IsRealRoot (cartan Q0) (L0 *ᵥ simple k)
  pos : ∀ v, 0 < ev φ (L0⁻¹ *ᵥ simple v)

/-- **Completeness** in the chamber setting, at any error `err`. For `err ≠ 0` the heights `φ` must vanish on
the radical of `U + Uᵀ` (the equal-rows `Obstruction` of `shorter`; `DESCENT-PROOF.md` §6 (G2)). -/
def CompleteStmt : Prop :=
  ∀ {n : ℕ} (U : Mat n) (φ : Fin n → ℝ) (w : Fin n → ℤ) (err : ℕ), IsUnitri U → Chamber U φ →
    (∀ k, |(w k : ℝ) - φ k| ≤ err) →
    (err ≠ 0 → ∀ x : Vec n, (U + Uᵀ) *ᵥ x = 0 → ev φ x = 0) →
    reduceD U w err ≠ .obstruct ∧ (err = 0 → reduceD U w err ≠ .more) ∧
      ∀ V, reduceD U w err = .ok V → IsConnected (Vᵀ - V)

end QuiverMutation.DyadicDescent
