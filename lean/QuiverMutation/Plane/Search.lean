import QuiverMutation.Plane.Heights
import QuiverMutation.Plane.Replay

/-!
# The exact adjacent sweep (Algorithm 6.2)

Unlike `reduceD`, this uses *recorded* heights, permits zero remainders,
and does not restart for a height that was already zero. Use a sign query
on an integral linear combination of input columns, not approximate reals.
Recomputing pairings and checking the entire box is intentional here.

`none` is rejection; bounding the number of epochs does not by itself
prove completeness or a bit cost bound. The output is rechecked for obtuseness.
-/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ}

abbrev Query (n : ℕ) := Vec n → SignType

/-- Smaller current height, breaking positive unit ties by label. -/
def shorter (sg : Query n) (b : Basis n) (c : ℤ) (i j : Fin n) : Option (Fin n × Fin n) :=
  let s := sg (b.X i - b.X j)
  if s = 0 then
    if c = 1 ∧ sg (b.X i) = 1 then some (min i j, max i j) else none
  else if s = -1 then some (i,j) else some (j,i)

/-- Divide `h(v)` by `h(d)` using the coordinate-derived quotient cap. -/
def divide (sg : Query n) (v d : Vec n) (J : ℕ) : Option ℕ :=
  let f := fun k : ℤ => decide (sg (v - k • d) ≠ -1)
  let k := Exact.floorSearch f 1 (2*J) (Nat.size (2*J))
  if 1 ≤ k ∧ k ≤ 2*J ∧ f k ∧ !f (k+1) then some k.toNat else none

def choose (sg : Query n) (b : Basis n) (c : ℤ) (i j : Fin n) (J : ℕ) : Option (Move n) := do
  if c < 0 then return ← none
  if c = 0 then return ⟨i,j,.sub⟩
  let (x,y) ← shorter sg b c i j
  if sg (b.X y - c • b.X x) = -1 then
    if c = 2 then
      let k ← divide sg (b.X x) (b.X y - b.X x) J
      return ⟨x,y,.jump k⟩
    else return ⟨x,y,.flip⟩
  else return ⟨x,y,.sub⟩

def inBox (J : ℕ) (b : Basis n) : Bool := decide (∀ i j, |b.X i j| ≤ (J:ℤ))

/-- All heights are nonnegative and weakly decreasing. Frozen columns do not change. -/
def good (sg : Query n) (b b' : Basis n) : Bool :=
  (List.finRange n).all fun i =>
    decide (sg (b'.X i) ≠ -1 ∧ sg (b.X i - b'.X i) ≠ -1 ∧
      (sg (b.X i) = 0 → b.X i = b'.X i))

def lost (sg : Query n) (ref b : Basis n) : Bool :=
  (List.finRange n).any fun i =>
    decide (sg (ref.X i) = 1 ∧ sg (ref.X i - (2:ℤ) • b.X i) ≠ -1)

/-- The fixed priority key is lexicographic in (reference height, label). -/
def prior (sg : Query n) (ref : Basis n) (i j : Fin n) : Bool :=
  let s := sg (ref.X i - ref.X j)
  decide (s = -1 ∨ (s = 0 ∧ i < j))

def eligible (U : Mat n) (sg : Query n) (ref b : Basis n) (j : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => prior sg ref i j && decide (0 < b.contact U i j)

/-- Choose the first eligible goal; among its partners take the nearest, then least label. -/
def select (U : Mat n) (sg : Query n) (ref b : Basis n) : Option (Fin n × Fin n) := do
  let candidates := (List.finRange n).filter fun j => !(eligible U sg ref b j).isEmpty
  let j ← candidates.find? fun j => candidates.all fun k => !(prior sg ref k j)
  let pos := fun i => (b.order.symm i).val
  let i ← (eligible U sg ref b j).argmin fun i => toLex (Nat.dist (pos i) (pos j), i)
  return (i,j)

/-- `true` means immediate restart. `t` is the traveller label; it is not
necessarily the shorter label at a crossing that causes a restart. -/
def walk (U : Mat n) (sg : Query n) (J : ℕ) (ref : Basis n) (t : Fin n) (right : Bool) :
    ℕ → Basis n → Option (Bool × Basis n)
  | 0, b => some (false,b)
  | k+1, b => do
    let q ← nbSlot (b.order.symm t) right
    let z := b.order q
    let m ← choose sg b (b.contact U t z) t z J
    let b' ← step U b m
    if !(inBox J b' && good sg b b') then return ← none
    if lost sg ref b' then return (true,b')
    walk U sg J ref t right k b'

def sweep (U : Mat n) (sg : Query n) (J : ℕ) (ref b : Basis n) (x y : Fin n) :
    Option (Bool × Basis n) := do
  let (t,g) ← shorter sg b (b.contact U x y) x y
  let a := (b.order.symm t).val
  let d := (b.order.symm g).val
  walk U sg J ref t (decide (a < d)) (Nat.dist a d) b

inductive Result (n : ℕ) where
  | done (b : Basis n)
  | restart (b : Basis n)

/-- One epoch. Last slot permits a stop or restart, not another completed sweep. -/
def epoch (U : Mat n) (sg : Query n) (J : ℕ) (ref : Basis n) :
    ℕ → Basis n → Option (Result n)
  | 0, _ => none
  | k+1, b =>
    match select U sg ref b with
    | none => some (.done b)
    | some (x,y) => do
      let (reset,b') ← sweep U sg J ref b x y
      if reset then return .restart b'
      epoch U sg J ref k b'

/-- Record current heights anew on restart. -/
def run (U : Mat n) (sg : Query n) (J : ℕ) : ℕ → Basis n → Option (Basis n)
  | 0, _ => none
  | k+1, b =>
    match epoch U sg J b (n*(n-1)/2+1) b with
    | none => none
    | some (.done b') => some b'
    | some (.restart b') => run U sg J k b'

/-- `levels` is the count of dyadic intervals, not a rounding precision. -/
def reduce (U : Mat n) (sg : Query n) (J levels : ℕ) : Option (Mat n) := do
  let b := orient fun i => decide (sg (simple i) = -1)
  let out ← run U sg J (1+n*(levels+1)) b
  if ∀ i j, i ≠ j → out.contact U i j ≤ 0 then return gramM U out.slots
  else none

end QuiverMutation.Plane
