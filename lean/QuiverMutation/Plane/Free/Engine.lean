import QuiverMutation.Plane.Free.Loop
import QuiverMutation.Plane.Free.Bill
import QuiverMutation.Plane.Bit.Tables

/-! # Adjacent moves and the on-wall sweep, with projection tests

The only numerical walk length is the actual distance to the chosen slot.
In particular `block` is a charge, not an execution parameter. The extra
sign comparisons in `jump` spell out the consequences of the shorter-end
and close-edge tests needed to enter an unbounded division safely. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed DyadicDescent
variable {n : ℕ}

structure Device (n : ℕ) where
  q : Ask n
  mark : Vec n → Costed Verdict
  linear : ∃ φ, ExactHeight (raw q) φ

namespace Device
variable (e : Device n)

abbrev sg := raw e.q
abbrev verdict (v : Vec n) := (e.mark v).val

lemma ends (x d : Vec n) (hd : (e.q d).val = 1) (le : (e.q (x-d)).val ≠ -1) :
    Ends (test e.q x d) := by
  obtain ⟨φ,h⟩ := e.linear
  have pos : 0 < ev φ d := sign_eq_one_iff.mp ((h d).symm.trans hd)
  exact (test_floor h pos ((h.sub _ _).mp le)).ends

def jump (x d : Vec n) : Costed (Option Act) :=
  let p := e.q d
  let t := e.q (x-d)
  let z := e.mark d
  let charge := p.cost + t.cost + z.cost
  if h : p.val = 1 ∧ t.val ≠ -1 ∧ z.val.gap = true then
    let ans := divideC e.q x d (e.ends x d h.1 h.2.1)
    ⟨some (.jump ans.val), charge + ans.cost⟩
  else ⟨none,charge⟩

/-- Divide *only* after the timelike lower bound passed. -/
def action (x y : Vec n) (c : ℤ) : Costed (Option Act) := do
  let t ← e.q (y-c • x)
  if t = -1 then
    if c = 2 then e.jump x (y-x) else pure (some .flip)
  else pure (some .sub)

def propose (b : Basis n) (i j : Fin n) (c : ℤ) : Costed (Option (Move n)) :=
  if c < 0 then pure none else if c = 0 then pure (some ⟨i,j,.sub⟩) else do
    let p ← smallC e.q b c i j
    match p with
    | none => pure none
    | some (x,y) =>
      let m ← e.action (b.X x) (b.X y) c
      pure (m.map fun a => ⟨x,y,a⟩)

def ordinary : Act → Bool
  | .sub => true
  | _ => false

def division : Act → Bool
  | .jump _ => true
  | _ => false

/-- On positive contacts y changes and x changes just for a division. An
orthogonal exchange does not ask for a new central line. -/
def pass (c : ℤ) (m : Act) (u v x y : Verdict) (h : SignType) : Bool :=
  x.column && y.column && (ordinary m || decide (h ≠ -1)) &&
    !(decide (0 < c) && u.central && v.central && (y.central || (division m && x.central)))

def guard (b b' : Basis n) (x y : Fin n) (m : Act) (c : ℤ) : Costed Bool := do
  let u ← e.mark (b.X x)
  let v ← e.mark (b.X y)
  let u' ← e.mark (b'.X x)
  let v' ← e.mark (b'.X y)
  let h ← e.q (b.X y - (2:ℤ) • b'.X y)
  pure (pass c m u v u' v' h)

def accept (ref b b' : Basis n) (x y : Fin n) (m : Act) (c : ℤ) : Costed (Option (Bool × Basis n)) := do
  let ok ← e.guard b b' x y m c
  let chk ← tests e.q ref b b'
  pure (if ok then chk.map (fun l => (l,b')) else none)

def cross (U : Mat n) (ref b : Basis n) (i j : Fin n) : Costed (Option (Bool × Basis n)) := do
  let c := b.contact U i j
  let p ← e.propose b i j c
  match p with
  | none => pure none
  | some mv =>
    match step U b mv with
    | none => pure none
    | some b' => e.accept ref b (store b') mv.x mv.y mv.act c

def walk (block : ℕ) (U : Mat n) (ref : Basis n) (t : Fin n) (right : Bool) :
    ℕ → Basis n → Costed (Option (Bool × Basis n))
  | 0,b => pure (some (false,b))
  | k+1,b => do
    tick block
    match nbSlot (b.order.symm t) right with
    | none => pure none
    | some j =>
      let p ← e.cross U ref b t (b.order j)
      match p with
      | none => pure none
      | some (true,b') => pure (some (true,b'))
      | some (false,b') => walk block U ref t right k b'

def sweep (block : ℕ) (U : Mat n) (ref b : Basis n) (x y : Fin n) : Costed (Option (Bool × Basis n)) := do
  let p ← smallC e.q b (b.contact U x y) x y
  match p with
  | none => pure none
  | some (t,g) =>
    let a := (b.order.symm t).val
    let z := (b.order.symm g).val
    e.walk block U ref t (decide (a < z)) (Nat.dist a z) b

def go (block : ℕ) (U : Mat n) : Iter n := fun st => do
  tick block
  let p ← pickC U e.q st.ref st.cur
  match p with
  | none => pure .finish
  | some (x,y) =>
    let b ← e.sweep block U st.ref st.cur x y
    match b with
    | none => pure .reject
    | some (restart,d) => pure (.more ⟨if restart then d else st.ref,d⟩)

end Device
end QuiverMutation.Plane.Free
