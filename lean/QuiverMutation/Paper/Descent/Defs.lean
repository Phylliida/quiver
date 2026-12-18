import QuiverMutation.Paper.Cert.DescentFrame
import QuiverMutation.DyadicDescent.Int

/-!
# Paper §5.1: the integer descent — Definition 5.1 and Algorithm 5.2, exactly as written

`U` is an upper unitriangular integer matrix and `w` an integer row with no zero entry.

* `DState`: the labelled basis. Labels `1, …, n` are permanent; `slot a` is the label in slot `a`, `v ℓ` the
  current vector of label `ℓ`. Heights `ht w st ℓ = w · v_ℓ`, contacts `con U st ℓ ℓ' = (v_ℓ, v_ℓ')_U`.
* `bitLen h` (the library `DyadicDescent.bitLen`, `Nat.size |h|`) = `bl(h)`; priority `LowerPrio`; partners
  `IsPartner`; `Chosen` = the pair chosen in step 2.
* Definition 5.1 (crossing): `crossU`/`crossV` (the labels `u`, `v`), `gapOK` (the test (5.1)),
  `crossCand` (interchange the two slots, then division or reflection), `crossing` (`none` = fails).
* Algorithm 5.2: a labelled small-step relation `Step U w : Cfg → Ev → Cfg → Prop` on configurations
  `choose st` (step 2), `sweep st t goal` (step 3: traveller `t`, goal slot fixed when the sweep starts),
  `done W` (stopped with output `W`) and `fail`. One `move` (`moveRes`) passes one label.
  **No step counter, no size cap, no repeated-pair guard.** The run from `initCfg w` is the
  `Relation.ReflTransGen` of `Step`; `Outputs U w W` / `Fails U w`.
-/

namespace QuiverMutation.Paper

open Matrix
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}

/-- The state of the descent: slot `a` holds the label `slot a`; label `ℓ` carries the vector `v ℓ`. -/
structure DState (n : ℕ) where
  slot : Equiv.Perm (Fin n)
  v : Fin n → Vec n

namespace DState

/-- The slot of label `ℓ`. -/
def pos (st : DState n) (ℓ : Fin n) : Fin n := st.slot.symm ℓ

/-- The height `h_ℓ = w v_ℓ`. -/
def ht (w : Vec n) (st : DState n) (ℓ : Fin n) : ℤ := w ⬝ᵥ st.v ℓ

/-- The contact `c(ℓ, ℓ') = (v_ℓ, v_ℓ')_U`. -/
def con (U : Mat n) (st : DState n) (ℓ ℓ' : Fin n) : ℤ := pair U (st.v ℓ) (st.v ℓ')

/-- The distance between the slots of two labels. -/
def dist (st : DState n) (ℓ ℓ' : Fin n) : ℕ := Int.natAbs ((st.pos ℓ : ℕ) - (st.pos ℓ' : ℕ) : ℤ)

@[simp] lemma slot_pos (st : DState n) (ℓ : Fin n) : st.slot (st.pos ℓ) = ℓ := by simp [DState.pos]

@[simp] lemma pos_slot (st : DState n) (a : Fin n) : st.pos (st.slot a) = a := by simp [DState.pos]

/-- Interchange the slots of the labels `p` and `q` (vectors unchanged). -/
def swapSlots (st : DState n) (p q : Fin n) : DState n :=
  { slot := (Equiv.swap (st.pos p) (st.pos q)).trans st.slot, v := st.v }

end DState

open DState

/-! ### Priority and partners -/

/-- `ℓ` has lower priority than `ℓ'`: `bl(h_ℓ) < bl(h_ℓ')`, or equal bit lengths and `ℓ < ℓ'`. -/
def LowerPrio (w : Vec n) (st : DState n) (ℓ ℓ' : Fin n) : Prop :=
  bitLen (st.ht w ℓ) < bitLen (st.ht w ℓ') ∨ (bitLen (st.ht w ℓ) = bitLen (st.ht w ℓ') ∧ ℓ < ℓ')

/-- `x` is a partner of `y`: lower priority and positive contact. -/
def IsPartner (U : Mat n) (w : Vec n) (st : DState n) (x y : Fin n) : Prop :=
  LowerPrio w st x y ∧ 0 < st.con U x y

/-- `y` has a partner. -/
def HasPartner (U : Mat n) (w : Vec n) (st : DState n) (y : Fin n) : Prop := ∃ x, IsPartner U w st x y

/-- Step 2 of Algorithm 5.2: `y` is the label of lowest priority that has a partner, and `x` is the partner
of `y` whose slot is nearest to the slot of `y` (on a tie, the one of lower priority). -/
def Chosen (U : Mat n) (w : Vec n) (st : DState n) (x y : Fin n) : Prop :=
  IsPartner U w st x y ∧ (∀ y', HasPartner U w st y' → y' = y ∨ LowerPrio w st y y') ∧
    ∀ x', IsPartner U w st x' y →
      x' = x ∨ st.dist x y < st.dist x' y ∨ (st.dist x y = st.dist x' y ∧ LowerPrio w st x x')

/-! ### Definition 5.1: the crossing -/

/-- The label `u` of smaller height among the neighbours `p, q` (`p` on a tie). -/
def crossU (w : Vec n) (st : DState n) (p q : Fin n) : Fin n := if st.ht w q < st.ht w p then q else p

/-- The other label `v`. -/
def crossV (w : Vec n) (st : DState n) (p q : Fin n) : Fin n := if st.ht w q < st.ht w p then p else q

/-- The test of Definition 5.1: `a < b` and (5.1) `a² + b² > c a b`. -/
def gapOK (a b c : ℤ) : Prop := a < b ∧ c * a * b < a ^ 2 + b ^ 2

instance (a b c : ℤ) : Decidable (gapOK a b c) := by unfold gapOK; infer_instance

/-- A crossing is a *division* when `c = 2` and `b < 2a`. -/
def IsDiv (a b c : ℤ) : Prop := c = 2 ∧ b < 2 * a

instance (a b c : ℤ) : Decidable (IsDiv a b c) := by unfold IsDiv; infer_instance

/-- `η = +1` if `b > c a`, `-1` otherwise. -/
def eta (a b c : ℤ) : ℤ := if c * a < b then 1 else -1

/-- The new vectors of a crossing of `u` (height `a`) and `v` (height `b`) with contact `c`: a division
`v_u ← (k+1) v_u - k v_v`, `v_v ← (k+1) v_v - (k+2) v_u` with `k = ⌊a/(b-a)⌋`, or a reflection
`v_v ← η (v_v - c v_u)`. -/
def crossVecs (U : Mat n) (w : Vec n) (st : DState n) (u v : Fin n) : Fin n → Vec n :=
  let a := st.ht w u
  let b := st.ht w v
  let c := st.con U u v
  if IsDiv a b c then
    Function.update (Function.update st.v u (((a / (b - a)) + 1) • st.v u - (a / (b - a)) • st.v v)) v
      (((a / (b - a)) + 1) • st.v v - ((a / (b - a)) + 2) • st.v u)
  else
    Function.update st.v v (eta a b c • (st.v v - c • st.v u))

/-- The state formed by a crossing of the neighbours `p, q` (after the test (5.1)): interchange the two
slots, then replace the vectors. -/
def crossCand (U : Mat n) (w : Vec n) (st : DState n) (p q : Fin n) : DState n :=
  { slot := (st.swapSlots p q).slot, v := crossVecs U w st (crossU w st p q) (crossV w st p q) }

/-- **Definition 5.1** (`def:crossing`). The crossing of two labels `p, q` in neighbouring slots (with
contact `c > 0`): `none` if it fails (unless `a < b` and (5.1), or if a new height is not positive). -/
def crossing (U : Mat n) (w : Vec n) (st : DState n) (p q : Fin n) : Option (DState n) :=
  if gapOK (st.ht w (crossU w st p q)) (st.ht w (crossV w st p q)) (st.con U (crossU w st p q) (crossV w st p q))
  then
    if 0 < (crossCand U w st p q).ht w (crossU w st p q) ∧ 0 < (crossCand U w st p q).ht w (crossV w st p q)
    then some (crossCand U w st p q) else none
  else none

/-- A step decreases the bit length of some height. -/
def BitLoss (w : Vec n) (st st' : DState n) : Prop := ∃ ℓ, bitLen (st'.ht w ℓ) < bitLen (st.ht w ℓ)

instance (w : Vec n) (st st' : DState n) : Decidable (BitLoss w st st') := by
  unfold BitLoss; infer_instance

/-! ### Algorithm 5.2 -/

/-- The slot next to `p` in the direction of `g` (`p` itself if `p = g`). -/
def nbSlot (p g : Fin n) : Fin n :=
  if h : p.val < g.val then ⟨p.val + 1, by omega⟩
  else if h' : g.val < p.val then ⟨p.val - 1, by omega⟩ else p

/-- The result of one move of the traveller. -/
inductive MRes (n : ℕ) where
  /-- the traveller is at the goal slot: the sweep is completed -/
  | arrive
  /-- the procedure fails -/
  | fail
  /-- the move is done and the sweep goes on -/
  | next (st : DState n)
  /-- the move was a crossing that decreased a bit length: the sweep is interrupted -/
  | stop (st : DState n)

/-- One move of the traveller `t` towards the slot `g` (step 3 of Algorithm 5.2): it passes the label `z`
in the next slot; fail if `c(t, z) < 0`, interchange if `c(t, z) = 0`, cross if `c(t, z) > 0`. -/
def moveRes (U : Mat n) (w : Vec n) (t g : Fin n) (st : DState n) : MRes n :=
  if st.pos t = g then .arrive
  else
    let z := st.slot (nbSlot (st.pos t) g)
    if st.con U t z < 0 then .fail
    else if st.con U t z = 0 then .next (st.swapSlots t z)
    else
      match crossing U w st t z with
      | none => .fail
      | some st' => if BitLoss w st st' then .stop st' else .next st'

/-- The traveller: the one of `x, y` of smaller height. -/
def trav (w : Vec n) (st : DState n) (x y : Fin n) : Fin n := if st.ht w y < st.ht w x then y else x

/-- The goal label: the other one. -/
def goalL (w : Vec n) (st : DState n) (x y : Fin n) : Fin n := if st.ht w y < st.ht w x then x else y

/-- Step 1: `v_ℓ = sgn(w_ℓ) e_ℓ` in slot `ℓ`. -/
def initState (w : Vec n) : DState n := { slot := 1, v := fun ℓ => Int.sign (w ℓ) • simple ℓ }

/-- The matrix whose columns are the current vectors in slot order. -/
def outW (st : DState n) : Mat n := colMat fun a => st.v (st.slot a)

/-- Configurations of Algorithm 5.2. -/
inductive Cfg (n : ℕ) where
  /-- at step 2 -/
  | choose (st : DState n)
  /-- in step 3: traveller `t`, goal slot `goal` -/
  | sweep (st : DState n) (t goal : Fin n)
  /-- stopped with output `W` -/
  | done (W : Mat n)
  /-- failed -/
  | fail

/-- Events of a step: stop, start of a sweep, one move, completion of a sweep. -/
inductive Ev where
  | stop
  | start
  | move
  | complete
  deriving DecidableEq

/-- **Algorithm 5.2** (`alg:descent`), one step. -/
inductive Step (U : Mat n) (w : Vec n) : Cfg n → Ev → Cfg n → Prop
  /-- step 2: no label has a partner; output `W` -/
  | stop (st : DState n) : (∀ y, ¬ HasPartner U w st y) → Step U w (.choose st) .stop (.done (outW st))
  /-- steps 2–3: the chosen pair has equal heights; fail -/
  | startFail (st : DState n) (x y : Fin n) : Chosen U w st x y → st.ht w x = st.ht w y →
      Step U w (.choose st) .start .fail
  /-- steps 2–3: start the sweep of the chosen pair; the goal slot is that of `g` at this moment -/
  | start (st : DState n) (x y : Fin n) : Chosen U w st x y → st.ht w x ≠ st.ht w y →
      Step U w (.choose st) .start (.sweep st (trav w st x y) (st.pos (goalL w st x y)))
  /-- step 3 ends: `t` arrived (completed sweep); return to step 2 -/
  | complete (st : DState n) (t g : Fin n) : moveRes U w t g st = .arrive →
      Step U w (.sweep st t g) .complete (.choose st)
  /-- a move fails -/
  | moveFail (st : DState n) (t g : Fin n) : moveRes U w t g st = .fail →
      Step U w (.sweep st t g) .move .fail
  /-- a move, the sweep goes on -/
  | moveNext (st st' : DState n) (t g : Fin n) : moveRes U w t g st = .next st' →
      Step U w (.sweep st t g) .move (.sweep st' t g)
  /-- a crossing decreased a bit length: the sweep is interrupted; return to step 2 -/
  | moveStop (st st' : DState n) (t g : Fin n) : moveRes U w t g st = .stop st' →
      Step U w (.sweep st t g) .move (.choose st')

/-- The initial configuration. -/
def initCfg (w : Vec n) : Cfg n := .choose (initState w)

/-- One step, forgetting the event. -/
def Step' (U : Mat n) (w : Vec n) (c c' : Cfg n) : Prop := ∃ e, Step U w c e c'

/-- The configuration `c` is reached by the run of Algorithm 5.2 on `(U, w)`. -/
def Reach (U : Mat n) (w : Vec n) (c : Cfg n) : Prop := Relation.ReflTransGen (Step' U w) (initCfg w) c

/-- Algorithm 5.2 outputs `W`. -/
def Outputs (U : Mat n) (w : Vec n) (W : Mat n) : Prop := Reach U w (.done W)

/-- Algorithm 5.2 fails. -/
def Fails (U : Mat n) (w : Vec n) : Prop := Reach U w .fail

/-- The run with counters: `RunC U w c s m k` — `c` is reached after `s` sweeps (started), `m` moves in
total, and `k` moves in the current sweep. (Ghost bookkeeping for Theorem 5.8; not part of the algorithm.) -/
inductive RunC (U : Mat n) (w : Vec n) : Cfg n → ℕ → ℕ → ℕ → Prop
  | init : RunC U w (initCfg w) 0 0 0
  | start {c c' : Cfg n} {s m k : ℕ} : RunC U w c s m k → Step U w c .start c' → RunC U w c' (s + 1) m 0
  | move {c c' : Cfg n} {s m k : ℕ} : RunC U w c s m k → Step U w c .move c' → RunC U w c' s (m + 1) (k + 1)
  | other {c c' : Cfg n} {e : Ev} {s m k : ℕ} : RunC U w c s m k → Step U w c e c' → e ≠ .start →
      e ≠ .move → RunC U w c' s m k

end QuiverMutation.Paper
