import QuiverMutation.Plane.Free.FastMove
/-! An entire sweep using the cached pairs. Only two label columns can
change, so the stationary-vector equality tests only compare those two. -/
namespace QuiverMutation.Plane.Free.Fast
open Matrix Bit DyadicDescent Costed Sample Scalar
variable {n : ℕ} {U : Mat n} {j : Fin n} {m : Meter}

def testsF (p : Sample.Point) (R B D : Frame n) (x y : Fin n) : Costed (Option Bool) := do
  let ds ← batch fun i => read p (D.T i)
  let fall ← batch fun i => read p (B.T i - D.T i)
  let old ← batch fun i => read p (B.T i)
  let init ← batch fun i => read p (R.T i)
  let half ← batch fun i => read p (R.T i - (2:ℤ) • D.T i)
  let ok := (List.finRange n).all fun i => decide (ds i ≠ -1 ∧ fall i ≠ -1 ∧
    ((i = x ∨ i = y) → old i = 0 → B.b.X i = D.b.X i))
  let stop := (List.finRange n).any fun i => decide (init i = 1 ∧ half i ≠ -1)
  pure (if ok then some stop else none)

def accept (E : Env) (R B D : Frame n) (x y : Fin n) (m : Act) (c : ℤ) : Costed (Option (Bool × Frame n)) := do
  let ok ← guard E B D x y m c
  let chk ← testsF E.pt R B D x y
  pure (if ok then chk.map (fun l => (l,D)) else none)

def cross (E : Env) (R B : Frame n) (i k : Fin n) : Costed (Option (Bool × Frame n)) := do
  let c := B.G i k
  let u ← propose E B i k c
  match u with
  | none => pure none
  | some t =>
    match B.step t with
    | none => pure none
    | some D => accept E R B D t.x t.y t.act c

def walk (E : Env) (R : Frame n) (t : Fin n) (right : Bool) :
    ℕ → Frame n → Costed (Option (Bool × Frame n))
  | 0,B => pure (some (false,B))
  | k+1,B => do
    tick (n+1)
    match nbSlot (B.b.order.symm t) right with
    | none => pure none
    | some i =>
      let u ← cross E R B t (B.b.order i)
      match u with
      | none => pure none
      | some (true,D) => pure (some (true,D))
      | some (false,D) => walk E R t right k D

def sweep (E : Env) (R B : Frame n) (x y : Fin n) : Costed (Option (Bool × Frame n)) := do
  let q ← small E.pt B (B.G x y) x y
  match q with
  | none => pure none
  | some (t,g) =>
    let a := (B.b.order.symm t).val
    let b := (B.b.order.symm g).val
    walk E R t (decide (a < b)) (Nat.dist a b) B

def pick (R B : Frame n) (p : Sample.Point) : Costed (Option (Fin n × Fin n)) := do
  let cmp ← batch fun i => batch fun k => read p (R.T i - R.T k)
  pure (do
    let key := fun i k => decide (cmp i k = -1 ∨ (cmp i k = 0 ∧ i < k))
    let elig := fun k => (List.finRange n).filter fun i => key i k && decide (0 < B.G i k)
    let cand := (List.finRange n).filter fun k => !(elig k).isEmpty
    let k ← cand.find? fun k => cand.all fun l => !(key l k)
    let pos := fun i => (B.b.order.symm i).val
    let i ← (elig k).argmin fun i => toLex (Nat.dist (pos i) (pos k), i)
    return (i,k))

def liftResult (c : Basis n → Frame n) := Option.map fun a : Bool × Basis n => (a.1,c a.2)
variable (z : Start U j m) (p : Sample.Point)
local notation "e" => audit z p
local notation "f" => flat (audit z p)
local notation "C" => cache U z.d p
local notation "W" => env z.d p
lemma sub_read (v w : Vec n) : Sim id ((e).q (v-w)) ((f).q (v-w)) (read p (atQ z.d p v - atQ z.d p w)) := by
  simpa only [at_sub] using observe z p (v-w)
lemma tests_sim (r b d : Basis n) (x y : Fin n) (o : ∀ i, i ≠ x → i ≠ y → b.X i = d.X i) :
    Sim id (tests (e).q r b d) (tests (f).q r b d) (testsF p (C r) (C b) (C d) x y) := by
  unfold tests testsF
  apply (all (fun i => observe z p (d.X i))).bind;intro ds
  apply (all (fun i => sub_read z p (b.X i) (d.X i))).bind;intro fall
  apply (all (fun i => observe z p (b.X i))).bind;intro old
  apply (all (fun i => observe z p (r.X i))).bind;intro init
  have half (i : Fin n) := sub_read z p (r.X i) ((2:ℤ) • d.X i)
  simp only [at_mul] at half
  apply (all half).bind;intro hs
  have l (i) : ((i = x ∨ i = y) → old i = 0 → b.X i = d.X i) ↔ (old i = 0 → b.X i = d.X i) := by
    by_cases a : i = x ∨ i = y
    · simp [a]
    simp only [not_or] at a;simp [o i a.1 a.2]
  simp only [id_eq,cache,l];exact ret id _
lemma accept_sim (r b d : Basis n) (x y : Fin n) (m : Act) (c : ℤ) (o : ∀ i, i ≠ x → i ≠ y → b.X i = d.X i) :
    Sim (liftResult C) ((e).accept r b d x y m c) ((f).accept r b d x y m c) (accept W (C r) (C b) (C d) x y m c) := by
  unfold Device.accept accept
  apply (guard_sim z p b d x y m c).bind;intro ok
  apply (tests_sim z p r b d x y o).bind;intro chk
  cases ok <;> cases chk <;> exact ret (liftResult C) _
lemma cross_sim (r b : Basis n) (i k : Fin n) :
    Sim (liftResult C) ((e).cross U r b i k) ((f).cross U r b i k) (cross W (C r) (C b) i k) := by
  unfold Device.cross cross
  apply (propose_sim z p b i k (b.contact U i k)).bind;intro u;cases u with
  | none => exact ret (liftResult C) none
  | some t =>
    dsimp only [id_eq];rw [step_eq]
    cases eq : Plane.step U b t with
    | none => exact ret (liftResult C) none
    | some d =>
      simp only [store_eq,Option.map_some]
      apply accept_sim
      intro l hx hy
      unfold Plane.step at eq;split at eq
      · cases eq;exact (crossT_o _ hx hy ..).symm
      · contradiction
lemma walk_sim (r b : Basis n) (t : Fin n) (dir : Bool) (k : ℕ) :
    Sim (liftResult C) ((e).walk 0 U r t dir k b) ((f).walk (n+1) U r t dir k b) (walk W (C r) t dir k (C b)) := by
  induction k generalizing b with
  | zero => exact ret (liftResult C) (some (false,b))
  | succ k ih =>
    rw [Device.walk,Device.walk,walk]
    apply (fee (n+1)).bind;intro v
    have h : (C b).b = b := rfl
    rw [h];cases nbSlot (b.order.symm t) dir with
    | none => exact ret (liftResult C) none
    | some i =>
      apply (cross_sim z p r b t (b.order i)).bind;intro u;cases u with
      | none => exact ret (liftResult C) none
      | some q => obtain ⟨flag,d⟩ := q;cases flag
                  · exact ih _
                  · exact ret (liftResult C) (some (true,d))
lemma sweep_sim (r b : Basis n) (x y : Fin n) :
    Sim (liftResult C) ((e).sweep 0 U r b x y) ((f).sweep (n+1) U r b x y) (sweep W (C r) (C b) x y) := by
  unfold Device.sweep sweep
  apply (small_sim z p b (b.contact U x y) x y).bind;intro a;cases a with
  | none => exact ret (liftResult C) none
  | some q => obtain ⟨u,v⟩ := q;dsimp only [id_eq];apply walk_sim
lemma pick_sim (r b : Basis n) :
    Sim id (pickC U (e).q r b) (pickC U (f).q r b) (pick (C r) (C b) p) := by
  unfold pickC pick
  apply (all fun i => all fun k => sub_read z p (r.X i) (r.X k)).bind
  intro a;exact ret id _
end QuiverMutation.Plane.Free.Fast
