import QuiverMutation.Plane.Free.FastSweep
/-! Transfer accessibility and the exact scalar account through the
single-point simulation. The recursion argument is erased. -/
namespace QuiverMutation.Plane.Free.Fast
open Matrix Bit DyadicDescent Costed Sample Scalar
variable {n : ℕ} {U : Mat n} {j : Fin n} {m : Meter}

structure State (n : ℕ) where
  ref : Frame n
  cur : Frame n
inductive Answer (n : ℕ) where
  | reject
  | finish
  | more (t : State n)

def state (c : Basis n → Frame n) (s : Stage n) : State n := ⟨c s.ref,c s.cur⟩
def ans (c : Basis n → Frame n) : Outcome n → Answer n
  | .reject => .reject
  | .finish => .finish
  | .more s => .more (state c s)

def go (E : Env) (s : State n) : Costed (Answer n) := do
  tick (n+1)
  let q ← pick s.ref s.cur E.pt
  match q with
  | none => pure .finish
  | some (x,y) =>
    let b ← sweep E s.ref s.cur x y
    match b with
    | none => pure .reject
    | some (restart,d) => pure (.more ⟨if restart then d else s.ref,d⟩)

def seed (U : Mat n) (d : Forms n) (E : Env) : Costed (Frame n × Bool) := do
  let s ← batch fun i => read E.pt (atQ d E.pt (simple i))
  let b := fromSigns U d E.pt s
  let v ← batch fun i => mark E (b.T i)
  pure (b, (List.finRange n).all fun i => (v i).column)

def Follow (E : Env) (t s : State n) := (go E s).val = .more t
private structure Ready (n : ℕ) (E : Env) where
  st : State n
  ok : Acc (Follow E) st
private instance (E : Env) : WellFoundedRelation (Ready n E) where
  rel x y := Follow E x.st y.st
  wf := by
    constructor;rintro ⟨s,h⟩;induction h with
    | intro s _ ih => constructor;rintro ⟨t,_⟩ e;exact ih t e

def run (E : Env) (s : State n) (ok : Acc (Follow E) s) : Costed (Option (Basis n)) :=
  let t := go E s
  match h : t.val with
  | .reject => ⟨none,t.cost⟩
  | .finish => ⟨some s.cur.b,t.cost⟩
  | .more u =>
    let out := run E u (ok.inv (y:=u) h)
    ⟨out.val,t.cost + out.cost⟩
termination_by (⟨s,ok⟩ : Ready n E)
decreasing_by exact h

variable (z : Start U j m) (p : Sample.Point)
local notation "e" => audit z p
local notation "f" => flat (audit z p)
local notation "C" => cache U z.d p
local notation "W" => env z.d p
lemma go_sim (s : Stage n) : Sim (ans C) ((e).go 0 U s) ((f).go (n+1) U s) (go W (state C s)) := by
  unfold Device.go go;apply (fee _).bind;intro v
  apply (pick_sim z p s.ref s.cur).bind;intro q;cases q with
  | none => exact ret (ans C) .finish
  | some q =>
    obtain ⟨x,y⟩ := q;dsimp only [id_eq]
    apply (sweep_sim z p s.ref s.cur x y).bind;intro a;cases a with
    | none => exact ret (ans C) .reject
    | some v => obtain ⟨flag,b⟩ := v;cases flag <;> exact ret (ans C) _
lemma seed_sim : Sim (fun a => (C a.1,a.2)) (Free.initial e) (Free.initial f) (seed U z.d W) := by
  have pre : Sim C (startC (e).q) (startC (f).q)
      (do let s ← batch fun i => read p (atQ z.d p (simple i)); pure (fromSigns U z.d p s)) := by
    unfold startC;apply (all fun i => observe z p (simple i)).bind;intro a
    simp only [id_eq,from_eq,store_eq];exact ret C _
  have t := pre.bind (g:=fun a : Basis n × Bool => (C a.1,a.2))
    (u:=fun b => do let v ← batch fun i => (e).mark (b.X i);pure (b,(List.finRange n).all fun i => (v i).column))
    (v:=fun b => do let v ← batch fun i => (f).mark (b.X i);pure (b,(List.finRange n).all fun i => (v i).column))
    (w:=fun b => do let v ← batch fun i => mark W (b.T i);pure (b,(List.finRange n).all fun i => (v i).column)) (by
      intro b; apply (all fun i => inspect z p (b.X i)).bind;intro v
      exact ret (fun a : Basis n × Bool => (C a.1,a.2)) _)
  exact t

section
variable {a b : Iter n} {E : Env} {c : Basis n → Frame n}
    (h : ∀ s, Sim (ans c) (a s) (b s) (go E (state c s)))
include h
lemma accessible (s : Stage n) (ha : Acc (Follows a) s) (zero : (loop a s ha).cost = 0) :
    Acc (Follow E) (state c s) := by
  induction ha with
  | intro s ha ih =>
    constructor;intro t edge;unfold Follow at edge
    rw [loop] at zero;dsimp only at zero
    split at zero
    · rename_i u;rw [(h s).run zero |>.2.1,u] at edge;contradiction
    · rename_i u;rw [(h s).run zero |>.2.1,u] at edge;contradiction
    · rename_i v u
      obtain ⟨x,y⟩ := Nat.add_eq_zero_iff.mp zero
      rw [((h s).run x).2.1,u] at edge;cases edge;exact ih v u y

lemma run_sim (hb : ∀ v, (c v).b = v) (s : Stage n) (ha : Acc (Follows a) s)
    (tb : Acc (Follows b) s) (tc : Acc (Follow E) (state c s)) :
    Sim id (loop a s ha) (loop b s tb) (run E (state c s) tc) := by
  induction ha with
  | intro s ha ih =>
    constructor;intro z
    have base : (a s).cost = 0 := by
      rw [loop] at z;dsimp only at z;split at z <;> first | exact z | exact (Nat.add_eq_zero_iff.mp z).1
    obtain ⟨eq,v,pay⟩ := (h s).run base
    rw [loop] at z;rw [loop,loop,run];dsimp only at z ⊢
    split at z
    · rename_i ea
      have eb := eq.trans ea
      have ec : (go E (state c s)).val = .reject := v.trans (congrArg _ ea)
      simp only [id_eq];split <;> split <;> grind
    · rename_i ea
      have eb := eq.trans ea
      have ec : (go E (state c s)).val = .finish := v.trans (congrArg _ ea)
      have k : (state c s).cur.b = s.cur := hb _
      simp only [id_eq];split <;> split <;> grind
    · rename_i t ea
      have eb := eq.trans ea
      have ec : (go E (state c s)).val = .more (state c t) := v.trans (congrArg _ ea)
      obtain ⟨u,w,d⟩ := (ih t ea (tb.inv eb) (tc.inv ec)).run (Nat.add_eq_zero_iff.mp z).2
      simp only [id_eq];split <;> split <;> grind
end
end QuiverMutation.Plane.Free.Fast
