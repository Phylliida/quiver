import QuiverMutation.Plane.Free.Cache
/-! Rational action choice and projection guard. None of these functions
construct a `Device`, polynomial sign oracle, or a bound on the quotient. -/
namespace QuiverMutation.Plane.Free.Fast
open Bit Costed Sample Scalar
variable {n : ℕ} {U : Mat n} {j : Fin n} {m : Meter}

def jump (E : Env) (x d : Pair) : Costed (Option Act) :=
  let a := read E.pt d
  let b := read E.pt (x-d)
  let v := mark E d
  let charge := a.cost+b.cost+v.cost
  if h : a.val = 1 ∧ b.val ≠ -1 ∧ v.val.gap = true then
    let t := divide E.pt x d h.1
    ⟨some (.jump t.val),charge+t.cost⟩
  else ⟨none,charge⟩

def action (E : Env) (x y : Pair) (c : ℤ) : Costed (Option Act) := do
  let t ← read E.pt (y-c • x)
  if t = -1 then
    if c = 2 then jump E x (y-x) else pure (some .flip)
  else pure (some .sub)

def small (p : Sample.Point) (F : Frame n) (c : ℤ) (i k : Fin n) : Costed (Option (Fin n × Fin n)) := do
  let t ← read p (F.T i - F.T k)
  let a ← read p (F.T i)
  pure (if t = 0 then (if c = 1 ∧ a = 1 then some (min i k, max i k) else none)
    else if t = -1 then some (i,k) else some (k,i))

def propose (E : Env) (F : Frame n) (i k : Fin n) (c : ℤ) : Costed (Option (Move n)) :=
  if c < 0 then pure none else if c = 0 then pure (some ⟨i,k,.sub⟩) else do
    let p ← small E.pt F c i k
    match p with
    | none => pure none
    | some (x,y) =>
      let t ← action E (F.T x) (F.T y) c
      pure (t.map fun a => ⟨x,y,a⟩)

def guard (E : Env) (F G : Frame n) (x y : Fin n) (m : Act) (c : ℤ) : Costed Bool := do
  let u ← mark E (F.T x)
  let v ← mark E (F.T y)
  let u' ← mark E (G.T x)
  let v' ← mark E (G.T y)
  let h ← read E.pt (F.T y - (2:ℤ) • G.T y)
  pure (Device.pass c m u v u' v' h)

lemma jump_yes (E : Env) (x d : Pair) (h : (read E.pt d).val = 1 ∧ (read E.pt (x-d)).val ≠ -1 ∧ (mark E d).val.gap = true) :
    jump E x d = ⟨some (.jump (divide E.pt x d h.1).val),11+(divide E.pt x d h.1).cost⟩ := by
  unfold jump;dsimp only;rw [dif_pos h];rfl
lemma jump_no (E : Env) (x d : Pair) (h : ¬ ((read E.pt d).val = 1 ∧ (read E.pt (x-d)).val ≠ -1 ∧ (mark E d).val.gap = true)) :
    jump E x d = ⟨none,11⟩ := by
  unfold jump;dsimp only;rw [dif_neg h];rfl

lemma jyes (e : Device n) (x d : Vec n) (h : (e.q d).val = 1 ∧ (e.q (x-d)).val ≠ -1 ∧ (e.mark d).val.gap = true) :
    e.jump x d = ⟨some (.jump (divideC e.q x d (e.ends x d h.1 h.2.1)).val),
      (e.q d).cost+(e.q (x-d)).cost+(e.mark d).cost+(divideC e.q x d (e.ends x d h.1 h.2.1)).cost⟩ := by
  unfold Device.jump;dsimp only;rw [dif_pos h]
lemma jno (e : Device n) (x d : Vec n) (h : ¬ ((e.q d).val = 1 ∧ (e.q (x-d)).val ≠ -1 ∧ (e.mark d).val.gap = true)) :
    e.jump x d = ⟨none,(e.q d).cost+(e.q (x-d)).cost+(e.mark d).cost⟩ := by
  unfold Device.jump;dsimp only;rw [dif_neg h]

lemma fno (e : Device n) (x d : Vec n) (h : ¬ ((e.q d).val = 1 ∧ (e.q (x-d)).val ≠ -1 ∧ (e.mark d).val.gap = true)) :
    (flat e).jump x d = ⟨none,11⟩ := jno (flat e) x d h

variable (z : Start U j m) (p : Sample.Point)
local notation "e" => audit z p
local notation "f" => flat (audit z p)
local notation "C" => cache U z.d p
local notation "W" => env z.d p
local notation "A" => atQ z.d p
set_option maxHeartbeats 800000 in
lemma jump_sim (x d : Vec n) : Sim id ((e).jump x d) ((f).jump x d) (jump W (A x) (A d)) := by
  let a := (e).q d
  let b := (e).q (x-d)
  let v := (e).mark d
  constructor;intro h
  have l : a.cost+b.cost+v.cost = 0 := by
    unfold Device.jump at h;dsimp only at h;split at h
    · exact (Nat.add_eq_zero_iff.mp h).1
    · exact h
  obtain ⟨l1,l2⟩ := Nat.add_eq_zero_iff.mp l
  have ua := read_ok z _ (p:=p) (Nat.add_eq_zero_iff.mp l1).1
  have ub := read_ok z _ (p:=p) (Nat.add_eq_zero_iff.mp l1).2
  have uv := mark_ok z _ (p:=p) l2
  rw [at_sub] at ub
  by_cases t : a.val = 1 ∧ b.val ≠ -1 ∧ v.val.gap = true
  · have s : (read p (A d)).val = 1 ∧ (read p (A x - A d)).val ≠ -1 ∧ (mark W (A d)).val.gap = true := by
      rw [ua,ub,uv];exact t
    rw [jyes (e) x d t] at h
    simp only [jyes (e) x d t,jyes (f) x d t,jump_yes W (A x) (A d) s]
    have b1 := (div_sim z p x d ((e).ends x d t.1 t.2.1) ((f).ends x d t.1 t.2.1) s.1).run (Nat.add_eq_zero_iff.mp h).2
    exact ⟨congrArg (fun k => some (Act.jump k)) b1.1,congrArg (fun k => some (Act.jump k)) b1.2.1,congrArg (11+·) b1.2.2⟩
  · have s : ¬ ((read p (A d)).val = 1 ∧ (read p (A x - A d)).val ≠ -1 ∧ (mark W (A d)).val.gap = true) := by
      rw [ua,ub,uv];exact t
    simp only [jno (e) x d t,fno (e) x d t,jump_no W (A x) (A d) s]
    exact ⟨trivial,rfl,trivial⟩

lemma action_sim (x y : Vec n) (c : ℤ) : Sim id ((e).action x y c) ((f).action x y c) (action W (A x) (A y) c) := by
  have v := observe z p (y-c • x);rw [at_sub,at_mul] at v
  unfold Device.action action
  apply v.bind; intro t; simp only [id_eq];split_ifs
  · simpa only [at_sub] using jump_sim z p x (y-x)
  · exact ret id _
  · exact ret id _
lemma small_sim (b : Basis n) (c : ℤ) (i k : Fin n) :
    Sim id (smallC (e).q b c i k) (smallC (f).q b c i k) (small p (C b) c i k) := by
  have v := observe z p (b.X i-b.X k);rw [at_sub] at v
  unfold smallC small;apply v.bind;intro a;apply (observe z p (b.X i)).bind;intro t;exact ret id _
lemma propose_sim (b : Basis n) (i k : Fin n) (c : ℤ) :
    Sim id ((e).propose b i k c) ((f).propose b i k c) (propose W (C b) i k c) := by
  unfold propose Device.propose;split_ifs
  · exact ret id _
  · exact ret id _
  apply (small_sim z p b c i k).bind;intro a;cases a with
  | none => exact ret id _
  | some a =>
    obtain ⟨x,y⟩ := a;dsimp only [id_eq]
    apply (action_sim z p (b.X x) (b.X y) c).bind; intro t;exact ret id _
lemma guard_sim (b b' : Basis n) (x y : Fin n) (m : Act) (c : ℤ) :
    Sim id ((e).guard b b' x y m c) ((f).guard b b' x y m c) (guard W (C b) (C b') x y m c) := by
  unfold guard Device.guard
  apply (inspect z p (b.X x)).bind;intro u
  apply (inspect z p (b.X y)).bind;intro v
  apply (inspect z p (b'.X x)).bind;intro u'
  apply (inspect z p (b'.X y)).bind;intro v'
  have t := observe z p (b.X y-(2:ℤ) • b'.X y);rw [at_sub,at_mul] at t
  apply t.bind;intro h;exact ret id _
end QuiverMutation.Plane.Free.Fast
