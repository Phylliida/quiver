import QuiverMutation.Seven.Wheel.Build

/-! A five-port interface to the previous `Patterns` table. The ports
are b,a,k,x,y, dropping y in the twin case. The first wire runs *from*
a to b and the second from y to x. -/
namespace QuiverMutation.Seven.Wheel
open Patterns
inductive End | two | leaves | circle deriving DecidableEq

def live (e : End) (i : Fin 5) := e ≠ .two ∨ i ≠ 4
def enabled (h : Head) (e : End) (l : Bool) := (l = true ∧ e = .circle) ∨ (l = false ∧ h ≠ .double)

def code (h : Head) (e : End) : Mat 5 :=
  let w : ℤ := if h = .double then 2 else 1
  let u : ℤ := if e = .two then 1 else 0
  let v := 1-u
  let c : ℤ := if e = .circle then 1 else 0
  !![0,w,-1,-u,0; -w,0,1,u,0; 1,-1,0,v,-v; u,-u,-v,0,c; 0,0,v,-c,0]

def fromP (j : Bool) : Fin 5 := if j then 4 else 1
def toP (j : Bool) : Fin 5 := if j then 3 else 0
def first (h : Head) (j : Bool) : ℤ := if j ∨ h = .mixed then 1 else -1
def last (j : Bool) : ℤ := if j then 1 else -1

variable {n m : ℕ} {B : Mat n} {h : Head} {e : End} {U : Set (Fin n)}
  {v : Fin 5 → Fin n} {p : Bool → ℕ → Fin n} {l : Bool → ℕ}

structure Ports (B : Mat n) (h : Head) (e : End) (U : Set (Fin n))
    (v : Fin 5 → Fin n) (p : Bool → ℕ → Fin n) (l : Bool → ℕ) : Prop where
  inc : ∀ i, live e i → v i ∈ U
  inj : ∀ i j, live e i → live e j → v i = v j → i = j
  core : ∀ i j, live e i → live e j → B (v i) (v j) = code h e i j
  wire : ∀ i, enabled h e i → StringPath B U (p i) (l i)
  fresh : ∀ i, enabled h e i → ∀ j, live e j → ¬ Inside (p i) (l i) (v j)
  disj : ∀ x, Inside (p false) (l false) x → ¬ Inside (p true) (l true) x
  ends : ∀ i, enabled h e i → p i 0 = v (fromP i) ∧ p i (l i) = v (toP i) ∧
    Alphabet B (p i) (l i) (first h i) (last i)

variable {Q : Mat m} {H : Finset (Fin m)}
def idx (h : Head) (i : Fin m) : Fin 5 :=
  if i.val ≤ 2 then ⟨i.val % 5,Nat.mod_lt _ (by decide)⟩ else
  if i.val = Patterns.next h then 3 else 4

def slot (h : Head) (i : Fin m) := decide (Patterns.next h < i.val)

def LabelOK (h : Head) (e : End) (Q : Mat m) (H : Finset (Fin m)) : Prop :=
  (∀ i, i ∉ H → live e (idx h i)) ∧
  (∀ i j, i ∉ H → j ∉ H → idx h i = idx h j → i = j) ∧
  (∀ i j, i ∉ H → j ∉ H → Q i j = code h e (idx h i) (idx h j)) ∧
  (∀ i j, i ∈ H → j ∈ H → slot h i = slot h j → i = j) ∧
  ∀ i ∈ H, enabled h e (slot h i) ∧ ∃ a b, a ∉ H ∧ b ∉ H ∧ idx h a = fromP (slot h i) ∧
    idx h b = toP (slot h i) ∧ Q a i = first h (slot h i) ∧ Q i b = last (slot h i) ∧
    ∀ j, j ≠ a → j ≠ b → Q i j = 0

set_option synthInstance.maxSize 2048 in
instance (h : Head) (e : End) (Q : Mat m) (H : Finset (Fin m)) : Decidable (LabelOK h e Q H) := by
  unfold LabelOK live enabled;infer_instance

lemma Ports.expand (b : Ports B h e U v p l) (t : LabelOK h e Q H) : Stretch B Q H := by
  obtain ⟨mem,inj,core,mark,wire⟩ := t
  apply Build.stretch (U := U) (e := fun j => v (idx h j)) (p := fun i => p (slot h i))
    (l := fun i => l (slot h i))
  refine ⟨fun i u => b.inc _ (mem i u),fun i j u w a => inj _ _ u w (b.inj _ _ (mem _ u) (mem _ w) a),
    fun i j u w => (b.core _ _ (mem i u) (mem j w)).trans (core i j u w).symm,
    fun i u => b.wire _ (wire i u).1,fun i u j w => b.fresh _ (wire i u).1 _ (mem j w),?_,?_⟩
  · intro i u j w ne x a g
    have d : slot h i ≠ slot h j := fun q => ne (mark _ _ w u q.symm)
    cases h1 : slot h i <;> cases h2 : slot h j <;> rw [h1,h2] at d <;>
      first | exact d rfl | rw [h1] at a; rw [h2] at g;exact b.disj x a g | rw [h1] at a;rw [h2] at g;exact b.disj x g a
  · intro i u
    obtain ⟨en,a,c,ha,hc,z,y,o,w,g⟩ := wire i u
    obtain ⟨aa,cc,ss⟩ := b.ends _ en
    exact ⟨a,c,ha,hc,aa.trans (congrArg v z.symm),cc.trans (congrArg v y.symm),by rwa [o,w],g⟩

lemma Ports.forbidden (b : Ports B h e U v p l) (pair : e = .two → h = .mixed) : Forbidden B := by
  cases e with
  | two =>
    obtain rfl := pair rfl
    exact .inr (b.expand (by decide +kernel))
  | leaves =>
    refine .inl ⟨h,.point,.outIn,b.expand ?_⟩
    cases h <;> decide +kernel
  | circle =>
    refine .inl ⟨h,.point,.cycle,b.expand ?_⟩
    cases h <;> decide +kernel
end QuiverMutation.Seven.Wheel
