import QuiverMutation.Seven.Endgame.Realize

/-! # Canonical numbering of the expanded diagrams

The lengths H,C,T count edges. H=0 for a double edge. C=0 or 1
for a trivial or one-edge connector. T=0 for independent leaves;
T=1 is the twin (no connector). The three stretches use increasing
indices for their interiors regardless of the mark in the input. -/
namespace QuiverMutation.Seven.Endgame
open Patterns
structure Kind where
  dbl : Bool
  conn : Fin 3 -- collapsed, single, or stretched
  tail : Fin 3 -- fork, twin, return
  deriving DecidableEq, Repr

def kind (h : Head) (s : Stem) (t : Tip) : Kind :=
  ⟨decide (h = .double),⟨s.extra%3,by omega⟩,if t = .cycle then 2 else 0⟩

def twins : Kind := ⟨false,0,1⟩
structure Shape where
  h : ℕ
  c : ℕ
  t : ℕ
  deriving DecidableEq, Repr

namespace Kind
def twin (u : Kind) := u.tail == 1
def tip (u : Kind) : ℕ := if u.conn = 0 then 2 else 3
def count (u : Kind) : ℕ := if u.twin then 4 else u.tip+3
def enabled (u : Kind) (r : Fin 3) : Bool := if r = 0 then !u.dbl else if r = 1 then u.conn == 2 else u.tail == 2
def src (u : Kind) (r : Fin 3) := if r = 0 then 0 else if r = 1 then 2 else u.tip+2
def dst (u : Kind) (r : Fin 3) := if r = 0 then 1 else if r = 1 then 3 else u.tip+1

/-- 3 denotes a free unit sign, -3 is the reverse convention. -/
def core (u : Kind) (i j : ℕ) : ℤ :=
  (if u.dbl then 2 else 1) * link 0 1 i j + link 1 2 i j + link 2 0 i j +
  if u.twin then link 1 3 i j + link 3 0 i j else
  (if u.conn = 1 then 3 * link 2 3 i j else 0) +
  if u.tail = 2 then link u.tip (u.tip+1) i j + link (u.tip+1) (u.tip+2) i j + link (u.tip+2) u.tip i j
  else 3 * (link u.tip (u.tip+1) i j + link u.tip (u.tip+2) i j)

def valid (u : Kind) := u.twin = true → u = twins
instance (u : Kind) : Decidable u.valid := by unfold valid; infer_instance
end Kind

def matchesEntry (x y : ℤ) := if |x| = 3 then |y| = 1 else x=y
instance (x y : ℤ) : Decidable (matchesEntry x y) := by unfold matchesEntry;split <;> infer_instance

namespace Shape

def kind (u : Shape) : Kind := ⟨u.h == 0, if u.c=0 then 0 else if u.c=1 then 1 else 2,
    if u.t=0 then 0 else if u.t=1 then 1 else 2⟩
def ok (u : Shape) := u.h ≠ 1 ∧ u.kind.valid
instance (u : Shape) : Decidable u.ok := by unfold ok;infer_instance

def len (u : Shape) (r : Fin 3) := if r=0 then u.h else if r=1 then u.c else u.t

def offset (u : Shape) (r : Fin 3) : ℕ := u.kind.count +
  (if r=0 then 0 else (u.h-1)) + (if r=2 then (u.c-1) else 0)

def size (u : Shape) : ℕ := u.kind.count + (u.h-1) + (u.c-1) + (u.t-1)
def pt (u : Shape) (r : Fin 3) (i : ℕ) : ℕ := if i=0 then u.kind.src r else if i=u.len r then u.kind.dst r
  else u.offset r + i - 1

def interior (u : Shape) (r : Fin 3) (i : ℕ) := u.offset r ≤ i ∧ i+1 < u.offset r+u.len r
instance (u r i) : Decidable (interior u r i) := by unfold interior;infer_instance

/-- All vertices after the fixed labels are located by this table. -/
def which (u : Shape) (i : ℕ) : Fin 3 := if i < u.offset 1 then 0 else if i < u.offset 2 then 1 else 2

def pos (u : Shape) (i : ℕ) := i+1 - u.offset (u.which i)

theorem on (u : Shape) (h : u.ok) (r) : u.kind.enabled r = true ↔ 2 ≤ u.len r := by
  have := h.1
  fin_cases r <;> simp [Kind.enabled,len,kind]
  · omega
  all_goals split_ifs <;> simp <;> omega

lemma middle (u : Shape) {r i} (l : 0 < i) (b : i < u.len r) :
    u.kind.count ≤ u.pt r i ∧ u.pt r i < u.size ∧ u.which (u.pt r i) = r ∧ u.pos (u.pt r i) = i := by
  rw [pt,if_neg (by omega),if_neg (by omega)]
  suffices g : u.kind.count ≤ u.offset r+i-1 ∧ u.offset r+i-1 < u.size ∧ u.which (u.offset r+i-1) = r by
    unfold pos;rw [g.2.2];exact ⟨g.1,g.2.1,rfl,by omega⟩
  fin_cases r <;> simp [len,which,size,offset] at * <;> split_ifs <;> omega

lemma rest (u : Shape) (i : ℕ) (l : u.kind.count ≤ i) (b : i < u.size) :
    0 < u.pos i ∧ u.pos i < u.len (u.which i) ∧ u.pt (u.which i) (u.pos i) = i := by
  have h : 0 < u.pos i ∧ u.pos i < u.len (u.which i) := by
    unfold pos which;unfold size at b;split_ifs <;> simp [len,offset] at * <;> omega
  rw [pt,if_neg (by omega),if_neg (by omega)];refine ⟨h.1,h.2,?_⟩;unfold pos at *;omega

lemma ends (u : Shape) (h : u.ok) (r) (g : u.kind.enabled r = true) :
    u.kind.src r < u.kind.count ∧ u.kind.dst r < u.kind.count := by
  have v := h.2;generalize u.kind = k at *;revert g v
  rcases k with ⟨b,i,j⟩
  cases b <;> fin_cases i <;> fin_cases j <;> fin_cases r <;> decide +kernel

lemma pt_lt (u : Shape) (h : u.ok) (r) (g : u.kind.enabled r = true) (i : ℕ) (a : i ≤ u.len r) :
    u.pt r i < u.size := by
  obtain ⟨l,b⟩ := u.ends h r g
  by_cases z : i=0
  · rw [pt,if_pos z]; unfold size;omega
  rcases a.lt_or_eq with t|t
  · exact (u.middle (by omega) t).2.1
  rw [pt,if_neg z,if_pos t];unfold size;omega
end Shape
end QuiverMutation.Seven.Endgame
