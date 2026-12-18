import QuiverMutation.Seven.Endgame.Shape

namespace QuiverMutation.Seven.Endgame
open Patterns
inductive Tag
  | reg (h : Head) (s : Stem) (t : Tip)
  | twin
  deriving DecidableEq
namespace Tag
def h : Tag → Head | .reg h _ _ => h | .twin => .mixed
def s : Tag → Stem | .reg _ s _ => s | .twin => .point
def t : Tag → Tip | .reg _ _ t => t | .twin => .out

def kind : Tag → Kind | .reg h s t => Endgame.kind h s t | .twin => twins
def size : Tag → ℕ | .reg h s t => Patterns.size h s t | .twin => 5
def Q (a : Tag) : Mat a.size := match a with
  | .reg h s t => matrix h s t
  | .twin => Patterns.twin
def H (a : Tag) : Finset (Fin a.size) := match a with
  | .reg h s t => slots h s t
  | .twin => ({3} : Finset (Fin 5))

def port (a : Tag) (i : Fin a.size) : ℕ :=
  if i.val ≤ 2 then i.val else
  if i.val < Patterns.tip a.h a.s then 3 else a.kind.tip + 1 + (i.val - Patterns.tip a.h a.s)

def role (a : Tag) (i : Fin a.size) : Fin 3 :=
  if i.val < Patterns.next a.h then 0 else if i.val < Patterns.tip a.h a.s then 1 else 2

def first (a : Tag) (j : Fin 3) : ℤ := if j=1 ∧ a.s = .backward then -1 else 1
def last (a : Tag) (j : Fin 3) : ℤ := if j=0 ∧ a.h=.mixed ∨ j=1 ∧ a.s ≠ .forward then -1 else 1

def core (a : Tag) (i j : ℕ) : ℤ :=
  let u := a.kind.tip
  let stem := (if a.s = .up then 1 else if a.s = .down then -1 else 0) * link 2 3 i j
  (if a.h=.double then 2 else 1) * link 0 1 i j + link 1 2 i j + link 2 0 i j +
    if a.kind.twin then link 1 3 i j + link 3 0 i j else
    stem + tail a.t u (u+1) i j

/-- On the tail return the slot is read from the second terminal leaf
back toward the first. On the other two strings it goes left to right. -/
def Terms (a : Tag) (k : Fin a.size) (x y : Fin a.size) :=
  x ∉ a.H ∧ y ∉ a.H ∧ x ≠ y ∧ a.port x = a.kind.src (a.role k) ∧
    a.port y = a.kind.dst (a.role k) ∧ a.Q x k = a.first (a.role k) ∧ a.Q k y = a.last (a.role k) ∧
    ∀ i, i ≠ x → i ≠ y → a.Q k i = 0

def Static (a : Tag) := a.kind.valid ∧ IsSkew a.Q ∧
  (∀ i, i ∉ a.H → a.port i < a.kind.count) ∧
  (∀ i j, i ∉ a.H → j ∉ a.H → a.port i = a.port j → i = j) ∧
  (∀ v : Fin a.kind.count, ∃ i, i ∉ a.H ∧ a.port i = v.val) ∧
  (∀ i j, i ∉ a.H → j ∉ a.H → a.Q i j = a.core (a.port i) (a.port j)) ∧
  (∀ i, i ∈ a.H → a.kind.enabled (a.role i) = true) ∧
  (∀ i j, i ∈ a.H → j ∈ a.H → a.role i = a.role j → i = j) ∧
  (∀ r, a.kind.enabled r = true → ∃ i ∈ a.H, a.role i = r) ∧
  (∀ i ∈ a.H, ∃ x y, a.Terms i x y) ∧
  (∀ r, |a.first r| = 1 ∧ |a.last r| = 1)

set_option synthInstance.maxSize 8192 in
instance (a : Tag) : Decidable (Static a) := by unfold Static Terms Kind.valid;infer_instance

set_option maxHeartbeats 30000000 in
lemma spec (a : Tag) : Static a := by
  cases a with
  | twin => decide +kernel
  | reg h s t => cases h <;> cases s <;> cases t <;> decide +kernel

lemma pack (a : Tag) {n} {M : Mat n} (f : Stretch M a.Q a.H) : Forbidden M := by
  cases a with
  | twin => exact .inr f
  | reg h s t => exact .inl ⟨h,s,t,f⟩
end Tag
end QuiverMutation.Seven.Endgame
