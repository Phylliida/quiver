import QuiverMutation.Seven.Stretch

/-! # The forbidden induced diagrams in the quiver setting

This coding uses signed entries of the exchange matrix, not diagram weights.
It separates the finite index (which signs occur) from unbounded lengths.
The general skew-symmetrizable list also has nonsquare weights; those
cannot occur in the diagram of a skew-symmetric matrix. -/
namespace QuiverMutation.Seven
namespace Patterns

/-- The end at the 0→1 edge. In the undoubled cases the *other*
path from 0 to 1 must have a forward step: this makes the cycle mixed. -/
inductive Head | double | forward | mixed deriving DecidableEq, Fintype
/-- The connector may consist of a single vertex. `up` and `down` are
single edges. The last three cases encode two or more edges. -/
inductive Stem | point | up | down | forward | mixed | backward deriving DecidableEq, Fintype
/-- End at a fork (independent signs) or a directed cycle along a side
of the last triangle. -/
inductive Tip | out | outIn | inOut | inward | cycle deriving DecidableEq, Fintype

/-- Index of the initial stem vertex, following the two head endpoints. -/
def start : ℕ := 2
/-- Additional vertices at the head include the interior mark if required. -/
def next (h : Head) : ℕ := if h = .double then 3 else 4

def Stem.extra : Stem → ℕ
  | .point => 0
  | .up | .down => 1
  | _ => 2

def tip (h : Head) (s : Stem) := next h + s.extra

def top (h : Head) (s : Stem) := if s = .point then start else tip h s - 1

def size (h : Head) (s : Stem) (t : Tip) := tip h s + (if t = .cycle then 3 else 2)

/-- Directed entry of a unit link from `u` to `v`. -/
def link (u v i j : ℕ) : ℤ := if i = u ∧ j = v then 1 else if j = u ∧ i = v then -1 else 0

def head (h : Head) (i j : ℕ) : ℤ :=
  link 1 start i j + link start 0 i j + link 0 1 i j +
    match h with
    | .double => link 0 1 i j
    | .forward => link 0 3 i j + link 3 1 i j
    | .mixed => link 0 3 i j + link 1 3 i j

def stem (s : Stem) (k i j : ℕ) : ℤ :=
  match s with
  | .point => 0
  | .up => link start k i j
  | .down => link k start i j
  | .forward => link start k i j + link k (k+1) i j
  | .mixed => link start k i j + link (k+1) k i j
  | .backward => link k start i j + link (k+1) k i j

def tail (t : Tip) (a b i j : ℕ) : ℤ :=
  let c := b+1
  match t with
  | .out => link a b i j + link a c i j
  | .outIn => link a b i j + link c a i j
  | .inOut => link b a i j + link a c i j
  | .inward => link b a i j + link c a i j
  | .cycle => link a b i j + link c a i j + link b c i j + link c (b+2) i j + link (b+2) b i j

def matrix (h : Head) (s : Stem) (t : Tip) : Mat (size h s t) := fun i j =>
  head h i.val j.val + stem s (next h) i.val j.val + tail t (top h s) (tip h s) i.val j.val

def slots (h : Head) (s : Stem) (t : Tip) : Finset (Fin (size h s t)) :=
  Finset.univ.filter fun i =>
    (h ≠ .double ∧ i.val = 3) ∨ (s.extra = 2 ∧ i.val = next h) ∨ (t = .cycle ∧ i.val = tip h s + 2)

/-- Two spikes on the same edge of a mixed cycle. The complementary
path has an internal turn; all orientations with both signs are allowed. -/
def twin : Mat 5 := fun i j => head .mixed i.val j.val + link 1 4 i.val j.val + link 4 0 i.val j.val

/-- Single-input exclusion predicate. `Stretch` requires no extra edges
on the indicated vertex subset, and imposes no condition outside it. -/
def Forbidden {n : ℕ} (B : Mat n) : Prop :=
  (∃ h s t, Stretch B (matrix h s t) (slots h s t)) ∨ Stretch B twin {3}

/-- Two different transitive triangles. The distinguished vertex
need not be the source of the second one. -/
theorem split_triangles {n : ℕ} {B : Mat n} (sk : IsSkew B) {a b c i j k : Fin n}
    (t : 0 < B a b ∧ 0 < B b c ∧ 0 < B a c) (u : 0 < B i j ∧ 0 < B j k ∧ 0 < B i k)
    (diff : (i ≠ a ∧ i ≠ b ∧ i ≠ c) ∨ (a ≠ i ∧ a ≠ j ∧ a ≠ k)) : Outside B := by
  rcases diff with h|h
  · exact outside_two_triangles sk t u h
  · exact outside_two_triangles sk u t h
end Patterns
end QuiverMutation.Seven
