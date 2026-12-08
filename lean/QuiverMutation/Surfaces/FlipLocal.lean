import QuiverMutation.Tang.GMat

/-!
# The local identity behind "flips = mutations" (SURF, milestone M2)

A finite model of the quadrilateral of a flip ([FST, Prop 4.8]).  Positions `0 … 5` stand for the darts
`e1, x1, y1, e2, x2, y2` (`x_i = σ e_i`, `y_i = σ² e_i`, `e2 = α e1`).  Before the flip the triangles are
`(0,1,2)`, `(3,4,5)` (successor `oldSucc`), after it `(0,2,4)`, `(3,5,1)` (successor `newSucc`).
A *pattern* records which of the four sides `1,2,4,5` are glued to each other (six Booleans forming a partial
matching).  A *trace* of an arc is the set of positions carrying it; the *kind* of an arc `a ≠ k` is the pair
(trace of `π_T(a)`, trace of `π_{T'}(a)`).  `local_identity` checks, for every pattern and every two kinds, the
mutation rule on the local contributions (`decide`).  The script `surf/scripts/flip_local_check.py` performs the
same check in Python.
-/

namespace QuiverMutation.Surfaces.FlipLocal

open QuiverMutation

/-- Successor before the flip: `e1 → x1 → y1 → e1`, `e2 → x2 → y2 → e2`. -/
def oldSucc (u : Fin 6) : Fin 6 := ![1, 2, 0, 4, 5, 3] u

/-- Successor after the flip: `e1 → y1 → x2 → e1`, `e2 → y2 → x1 → e2`. -/
def newSucc (u : Fin 6) : Fin 6 := ![2, 3, 4, 5, 0, 1] u

/-- The six Booleans of a pattern: `g12 g14 g15 g24 g25 g45`, `gij` = sides `i` and `j` are glued. -/
structure Pat where
  g12 : Bool
  g14 : Bool
  g15 : Bool
  g24 : Bool
  g25 : Bool
  g45 : Bool
deriving DecidableEq

/-- A pattern is a partial matching. -/
def Pat.valid (b : Pat) : Bool :=
  !(b.g12 && (b.g14 || b.g15 || b.g24 || b.g25)) && !(b.g14 && (b.g15 || b.g24 || b.g45)) &&
  !(b.g15 && (b.g25 || b.g45)) && !(b.g24 && (b.g25 || b.g45)) && !(b.g25 && b.g45)

/-- Old self-folded flags: triangle `(0,1,2)` iff `g12`, triangle `(3,4,5)` iff `g45`. -/
def oldSF (b : Pat) (u : Fin 6) : Bool := ![b.g12, b.g12, b.g12, b.g45, b.g45, b.g45] u

/-- New self-folded flags: triangle `(0,2,4)` iff `g24`, triangle `(3,5,1)` iff `g15`. -/
def newSF (b : Pat) (u : Fin 6) : Bool := ![b.g24, b.g15, b.g24, b.g15, b.g24, b.g15] u

/-- Indicator of a set of positions. -/
def ind (P : Finset (Fin 6)) (u : Fin 6) : ℤ := if u ∈ P then 1 else 0

/-- Local contribution of the two triangles of the quadrilateral to `B a b`. -/
def L (succ : Fin 6 → Fin 6) (sf : Fin 6 → Bool) (P Q : Finset (Fin 6)) : ℤ :=
  ∑ u : Fin 6, if sf u then 0 else ind P u * ind Q (succ u) - ind Q u * ind P (succ u)

/-- The trace of the flipped arc. -/
def K : Finset (Fin 6) := {0, 3}

def unm1 (b : Pat) : Bool := !(b.g12 || b.g14 || b.g15)
def unm2 (b : Pat) : Bool := !(b.g12 || b.g24 || b.g25)
def unm4 (b : Pat) : Bool := !(b.g14 || b.g24 || b.g45)
def unm5 (b : Pat) : Bool := !(b.g15 || b.g25 || b.g45)

/-- Possible traces of arcs: `∅`, `K`, an unmatched side, or a matched pair of sides. -/
def blocks (b : Pat) : List (Finset (Fin 6)) :=
  [∅, K] ++ (if unm1 b then [{1}] else []) ++ (if unm2 b then [{2}] else []) ++
    (if unm4 b then [{4}] else []) ++ (if unm5 b then [{5}] else []) ++
    (if b.g12 then [{1, 2}] else []) ++ (if b.g14 then [{1, 4}] else []) ++
    (if b.g15 then [{1, 5}] else []) ++ (if b.g24 then [{2, 4}] else []) ++
    (if b.g25 then [{2, 5}] else []) ++ (if b.g45 then [{4, 5}] else [])

/-- A trace is a self-folded pair (old or new). -/
def isSFPair (b : Pat) (P : Finset (Fin 6)) : Bool :=
  (b.g12 && P == {1, 2}) || (b.g45 && P == {4, 5}) || (b.g24 && P == {2, 4}) || (b.g15 && P == {1, 5})

/-- Kinds of arcs `a ≠ k`: (trace of `π_T a`, trace of `π_{T'} a`). -/
def kinds (b : Pat) : List (Finset (Fin 6) × Finset (Fin 6)) :=
  ((blocks b).filter (fun P => P != K && !isSFPair b P)).map (fun P => (P, P)) ++
    (if b.g12 then [(K, {1, 2})] else []) ++ (if b.g45 then [(K, {4, 5})] else []) ++
    (if b.g24 then [({2, 4}, K)] else []) ++ (if b.g15 then [({1, 5}, K)] else [])

/-- The mutation rule for the local contributions. -/
def Ident (b : Pat) (X Y : Finset (Fin 6) × Finset (Fin 6)) : Prop :=
  L newSucc (newSF b) X.2 Y.2 - L oldSucc (oldSF b) X.1 Y.1 =
      pos (L oldSucc (oldSF b) X.1 K) * pos (L oldSucc (oldSF b) K Y.1) -
        pos (-L oldSucc (oldSF b) X.1 K) * pos (-L oldSucc (oldSF b) K Y.1) ∧
    L newSucc (newSF b) K X.2 = -L oldSucc (oldSF b) K X.1 ∧
    L newSucc (newSF b) X.2 K = -L oldSucc (oldSF b) X.1 K

instance (b : Pat) (X Y : Finset (Fin 6) × Finset (Fin 6)) : Decidable (Ident b X Y) := by
  unfold Ident; infer_instance

set_option maxRecDepth 100000 in
/-- The local identity, checked over all patterns and kinds. -/
theorem local_identity : ∀ b : Pat, b.valid = true → ∀ X ∈ kinds b, ∀ Y ∈ kinds b, Ident b X Y := by
  intro b
  cases b with
  | mk g12 g14 g15 g24 g25 g45 =>
    revert g12 g14 g15 g24 g25 g45
    decide +kernel

/-! ### Traces and `π` in the model -/

/-- `alphaRel b u v`: position `u` is glued to position `v` (`0 ↔ 3` always; sides according to `b`). -/
def alphaRel (b : Pat) (u v : Fin 6) : Bool :=
  match u, v with
  | 0, 3 => true | 3, 0 => true
  | 1, 2 => b.g12 | 2, 1 => b.g12 | 1, 4 => b.g14 | 4, 1 => b.g14 | 1, 5 => b.g15 | 5, 1 => b.g15
  | 2, 4 => b.g24 | 4, 2 => b.g24 | 2, 5 => b.g25 | 5, 2 => b.g25 | 4, 5 => b.g45 | 5, 4 => b.g45
  | _, _ => false

/-- `u` is a side glued to no other position. -/
def unmatched (b : Pat) (v : Fin 6) : Bool := !(alphaRel b v 0 || alphaRel b v 1 || alphaRel b v 2 ||
  alphaRel b v 3 || alphaRel b v 4 || alphaRel b v 5)

/-- The trace of the arc of position `w`. -/
def traceOfPos (b : Pat) (w : Fin 6) : Finset (Fin 6) := insert w (Finset.univ.filter (fun v => alphaRel b w v))

/-- The position of the side `π_T` assigns to the arc of position `u`, before the flip. -/
def piOld (b : Pat) (u : Fin 6) : Fin 6 :=
  if alphaRel b u (oldSucc u) then oldSucc (oldSucc u)
  else if alphaRel b u (oldSucc (oldSucc u)) then oldSucc u else u

/-- The same after the flip. -/
def piNew (b : Pat) (u : Fin 6) : Fin 6 :=
  if alphaRel b u (newSucc u) then newSucc (newSucc u)
  else if alphaRel b u (newSucc (newSucc u)) then newSucc u else u

def isSide (u : Fin 6) : Bool := u == 1 || u == 2 || u == 4 || u == 5

set_option maxRecDepth 100000 in
/-- Kinds of arcs whose representative dart lies on a side of the quadrilateral. -/
theorem side_kinds : ∀ b : Pat, b.valid = true → ∀ u : Fin 6, isSide u = true →
    (piOld b u = u ∨ piOld b u = 0 ∨ piOld b u = 3) ∧ (piNew b u = u ∨ piNew b u = 0 ∨ piNew b u = 3) ∧
    (piOld b u ≠ piNew b u → unmatched b u = false) ∧
    (traceOfPos b (piOld b u), traceOfPos b (piNew b u)) ∈ kinds b := by
  intro b
  cases b with
  | mk g12 g14 g15 g24 g25 g45 =>
    revert g12 g14 g15 g24 g25 g45
    decide +kernel

set_option maxRecDepth 100000 in
/-- Kinds of arcs whose representative dart lies outside the quadrilateral. -/
theorem outer_kinds : ∀ b : Pat, b.valid = true →
    (∅, ∅) ∈ kinds b ∧ ∀ v : Fin 6, unmatched b v = true → ({v}, {v}) ∈ kinds b := by
  intro b
  cases b with
  | mk g12 g14 g15 g24 g25 g45 =>
    revert g12 g14 g15 g24 g25 g45
    decide +kernel

/-- The trace of the flipped arc. -/
theorem traceOfPos_zero (b : Pat) : traceOfPos b 0 = K := by
  cases b with
  | mk g12 g14 g15 g24 g25 g45 =>
    revert g12 g14 g15 g24 g25 g45
    decide +kernel

theorem unmatched_zero (b : Pat) : unmatched b 0 = false := by cases b; rfl

theorem unmatched_three (b : Pat) : unmatched b 3 = false := by cases b; rfl

theorem alphaRel_self (b : Pat) (u : Fin 6) : alphaRel b u u = false := by
  cases b; fin_cases u <;> rfl

theorem alphaRel_comm (b : Pat) (u v : Fin 6) : alphaRel b u v = alphaRel b v u := by
  cases b; fin_cases u <;> fin_cases v <;> rfl

end QuiverMutation.Surfaces.FlipLocal
