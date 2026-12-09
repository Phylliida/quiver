import QuiverMutation.FeST.Blocks

/-!
# Puzzle pieces of the blocks (SURF3, FeST part (1b))

[FST, proof of Thm 13.3, second half]: "each block corresponds to (a piece of) a triangulated bordered surface in
which the signed adjacencies are described by the arrows in the block, and whose exposed sides are precisely the
outlets."  Darts of the piece of a block of type `t`: `Fin (3 * ntri t)`, dart `3q + r` = side `r` of triangle
`q`, `pσ` = clockwise successor.  Triangle `0` is the outer triangle; triangles `1, 2` are self-folded.

* I: outer triangle (v0, v1, boundary); II: (v0, v1, v2); pt: (v0, boundary, boundary);
* IIIa: outer (ℓ = v1, v0, boundary), self-folded (glued to ℓ, radius v2 folded);
* IIIb: outer (v0, ℓ = v1, boundary), self-folded with radius v2;
* IV: outer (v0, v1, ℓ = v2), self-folded with radius v3;
* V: outer (v0, ℓ₁ = v1, ℓ₂ = v3), self-folded triangles with radii v2 (at ℓ₁) and v4 (at ℓ₂).

`home i` is the dart carrying vertex `i` (outlets: an exposed side; dead ends: an internally glued side),
`loopOf i` is `π(i)` (the loop enclosing the radius `i`, and `i` otherwise).  All facts are checked by `decide`.
-/

namespace QuiverMutation.FeST

namespace BType

/-- Number of triangles of the piece. -/
def ntri : BType → ℕ
  | .I => 1 | .II => 1 | .pt => 1 | .IIIa => 2 | .IIIb => 2 | .IV => 2 | .V => 3

/-- Darts of the piece. -/
abbrev PD (t : BType) := Fin (3 * t.ntri)

/-- Clockwise successor inside a triangle. -/
def pσ (t : BType) (n : t.PD) : t.PD :=
  ⟨3 * (n.1 / 3) + (n.1 % 3 + 1) % 3, by have := n.2; omega⟩

def pαL : BType → List ℕ
  | .I => [0, 1, 2] | .II => [0, 1, 2] | .pt => [0, 1, 2]
  | .IIIa => [3, 1, 2, 0, 5, 4] | .IIIb => [0, 3, 2, 1, 5, 4] | .IV => [0, 1, 3, 2, 5, 4]
  | .V => [0, 3, 6, 1, 5, 4, 2, 8, 7]

/-- Internal gluing of the piece (exposed sides and boundary are fixed). -/
def pα (t : BType) (n : t.PD) : t.PD :=
  if h : (t.pαL.getD n.1 n.1) < 3 * t.ntri then ⟨_, h⟩ else n

def homeL : BType → List ℕ
  | .I => [0, 1] | .II => [0, 1, 2] | .pt => [0] | .IIIa => [1, 0, 4] | .IIIb => [0, 1, 4]
  | .IV => [0, 1, 2, 4] | .V => [0, 1, 4, 2, 7]

/-- The dart carrying a block vertex. -/
def home (t : BType) (i : Fin t.size) : t.PD :=
  if h : (t.homeL.getD i.1 0) < 3 * t.ntri then ⟨_, h⟩ else ⟨0, by cases t <;> decide⟩

def loopL : BType → List ℕ
  | .IIIa => [0, 1, 1] | .IIIb => [0, 1, 1] | .IV => [0, 1, 2, 2] | .V => [0, 1, 1, 3, 3]
  | _ => []

/-- `π` on block vertices: a radius goes to the enclosing loop. -/
def loopOf (t : BType) (i : Fin t.size) : Fin t.size :=
  if h : (t.loopL.getD i.1 i.1) < t.size then ⟨_, h⟩ else i

/-- The block vertex carried by a dart (`none` for boundary sides). -/
def vloc (t : BType) (n : t.PD) : Option (Fin t.size) :=
  (List.finRange t.size).find? (fun i => t.home i == n || (!t.outlet i && t.pα (t.home i) == n))

/-- Local self-folded triangles. -/
def pSF (t : BType) (n : t.PD) : Prop :=
  t.pα n = t.pσ n ∨ t.pα (t.pσ n) = t.pσ (t.pσ n) ∨ t.pα (t.pσ (t.pσ n)) = n

instance (t : BType) (n : t.PD) : Decidable (t.pSF n) := by unfold pSF; infer_instance

/-- Local `π` on darts. -/
def lpi (t : BType) (n : t.PD) : Option (Fin t.size) :=
  if t.pα n = t.pσ n then t.vloc (t.pσ (t.pσ n))
  else if t.pα n = t.pσ (t.pσ n) then t.vloc (t.pσ n) else t.vloc n

/-! ### Checked facts -/

theorem pσ3 : ∀ t : BType, ∀ n : t.PD, t.pσ (t.pσ (t.pσ n)) = n := by decide
theorem pσne : ∀ t : BType, ∀ n : t.PD, t.pσ n ≠ n := by decide
theorem pα2 : ∀ t : BType, ∀ n : t.PD, t.pα (t.pα n) = n := by decide
theorem home_inj : ∀ t : BType, ∀ i j : Fin t.size, t.home i = t.home j → i = j := by decide
theorem pα_home_out : ∀ t : BType, ∀ i : Fin t.size, t.outlet i = true → t.pα (t.home i) = t.home i := by decide
theorem pα_home_dead : ∀ t : BType, ∀ i : Fin t.size, t.outlet i = false → t.pα (t.home i) ≠ t.home i := by
  decide
theorem vloc_iff : ∀ t : BType, ∀ n : t.PD, ∀ i : Fin t.size,
    t.vloc n = some i ↔ (n = t.home i ∨ (t.outlet i = false ∧ n = t.pα (t.home i))) := by decide
theorem vloc_none : ∀ t : BType, ∀ n : t.PD, t.vloc n = none → t.pα n = n := by decide
theorem vloc_pα : ∀ t : BType, ∀ n : t.PD, (∀ i, t.vloc n = some i → t.outlet i = false) →
    t.vloc (t.pα n) = t.vloc n := by decide
theorem loopOf_out : ∀ t : BType, ∀ i : Fin t.size, t.outlet i = true → t.loopOf i = i := by decide
theorem lpi_home : ∀ t : BType, ∀ i : Fin t.size, t.lpi (t.home i) = some (t.loopOf i) := by decide
theorem loopOf_dead : ∀ t : BType, ∀ i : Fin t.size, t.loopOf i ≠ i → t.outlet (t.loopOf i) = false := by
  decide
theorem loopOf_loopOf : ∀ t : BType, ∀ i : Fin t.size, t.loopOf (t.loopOf i) = t.loopOf i := by decide

/-- The local signed adjacency of the piece is the block matrix. -/
theorem piece_mat : ∀ t : BType, ∀ i j : Fin t.size,
    (∑ n : t.PD, if t.pSF n then 0 else
      ((if t.vloc n = some (t.loopOf i) then 1 else 0) * (if t.vloc (t.pσ n) = some (t.loopOf j) then 1 else 0) -
       (if t.vloc n = some (t.loopOf j) then 1 else 0) * (if t.vloc (t.pσ n) = some (t.loopOf i) then 1 else 0)
        : ℤ)) = t.mat i j := by decide

/-- Bounded reachability of dart `0` inside a piece, using `pσ` and the internal gluing at non-exposed darts. -/
def reachB (t : BType) : ℕ → t.PD → Bool
  | 0, n => n.1 == 0
  | s + 1, n => n.1 == 0 || t.reachB s (t.pσ n) ||
      (decide (∀ i, t.vloc n = some i → t.outlet i = false) && t.reachB s (t.pα n))

theorem reach_all : ∀ t : BType, ∀ n : t.PD, t.reachB 6 n = true := by decide

theorem home_zero : ∀ t : BType, ∃ i : Fin t.size, (t.home i).1 = 0 := by decide

end BType

end QuiverMutation.FeST
