import QuiverMutation.FeST.Blocks

/-!
# The block decomposition of one triangle's contribution (SURF3, FeST part (1a))

A non-self-folded triangle of an ideal triangulation contributes to `B(T)` the *cyclic tripartite* matrix
`T(F₀, F₁, F₂)`: an arrow from every vertex of `F_i` to every vertex of `F_{i+1}` (indices mod 3), where `F_i` is
the set of arcs `a` with `π_T(a)` equal to the `i`-th side ([FST, Def 4.1]); `|F_i| ≤ 2` (the side itself and
the radius of a self-folded triangle it encloses).  We write `T` as a sum of blocks, uniformly in the size
pattern `s = (|F₀|, |F₁|, |F₂|)` ([FST, proof of Thm 13.3]):
`(1,1,1)` II, `(1,1,0)` I, `(2,1,0)` IIIa, `(1,2,0)` IIIb, `(2,1,1)` IV, `(2,2,1)` V, `(2,2,0)` four I,
`(2,2,2)` four II (the exceptional triangulation of the 4-punctured sphere), `(1,0,0)`, `(2,0,0)` single
vertices, and rotations.  All facts about the table are checked by `decide`.

Local vertices: `LW = Fin 3 × Fin 2`, `(i, a)` = the `a`-th element of `F_i` (used iff `a < s i`).
-/

namespace QuiverMutation.FeST

/-- Local vertices of a triangle: fibre index and slot. -/
abbrev LW := Fin 3 × Fin 2

/-- Size patterns. -/
abbrev Pat := Fin 3 → Fin 3

/-- The local vertex `w` is used in the pattern `s`. -/
def used (s : Pat) (w : LW) : Bool := decide (w.2.1 < (s w.1).1)

/-- The cyclic tripartite matrix of the pattern `s`. -/
def triMat (s : Pat) : Matrix LW LW ℤ := fun x y =>
  if used s x && used s y then (if y.1 = x.1 + 1 then 1 else if x.1 = y.1 + 1 then -1 else 0) else 0

/-- Rotation of local vertices. -/
def rotW (r : Fin 3) (w : LW) : LW := (w.1 + r, w.2)

lemma rotW_injective (r : Fin 3) : Function.Injective (rotW r) := by
  intro a b h
  simp only [rotW, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

/-- The table for canonical patterns. -/
def canon (s0 s1 s2 : ℕ) : Option (List (BlockEmb LW)) :=
  match s0, s1, s2 with
  | 0, 0, 0 => some []
  | 1, 0, 0 => some [⟨.pt, ![(0, 0)], by decide⟩]
  | 2, 0, 0 => some [⟨.pt, ![(0, 0)], by decide⟩, ⟨.pt, ![(0, 1)], by decide⟩]
  | 1, 1, 0 => some [⟨.I, ![(0, 0), (1, 0)], by decide⟩]
  | 2, 1, 0 => some [⟨.IIIa, ![(1, 0), (0, 0), (0, 1)], by decide⟩]
  | 1, 2, 0 => some [⟨.IIIb, ![(0, 0), (1, 0), (1, 1)], by decide⟩]
  | 2, 2, 0 => some [⟨.I, ![(0, 0), (1, 0)], by decide⟩, ⟨.I, ![(0, 0), (1, 1)], by decide⟩,
      ⟨.I, ![(0, 1), (1, 0)], by decide⟩, ⟨.I, ![(0, 1), (1, 1)], by decide⟩]
  | 1, 1, 1 => some [⟨.II, ![(0, 0), (1, 0), (2, 0)], by decide⟩]
  | 2, 1, 1 => some [⟨.IV, ![(1, 0), (2, 0), (0, 0), (0, 1)], by decide⟩]
  | 2, 2, 1 => some [⟨.V, ![(2, 0), (0, 0), (0, 1), (1, 0), (1, 1)], by decide⟩]
  | 2, 2, 2 => some [⟨.II, ![(0, 0), (1, 0), (2, 0)], by decide⟩, ⟨.II, ![(0, 0), (1, 1), (2, 1)], by decide⟩,
      ⟨.II, ![(0, 1), (1, 0), (2, 1)], by decide⟩, ⟨.II, ![(0, 1), (1, 1), (2, 0)], by decide⟩]
  | _, _, _ => none

/-- The table for an arbitrary pattern: rotate to a canonical one. -/
def tab (s : Pat) : List (BlockEmb LW) :=
  match canon (s 0) (s 1) (s 2) with
  | some L => L
  | none => match canon (s 1) (s 2) (s 0) with
    | some L => L.map (BlockEmb.map (rotW 1) (rotW_injective 1))
    | none => match canon (s 2) (s 0) (s 1) with
      | some L => L.map (BlockEmb.map (rotW 2) (rotW_injective 2))
      | none => []

/-- Occurrences of a list of embedded blocks. -/
abbrev LOcc (L : List (BlockEmb LW)) := Σ k : Fin L.length, Fin (L.get k).t.size

def lpos (L : List (BlockEmb LW)) (x : LOcc L) : LW := (L.get x.1).f x.2

def lout (L : List (BlockEmb LW)) (x : LOcc L) : Bool := (L.get x.1).t.outlet x.2

/-- Every block of the table uses only used local vertices. -/
theorem tab_used : ∀ s : Pat, ∀ x : LOcc (tab s), used s (lpos _ x) = true := by decide

/-- Occurrence conditions of a partial decomposition, for the table. -/
theorem tab_outl : ∀ s : Pat, ∀ x y : LOcc (tab s), lpos _ x = lpos _ y → x ≠ y →
    lout _ x = true ∧ lout _ y = true := by decide

theorem tab_three' : ∀ s : Pat, ∀ x y z : LOcc (tab s), lpos _ x = lpos _ y → lpos _ x = lpos _ z →
    x ≠ y → x ≠ z → y = z := by decide

theorem tab_three (s : Pat) (x y z : LOcc (tab s)) (h1 : lpos _ x = lpos _ y) (h2 : lpos _ x = lpos _ z) :
    x = y ∨ x = z ∨ y = z := by
  by_cases e1 : x = y
  · exact Or.inl e1
  · by_cases e2 : x = z
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr (tab_three' s x y z h1 h2 e1 e2))

/-- A vertex of a one-element fibre occurs exactly once, as an outlet. -/
theorem tab_single : ∀ s : Pat, ∀ x : LOcc (tab s), (s (lpos _ x).1).1 = 1 →
    lout _ x = true ∧ ∀ y : LOcc (tab s), lpos _ y = lpos _ x → y = x := by decide

/-- The table sums to the cyclic tripartite matrix. -/
theorem tab_mat : ∀ s : Pat, ∀ x y : LW, ((tab s).map (fun b => b.mat x y)).sum = triMat s x y := by decide

/-- Indicator of the `i`-th fibre. -/
def ind (s : Pat) (i : Fin 3) (w : LW) : ℤ := if used s w = true ∧ w.1 = i then 1 else 0

theorem triMat_eq : ∀ s : Pat, ∀ x y : LW,
    triMat s x y = ∑ i : Fin 3, (ind s i x * ind s (i + 1) y - ind s i y * ind s (i + 1) x) := by decide

/-- The table as a partial decomposition on the local vertices. -/
def tabP (s : Pat) : PDecomp LW := PDecomp.ofList (tab s) (tab_outl s) (tab_three s)

lemma tabP_mat (s : Pat) : (tabP s).mat = triMat s := by
  funext x y
  rw [tabP, PDecomp.ofList_mat, tab_mat]

variable {V : Type} [DecidableEq V]

/-- The decomposition of one triangle's contribution, with fibres enumerated by `g`. -/
def triDecomp (s : Pat) (g : LW → V) (hg : ∀ w w', used s w = true → used s w' = true → g w = g w' → w = w') :
    PDecomp V :=
  (tabP s).mapOn g (fun x y h => hg _ _ (tab_used s x) (tab_used s y) h)

/-- Rank-one matrices. -/
def r1 (p q : LW → ℤ) : Matrix LW LW ℤ := fun x y => p x * q y

/-- Number of local vertices of fibre `i` sent to `v`. -/
def fcnt (s : Pat) (g : LW → V) (i : Fin 3) (v : V) : ℤ := ∑ x, if g x = v then ind s i x else 0

lemma triDecomp_mat (s : Pat) (g : LW → V) (hg) (v w : V) :
    (triDecomp s g hg).mat v w =
      ∑ i : Fin 3, (fcnt s g i v * fcnt s g (i + 1) w - fcnt s g i w * fcnt s g (i + 1) v) := by
  rw [triDecomp, PDecomp.mapOn_mat, tabP_mat]
  have hT : triMat s = ∑ i : Fin 3, (r1 (ind s i) (ind s (i + 1)) - r1 (ind s (i + 1)) (ind s i)) := by
    funext x y
    rw [triMat_eq, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.sub_apply, r1]
    ring
  rw [hT, push_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [push_sub, Matrix.sub_apply]
  unfold r1
  rw [push_rank1, push_rank1]
  simp only [fcnt]
  ring

lemma triDecomp_pos (s : Pat) (g : LW → V) (hg) (x : (triDecomp s g hg).Occ) :
    (triDecomp s g hg).pos x = g (lpos (tab s) x) := rfl

lemma triDecomp_used (s : Pat) (g : LW → V) (hg) (x : (triDecomp s g hg).Occ) :
    used s (lpos (tab s) x) = true := tab_used s x

lemma triDecomp_single (s : Pat) (g : LW → V) (hg) (x : (triDecomp s g hg).Occ)
    (hx : (s (lpos (tab s) x).1).1 = 1) :
    (triDecomp s g hg).out x = true ∧
      ∀ y : (triDecomp s g hg).Occ, (triDecomp s g hg).pos y = (triDecomp s g hg).pos x → y = x := by
  refine ⟨(tab_single s x hx).1, fun y hy => (tab_single s x hx).2 y ?_⟩
  exact hg _ _ (tab_used s y) (tab_used s x) hy

end QuiverMutation.FeST
