import QuiverMutation.TLPSurf.PolyMut

/-!
# Affine type A: triangulations of the annulus cut along a bridge (TLPSURF4, M3 model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of affine type A".

**Model.** The annulus has `p ≥ 1` marked points on the outer and `q ≥ 1` on the inner boundary. A
triangulation contains a bridging arc `c` (the *cut*); cutting along `c` gives a convex polygon with
`N = p + q + 2` vertices in boundary order: `0, …, p` are the outer points `x₀, …, x₀ + p` (read along
the outer boundary in the universal cover), `p + 1, …, p + q + 1` are the inner points
`y₀ + q, …, y₀` (read backwards), and the two copies of `c` are the sides `s₁ = (0, p+q+1)` and
`s₂ = (p, p+1)`. The other labels are the diagonals of a triangulation of this polygon
(`AnnTri p q c T`: labels `Fin (m+1)`, `T c = s₁`, `T ∘ c.succAbove` a type A triangulation).

* `phi E x y`: the signed arrow count between two chords (`ab → ac → bc → ab` in each face).
* `annB p q c T`: **the signed adjacency matrix** of the annulus triangulation: the sum over the
  chords of both labels (two chords for `c`).
* Kinds of chords: bridges `IsBr` (one outer and one inner end), outer peripheral arcs `IsOut`,
  inner peripheral arcs `IsIn`.
* `gP p T`: **the reference degrees of [P10]**: `0` on the core arrows between bridges, `1` on the
  arrow `v → A` from a bridge to a sector base and `0` on `A → u`, and the ordinary type A degrees
  (`1` on `bc → ab`, i.e. when the first coordinate decreases) between peripheral arcs.
* `Test p q T H`: the three conditions of [P10]: spread at most one, peripheral heights at most
  bridge heights, equal peripheral heights on each boundary with at least four marked points.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m : ℕ}

/-- The signed number of arrows from the chord `x` to the chord `y` in the faces of a triangulation
with edge predicate `E`. -/
noncomputable def phi (E : ℕ × ℕ → Prop) (x y : ℕ × ℕ) : ℤ := ind (ArrE E x y) - ind (ArrE E y x)

lemma phi_anti (E : ℕ × ℕ → Prop) (x y : ℕ × ℕ) : phi E x y = -phi E y x := by
  unfold phi; ring

lemma phi_self (E : ℕ × ℕ → Prop) (x : ℕ × ℕ) : phi E x x = 0 := by
  unfold phi; ring

/-- **A labelled triangulation of the annulus cut along the bridge `c`** (outer boundary with `p`,
inner boundary with `q` marked points): `T c` is the side `(0, p+q+1)` of the cut polygon (its
second copy is the side `(p, p+1)`), and the other labels form a triangulation of the polygon. -/
structure AnnTri (p q : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) : Prop where
  hp : 1 ≤ p
  hq : 1 ≤ q
  cut : T c = (0, p + q + 1)
  tri : IsTri (p + q + 2) (T ∘ c.succAbove)

/-- The edges of the cut polygon: its sides and the chords of the labels other than the cut. -/
def AE (p q : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) : ℕ × ℕ → Prop :=
  Edge (p + q + 2) (T ∘ c.succAbove)

/-- **The signed adjacency matrix of an annulus triangulation**: arrows between the chords of the
labels in the faces of the cut polygon; the cut `c` sits on the two sides `(0, p+q+1)`, `(p, p+1)`. -/
noncomputable def annB (p q : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) : Mat (m + 1) :=
  fun i j =>
    if i = c then (if j = c then 0 else
      phi (AE p q c T) (0, p + q + 1) (T j) + phi (AE p q c T) (p, p + 1) (T j))
    else if j = c then phi (AE p q c T) (T i) (0, p + q + 1) + phi (AE p q c T) (T i) (p, p + 1)
    else phi (AE p q c T) (T i) (T j)

/-- A bridging chord: one end outer (`≤ p`), the other inner (`> p`). -/
def IsBr (p : ℕ) (x : ℕ × ℕ) : Prop := x.1 ≤ p ∧ p < x.2

/-- An outer peripheral chord. -/
def IsOut (p : ℕ) (x : ℕ × ℕ) : Prop := x.2 ≤ p

/-- An inner peripheral chord. -/
def IsIn (p : ℕ) (x : ℕ × ℕ) : Prop := p < x.1

/-- **The reference degrees of [P10]**: `1` from a bridge to a peripheral arc (`v → A`), `0` from a
peripheral arc to a bridge and between bridges, the ordinary type A degree between peripheral arcs. -/
noncomputable def gP (p : ℕ) (T : Fin (m + 1) → ℕ × ℕ) (i j : Fin (m + 1)) : ℤ :=
  if IsBr p (T i) then (if IsBr p (T j) then 0 else 1)
  else if IsBr p (T j) then 0 else (if (T j).1 < (T i).1 then 1 else 0)

/-- **The test of [P10]** on heights `H`. -/
structure Test (p q : ℕ) (T : Fin (m + 1) → ℕ × ℕ) (H : Fin (m + 1) → ℤ) : Prop where
  spread : ∀ i j, H i - H j ≤ 1
  per_le : ∀ i j, ¬ IsBr p (T i) → IsBr p (T j) → H i ≤ H j
  outer : 4 ≤ p → ∀ i j, IsOut p (T i) → IsOut p (T j) → H i = H j
  inner : 4 ≤ q → ∀ i j, IsIn p (T i) → IsIn p (T j) → H i = H j

/-! ### Basic facts -/

theorem annB_isSkew (p q : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) :
    IsSkew (annB p q c T) := by
  intro i j
  unfold annB
  by_cases hi : i = c <;> by_cases hj : j = c
  · subst hi; subst hj; simp
  · simp only [hi, hj, if_true, if_false]; rw [phi_anti _ (T j), phi_anti _ (T j)]; ring
  · simp only [hi, hj, if_true, if_false]; rw [phi_anti _ (T i), phi_anti _ (T i)]; ring
  · simp only [hi, hj, if_false]; rw [phi_anti]

lemma annB_self (p q : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) (i : Fin (m + 1)) :
    annB p q c T i i = 0 := by
  have := annB_isSkew p q c T i i; omega

lemma annB_cut_row {p q : ℕ} {c : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) {j : Fin (m + 1)}
    (hj : j ≠ c) : annB p q c T c j =
      phi (AE p q c T) (0, p + q + 1) (T j) + phi (AE p q c T) (p, p + 1) (T j) := by
  unfold annB; rw [if_pos rfl, if_neg hj]

lemma annB_cut_col {p q : ℕ} {c : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) {i : Fin (m + 1)}
    (hi : i ≠ c) : annB p q c T i c =
      phi (AE p q c T) (T i) (0, p + q + 1) + phi (AE p q c T) (T i) (p, p + 1) := by
  unfold annB; rw [if_neg hi, if_pos rfl]

lemma annB_off {p q : ℕ} {c : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) {i j : Fin (m + 1)}
    (hi : i ≠ c) (hj : j ≠ c) : annB p q c T i j = phi (AE p q c T) (T i) (T j) := by
  unfold annB; rw [if_neg hi, if_neg hj]

lemma exists_pre {c i : Fin (m + 1)} (h : i ≠ c) : ∃ i', c.succAbove i' = i :=
  Fin.exists_succAbove_eq h

section Tri

variable {p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
include hT

lemma AnnTri.diag {i : Fin (m + 1)} (hi : i ≠ c) : IsDiag (p + q + 2) (T i) := by
  obtain ⟨i', rfl⟩ := exists_pre hi
  exact hT.tri.diag i'

lemma AnnTri.lt {i : Fin (m + 1)} (hi : i ≠ c) : (T i).1 + 2 ≤ (T i).2 ∧ (T i).2 < p + q + 2 ∧
    ¬ ((T i).1 = 0 ∧ (T i).2 = p + q + 1) := by
  have := hT.diag hi; unfold IsDiag at this; omega

lemma AnnTri.lt' (i : Fin (m + 1)) : (T i).1 < (T i).2 ∧ (T i).2 < p + q + 2 := by
  by_cases hi : i = c
  · subst hi; rw [hT.cut]; simp only; have := hT.hp; omega
  · have := hT.lt hi; omega

lemma AnnTri.edge {i : Fin (m + 1)} (hi : i ≠ c) : AE p q c T (T i) := by
  obtain ⟨i', rfl⟩ := exists_pre hi
  exact Or.inr ⟨i', rfl⟩

lemma AnnTri.edge_s1 : AE p q c T (0, p + q + 1) :=
  Or.inl ⟨show 0 < p + q + 1 by omega, show p + q + 1 < p + q + 2 by omega, Or.inr ⟨rfl, rfl⟩⟩

lemma AnnTri.edge_s2 : AE p q c T (p, p + 1) :=
  Or.inl ⟨show p < p + 1 by omega, show p + 1 < p + q + 2 by have := hT.hq; omega, Or.inl rfl⟩

lemma AnnTri.edge_cut : AE p q c T (T c) := by rw [hT.cut]; exact hT.edge_s1

lemma AnnTri.edge' (i : Fin (m + 1)) : AE p q c T (T i) := by
  by_cases hi : i = c
  · subst hi; exact hT.edge_cut
  · exact hT.edge hi

lemma AnnTri.inj {i j : Fin (m + 1)} (hi : i ≠ c) (hj : j ≠ c) (e : T i = T j) : i = j := by
  obtain ⟨i', rfl⟩ := exists_pre hi
  obtain ⟨j', rfl⟩ := exists_pre hj
  have := hT.tri.inj (a₁ := i') (a₂ := j') e
  rw [this]

/-- Distinct labels have distinct chords (the cut is a side). -/
lemma AnnTri.inj' {i j : Fin (m + 1)} (e : T i = T j) : i = j := by
  by_cases hi : i = c <;> by_cases hj : j = c
  · rw [hi, hj]
  · subst hi; have := hT.lt hj; rw [← e, hT.cut] at this; simp at this
  · subst hj; have := hT.lt hi; rw [e, hT.cut] at this; simp at this
  · exact hT.inj hi hj e

lemma AnnTri.ne_s2 (i : Fin (m + 1)) : T i ≠ (p, p + 1) := by
  intro e
  by_cases hi : i = c
  · subst hi; rw [hT.cut] at e; simp only [Prod.mk.injEq] at e; have := hT.hp; omega
  · have := hT.lt hi; rw [e] at this; simp at this

lemma AnnTri.ne_s1 {i : Fin (m + 1)} (hi : i ≠ c) : T i ≠ (0, p + q + 1) := by
  intro e; have := hT.lt hi; rw [e] at this; simp at this

/-- Edges never cross. -/
lemma AnnTri.noncross {z w : ℕ × ℕ} (hz : AE p q c T z) (hw : AE p q c T w) : ¬ Cross z w :=
  edge_noncross hT.tri hz hw

lemma AnnTri.edge_lt {z : ℕ × ℕ} (hz : AE p q c T z) : z.1 < z.2 ∧ z.2 < p + q + 2 :=
  hz.lt hT.tri

/-- An edge that is a diagonal is a label other than the cut. -/
lemma AnnTri.label_of_edge {z : ℕ × ℕ} (hz : AE p q c T z) (h2 : z.1 + 2 ≤ z.2)
    (h3 : ¬ (z.1 = 0 ∧ z.2 = p + q + 1)) : ∃ i, i ≠ c ∧ T i = z := by
  rcases hz with h | ⟨i', rfl⟩
  · unfold IsSide at h; omega
  · exact ⟨c.succAbove i', Fin.succAbove_ne c i', rfl⟩

/-- An edge is a side of the polygon or the chord of a label. -/
lemma AnnTri.side_or_label {z : ℕ × ℕ} (hz : AE p q c T z) :
    IsSide (p + q + 2) z ∨ ∃ i, i ≠ c ∧ T i = z := by
  rcases hz with h | ⟨i', rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨c.succAbove i', Fin.succAbove_ne c i', rfl⟩

/-- Every chord of a label is a bridge, an outer or an inner peripheral arc. -/
lemma AnnTri.kind (i : Fin (m + 1)) :
    (IsBr p (T i) ∧ ¬ IsOut p (T i) ∧ ¬ IsIn p (T i)) ∨
    (¬ IsBr p (T i) ∧ IsOut p (T i) ∧ ¬ IsIn p (T i)) ∨
    (¬ IsBr p (T i) ∧ ¬ IsOut p (T i) ∧ IsIn p (T i)) := by
  have := hT.lt' i
  unfold IsBr IsOut IsIn; omega

lemma AnnTri.br_cut : IsBr p (T c) := by
  rw [hT.cut]; unfold IsBr; simp only; omega

end Tri

end QuiverMutation.TLP.Annulus
