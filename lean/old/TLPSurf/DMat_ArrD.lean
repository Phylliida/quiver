import QuiverMutation.TLPSurf.DModel
import QuiverMutation.TLPSurf.PolyMat

/-!
# The signed adjacency matrix of a tagged triangulation (TLPSURF, M2 model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees".

**Arrows as type A rules in the periodic polygon with vertex set `ℤ ∪ {∞}`** (`∞` the puncture).
Edges are the translates of the peripheral arcs, the boundary sides `(u, u+1)`, the spokes `(u, ∞)`
(spoke form) and, in the folded form at `a`, the base chords `(a + kn, a + (k+1)n)`. A label is
represented by the chord `(a, b)` (peripheral), `(a, ∞)` (radius, spoke form) or the base chord
`(a, a + n)` (radius, folded form). Type A rules (`a < b < c`, `c = ∞` allowed): `ab → ac` (third side
`bc` an edge), `ac → bc` (third side `ab`), `bc → ab` (third side `ac`). Then
`polyD n T i j = ind (Arr i j) - ind (Arr j i)`; this gives the spoke faces `ab → r_a → r_b → ab`, the
cancellation of the two opposite spoke arrows when there are exactly two spokes, and the folded faces
`ab → r_a^± → b(a+n) → ab` once per tag.

Only lifts with first coordinate `< 2n` occur in faces of numbered arcs, so shifts by `0` or `n`
suffice (`ArrD`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable (n : ℕ) {m : ℕ}

/-- `T` is folded at `a`: both tags of the radius at `a` are labels. -/
def Folded (T : Fin m → DArc) (a : ℕ) : Prop :=
  (∃ i, T i = ⟨a, a + n, false⟩) ∧ ∃ j, T j = ⟨a, a + n, true⟩

/-- `T` is in the folded form. -/
def IsFolded (T : Fin m → DArc) : Prop := ∃ a, Folded n T a

/-- Finite lifted chords `(u, v)` (`u < 2n`) that are edges: sides, translates of peripheral arcs,
and base chords in the folded form. -/
def EdgeD (T : Fin m → DArc) (u v : ℕ) : Prop :=
  v = u + 1 ∨
  (∃ i, ¬ IsRad n (T i) ∧ (((T i).a = u ∧ (T i).b = v) ∨ ((T i).a + n = u ∧ (T i).b + n = v))) ∨
  (v = u + n ∧ (Folded n T u ∨ (n ≤ u ∧ Folded n T (u - n))))

/-- Spoke at the lifted point `u` (`u < 2n`) in the spoke form. -/
def SpokeD (T : Fin m → DArc) (u : ℕ) : Prop :=
  ¬ IsFolded n T ∧ ∃ i, IsRad n (T i) ∧ ((T i).a = u ∨ (T i).a + n = u)

/-- A lifted chord: finite `(u, some v)` or a spoke `(u, none)` (second end at the puncture). -/
abbrev LChord := ℕ × Option ℕ

/-- The representative chord of a label, shifted by `s`. -/
noncomputable def lift (T : Fin m → DArc) (x : DArc) (s : ℕ) : LChord :=
  if IsRad n x ∧ ¬ IsFolded n T then (x.a + s, none) else (x.a + s, some (x.b + s))

/-- Type A face rules on lifted chords, with `none = ∞`. -/
def RuleD (T : Fin m → DArc) : LChord → LChord → Prop
  | (u1, some u2), (v1, some v2) =>
      (u1 = v1 ∧ u2 < v2 ∧ EdgeD n T u2 v2) ∨ (u2 = v2 ∧ u1 < v1 ∧ EdgeD n T u1 v1) ∨
      (u1 = v2 ∧ EdgeD n T v1 u2)
  | (u1, some u2), (v1, none) => u1 = v1 ∧ SpokeD n T u2
  | (u1, none), (v1, none) => u1 < v1 ∧ EdgeD n T u1 v1
  | (u1, none), (v1, some v2) => u1 = v2 ∧ SpokeD n T v1

/-- Arrows between tagged arcs of `T`: some lifts (relative shift `0` or `n`) satisfy a face rule. -/
def ArrD (T : Fin m → DArc) (x y : DArc) : Prop :=
  RuleD n T (lift n T x 0) (lift n T y 0) ∨ RuleD n T (lift n T x n) (lift n T y 0) ∨
    RuleD n T (lift n T x 0) (lift n T y n)

/-- **The signed adjacency matrix of a tagged triangulation** of the once-punctured `n`-gon. -/
noncomputable def polyD (T : Fin m → DArc) : Mat m :=
  fun i j => ind (ArrD n T (T i) (T j)) - ind (ArrD n T (T j) (T i))

theorem polyD_isSkew (T : Fin m → DArc) : IsSkew (polyD n T) := by
  intro i j; unfold polyD; ring

lemma polyD_self (T : Fin m → DArc) (i : Fin m) : polyD n T i i = 0 := by
  unfold polyD; ring

/-! ### Sanity checks of the face rules -/

variable {n}

/-- Spoke face `ab → r_a` (spoke form, spoke at `b`). -/
example {T : Fin m → DArc} {x y : DArc} (hx : ¬ IsRad n x) (hy : IsRad n y) (hF : ¬ IsFolded n T)
    (hxy : x.a = y.a) (hs : SpokeD n T x.b) : ArrD n T x y := by
  left
  simp only [lift, hx, false_and, if_false, hy, hF, not_false_eq_true, and_self, if_true,
    add_zero, RuleD]
  exact ⟨hxy, hs⟩

/-- Spoke face `r_a → r_b` for `a < b` with `ab` an edge (spoke form). -/
example {T : Fin m → DArc} {x y : DArc} (hx : IsRad n x) (hy : IsRad n y) (hF : ¬ IsFolded n T)
    (hab : x.a < y.a) (he : EdgeD n T x.a y.a) : ArrD n T x y := by
  left
  simp only [lift, hx, hy, hF, not_false_eq_true, and_self, if_true, add_zero, RuleD]
  exact ⟨hab, he⟩

end QuiverMutation.TLP.Punctured
