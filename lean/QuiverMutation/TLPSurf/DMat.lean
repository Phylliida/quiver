import QuiverMutation.TLPSurf.DModel
import QuiverMutation.TLPSurf.PolyMat

/-!
# The signed adjacency matrix of a tagged triangulation (TLPSURF, M2 model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees".

**The periodic picture with vertex set `ℕ ∪ {∞}`** (`∞` the puncture, `none` below). A lifted chord
(`LChord`) is `(u, some v)` (finite, `u < v`) or `(u, none)` (a spoke from `u` to the puncture). A label
`x` sits on its lifts `lift T x s` (`s ∈ {0, n, …, 4n}`): a peripheral arc on `(a + s, b + s)`, a radius in
the spoke form on the spoke `(a + s, ∞)`, a radius in the folded form on the base chord
`(a + s, a + n + s)` (both tags of the folded pair sit on the same chord, the self-folded convention).
Edges (`EdgeL`) are the boundary sides `(u, u + 1)` and the chords carrying a label.

A face (`IsFace`) is a triple `u < v < w` (`w = ∞` allowed) whose three sides are edges; it carries the
arrows `uv → uw → vw → uv` (the type A convention, `ab → ac → bc → ab`) between labels sitting on these
sides. Faces are counted once per translation class (`faceSet`: lowest vertex `< n`), and
**`polyD n T = Σ_F B^F`** is the sum of the face contributions (the signed adjacency matrix of
[Fomin–Shapiro–Thurston], `B = Σ_Δ B^Δ`). This gives the spoke faces `ab → r_a → r_b → ab`, the
cancellation of the two opposite spoke arrows when there are exactly two spokes, and the folded faces
`ab → r_a^± → b(a+n) → ab` once per tag.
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

/-- A lifted chord: finite `(u, some v)` or a spoke `(u, none)` (second end at the puncture). -/
abbrev LChord := ℕ × Option ℕ

/-- The lift of an arc by `s`: a spoke for a radius in the spoke form, else the chord `(a+s, b+s)`. -/
noncomputable def lift (T : Fin m → DArc) (x : DArc) (s : ℕ) : LChord :=
  if IsRad n x ∧ ¬ IsFolded n T then (x.a + s, none) else (x.a + s, some (x.b + s))

/-- The admissible translations `0, n, 2n, 3n, 4n` (the window `[0, 5n)`). -/
def Sh (s : ℕ) : Prop := s = 0 ∨ s = n ∨ s = 2 * n ∨ s = 3 * n ∨ s = 4 * n

/-- The label `i` sits on the lifted chord `c` (a lift by `0, n, …, 4n`). -/
def Sits (T : Fin m → DArc) (i : Fin m) (c : LChord) : Prop :=
  ∃ s, Sh n s ∧ lift n T (T i) s = c

/-- Edges: boundary sides `(u, u+1)` and chords carrying a label. -/
def EdgeL (T : Fin m → DArc) (c : LChord) : Prop :=
  c.2 = some (c.1 + 1) ∨ ∃ i, Sits n T i c

/-- A face `u < v < w` (`w = none` is the puncture): its three sides are edges. -/
def IsFace (T : Fin m → DArc) (F : ℕ × ℕ × Option ℕ) : Prop :=
  F.1 < F.2.1 ∧ (∀ w, F.2.2 = some w → F.2.1 < w) ∧
    EdgeL n T (F.1, some F.2.1) ∧ EdgeL n T (F.1, F.2.2) ∧ EdgeL n T (F.2.1, F.2.2)

/-- The arrows of the face `F = (u, v, w)` from `i` to `j`: `uv → uw → vw → uv`. -/
noncomputable def fw (T : Fin m → DArc) (F : ℕ × ℕ × Option ℕ) (i j : Fin m) : ℤ :=
  ind (Sits n T i (F.1, some F.2.1) ∧ Sits n T j (F.1, F.2.2)) +
  ind (Sits n T i (F.1, F.2.2) ∧ Sits n T j (F.2.1, F.2.2)) +
  ind (Sits n T i (F.2.1, F.2.2) ∧ Sits n T j (F.1, some F.2.1))

/-- The candidate faces with lowest vertex `< n` (one per translation class). -/
def faceBox : Finset (ℕ × ℕ × Option ℕ) :=
  (Finset.range n) ×ˢ ((Finset.range (2 * n)) ×ˢ (Finset.range (2 * n)).insertNone)

/-- The faces of `T`, one per translation class. -/
noncomputable def faceSet (T : Fin m → DArc) : Finset (ℕ × ℕ × Option ℕ) :=
  (faceBox n).filter (IsFace n T)

/-- **The signed adjacency matrix of a tagged triangulation** of the once-punctured `n`-gon: the sum
of the face contributions. -/
noncomputable def polyD (T : Fin m → DArc) : Mat m :=
  fun i j => ∑ F ∈ faceSet n T, (fw n T F i j - fw n T F j i)

theorem polyD_isSkew (T : Fin m → DArc) : IsSkew (polyD n T) := by
  intro i j
  unfold polyD
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun F _ => ?_)
  ring

lemma polyD_self (T : Fin m → DArc) (i : Fin m) : polyD n T i i = 0 := by
  unfold polyD
  simp

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

/-! ### Sanity checks of the face rules -/

variable {n}

/-- Spoke face `(a, b, ∞)` (spoke form): it carries `r_a → r_b`. -/
example {T : Fin m → DArc} {i j : Fin m} (hi : IsRad n (T i)) (hj : IsRad n (T j))
    (hF : ¬ IsFolded n T) {b : ℕ} (hb : (T j).a = b) :
    0 < fw n T ((T i).a, b, none) i j := by
  have h : Sits n T i ((T i).a, none) ∧ Sits n T j (b, none) := by
    refine ⟨⟨0, Or.inl rfl, ?_⟩, ⟨0, Or.inl rfl, ?_⟩⟩
    · simp [lift, hi, hF]
    · simp [lift, hj, hF, hb]
  unfold fw
  simp only
  rw [ind_pos h]
  have := ind_nonneg (Sits n T i ((T i).a, some b) ∧ Sits n T j ((T i).a, none))
  have := ind_nonneg (Sits n T i (b, none) ∧ Sits n T j ((T i).a, some b))
  linarith

end QuiverMutation.TLP.Punctured
