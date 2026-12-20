import QuiverMutation.TLPSurf.PolyGeom

/-!
# Tagged triangulations of a once-punctured polygon in periodic coordinates (TLPSURF, M2 model)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees": the
boundary points of a punctured polygon are numbered periodically (`i` and `i + n` are the same
point); a peripheral arc `ab` cuts off the interval polygon on `a, a+1, …, b` with `2 ≤ b - a < n`, a
radius `r_a` joins `a` to the puncture and carries one of two tags. Coordinates: `ab = (a, b)`,
`r_a = (a, a + n)`, period `T(i, j) = (i + n, j + n)`; numbered representatives have `a < n`.

* `DArc` (`a b : ℕ`, tag `t : Bool`), `DValid n x`, `IsRad n x`.
* Compatibility of tagged arcs: `PCross` (peripheral arcs interleave cyclically), `Inside` (a vertex
  strictly inside the interval of a peripheral arc), `DIncomp` (incompatible pairs: crossing peripheral
  arcs, a radius ending strictly inside a peripheral interval, radii at different points with different
  tags).
* `IsDTri n T`: a labelled tagged triangulation (valid, injective, pairwise compatible, maximal).
* Radius structure: `exists_rad` (there is a radius), `rad_tag_eq` (radii at different points have equal
  tags), `rad_pair` (a radius at `a` comes with the other tag at `a` or a radius at another point): the two
  forms of [P10-PROOF] (at least two spokes with one tag, or a folded pair).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation.TLP.Polygon

/-- A tagged arc in periodic coordinates: `(a, b)` with tag `t` (`t` only matters for radii). -/
structure DArc where
  a : ℕ
  b : ℕ
  t : Bool
deriving DecidableEq

variable (n : ℕ)

/-- `x` is a radius `r_a = (a, a + n)`. -/
def IsRad (x : DArc) : Prop := x.b = x.a + n

instance (x : DArc) : Decidable (IsRad n x) := by unfold IsRad; infer_instance

/-- A numbered tagged arc: peripheral `(a, b)`, `2 ≤ b - a < n` (tag `false`), or a radius. -/
def DValid (x : DArc) : Prop :=
  x.a < n ∧ ((x.a + 2 ≤ x.b ∧ x.b < x.a + n ∧ x.t = false) ∨ x.b = x.a + n)

/-- Two peripheral arcs cross: their intervals interleave on the circle (some translates cross). -/
def PCross (x y : DArc) : Prop :=
  Cross (x.a, x.b) (y.a, y.b) ∨ Cross (x.a, x.b) (y.a + n, y.b + n) ∨
    Cross (x.a + n, x.b + n) (y.a, y.b)

/-- The point `v` (numbered, `v < n`) lies strictly inside the interval cut off by `y`. -/
def Inside (v : ℕ) (y : DArc) : Prop := (y.a < v ∧ v < y.b) ∨ (y.a < v + n ∧ v + n < y.b)

/-- Incompatible tagged arcs. -/
def DIncomp (x y : DArc) : Prop :=
  (IsRad n x ∧ IsRad n y ∧ x.a ≠ y.a ∧ x.t ≠ y.t) ∨
  (IsRad n x ∧ ¬ IsRad n y ∧ Inside n x.a y) ∨
  (¬ IsRad n x ∧ IsRad n y ∧ Inside n y.a x) ∨
  (¬ IsRad n x ∧ ¬ IsRad n y ∧ PCross n x y)

/-- **A labelled tagged triangulation of the once-punctured `n`-gon**: valid arcs, injective,
pairwise compatible, maximal. -/
structure IsDTri {m : ℕ} (T : Fin m → DArc) : Prop where
  valid : ∀ i, DValid n (T i)
  inj : Function.Injective T
  comp : ∀ i j, ¬ DIncomp n (T i) (T j)
  maximal : ∀ x, DValid n x → (∀ i, ¬ DIncomp n x (T i)) → ∃ i, T i = x

variable {n}

lemma pcross_symm {x y : DArc} (hx : x.a < x.b) (hy : y.a < y.b) :
    PCross n x y ↔ PCross n y x := by
  unfold PCross Cross; simp only; omega

lemma dIncomp_symm {x y : DArc} (hx : DValid n x) (hy : DValid n y) :
    DIncomp n x y ↔ DIncomp n y x := by
  have hx' : x.a < x.b := by unfold DValid at hx; omega
  have hy' : y.a < y.b := by unfold DValid at hy; omega
  unfold DIncomp
  rw [pcross_symm hx' hy']
  constructor <;> rintro (h | h | h | h)
  · exact Or.inl ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))
  · exact Or.inl ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))

variable {m : ℕ} {T : Fin m → DArc}

/-- Radii at different points carry the same tag. -/
lemma rad_tag_eq (hT : IsDTri n T) {i j : Fin m} (hi : IsRad n (T i)) (hj : IsRad n (T j))
    (hne : (T i).a ≠ (T j).a) : (T i).t = (T j).t := by
  by_contra h
  exact hT.comp i j (Or.inl ⟨hi, hj, hne, h⟩)

/-- **There is a radius**: an endpoint of a longest peripheral arc lies inside no peripheral
interval, so the radius there (with the tag of the existing radii) is compatible with everything. -/
theorem exists_rad (hT : IsDTri n T) (hn : 0 < n) : ∃ i, IsRad n (T i) := by
  classical
  by_contra hno
  push Not at hno
  -- every label is peripheral
  have hper : ∀ i, (T i).a + 2 ≤ (T i).b ∧ (T i).b < (T i).a + n ∧ (T i).a < n := by
    intro i
    have := hT.valid i
    have := hno i
    unfold DValid at *; unfold IsRad at *; omega
  -- choose a point inside no peripheral interval
  obtain ⟨v, hv, hvin⟩ : ∃ v, v < n ∧ ∀ i, ¬ Inside n v (T i) := by
    by_cases hm : Nonempty (Fin m)
    · obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => (T i).b - (T i).a)
        ⟨Classical.choice hm, Finset.mem_univ _⟩
      refine ⟨(T i0).a, (hper i0).2.2, fun j hj => ?_⟩
      have h0 := hper i0; have h1 := hper j
      have hmx := hmax j (Finset.mem_univ _)
      have hc := hT.comp i0 j
      unfold DIncomp at hc
      have r0 := hno i0; have r1 := hno j
      unfold IsRad at r0 r1
      have : ¬ PCross n (T i0) (T j) := fun h => hc (Or.inr (Or.inr (Or.inr ⟨r0, r1, h⟩)))
      unfold PCross Cross Inside at *
      simp only at *
      omega
    · exact ⟨0, hn, fun i => absurd ⟨i⟩ hm⟩
  obtain ⟨i, hi⟩ := hT.maximal ⟨v, v + n, false⟩ ⟨hv, Or.inr rfl⟩ (fun i hd => by
    have := hno i
    unfold DIncomp at hd
    rcases hd with ⟨-, hk, -⟩ | ⟨-, -, hin⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact this hk
    · exact hvin i hin
    · exact h rfl
    · exact h rfl)
  exact hno i (by rw [hi]; rfl)

/-- **The two forms**: next to a radius at `a` there is the other tag at `a` or a radius at another
point. -/
theorem rad_pair (hT : IsDTri n T) {i : Fin m} (hi : IsRad n (T i)) :
    (∃ j, T j = ⟨(T i).a, (T i).b, !(T i).t⟩) ∨ (∃ j, IsRad n (T j) ∧ (T j).a ≠ (T i).a) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hv := hT.valid i
  obtain ⟨j, hj⟩ := hT.maximal ⟨(T i).a, (T i).b, !(T i).t⟩
    ⟨hv.1, Or.inr (by unfold IsRad at hi; exact hi)⟩ (fun k hd => by
      have hc := hT.comp i k
      unfold DIncomp at hd
      rcases hd with ⟨-, hk, hne, -⟩ | ⟨-, hk, hin⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hne (h2 k hk).symm
      · exact hc (Or.inr (Or.inl ⟨hi, hk, hin⟩))
      · exact h hi
      · exact h hi)
  exact h1 j hj

end QuiverMutation.TLP.Punctured
