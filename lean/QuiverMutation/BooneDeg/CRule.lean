import QuiverMutation.WordProblem.AffineReach

/-!
# Coordinate embeddings and coordinate rules

`docs/formalization-survey/boonedeg/BLUEPRINT.md`, §2. A *coordinate embedding* `ℤʳ → ℤᵈ` sends target
coordinate `j` to `scale j * v (sel j) + off j` (or to `off j` if `sel j = none`); a pivot coordinate
`piv i` with `sel (piv i) = some i` and nonzero scale reads parameter `i`. These are the affine embeddings
of `WordProblem.AffineReach` whose images are decidable coordinate-wise: `pre` inverts `point` on its image
(`pre_point`, `mem_range_iff`), `preL` inverts the linear part (`preL_lin`, `mem_lin_range_iff`).
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

/-- A coordinate embedding `ℤʳ → ℤᵈ`. -/
structure CEmb (r d : ℕ) where
  sel : Fin d → Option (Fin r)
  scale : Fin d → ℤ
  off : Vec d
  piv : Fin r → Fin d
  piv_sel : ∀ i, sel (piv i) = some i
  piv_scale : ∀ i, scale (piv i) ≠ 0

namespace CEmb

variable {r d : ℕ} (f : CEmb r d)

/-- The linear part. -/
def lin (v : Vec r) : Vec d := fun j =>
  match f.sel j with
  | some i => f.scale j * v i
  | none => 0

theorem lin_apply_some {v : Vec r} {j : Fin d} {i : Fin r} (h : f.sel j = some i) :
    f.lin v j = f.scale j * v i := by
  simp [lin, h]

theorem lin_apply_none {v : Vec r} {j : Fin d} (h : f.sel j = none) : f.lin v j = 0 := by
  simp [lin, h]

theorem lin_piv (v : Vec r) (i : Fin r) : f.lin v (f.piv i) = f.scale (f.piv i) * v i :=
  f.lin_apply_some (f.piv_sel i)

theorem lin_add (v w : Vec r) : f.lin (v + w) = f.lin v + f.lin w := by
  funext j
  simp only [lin, Pi.add_apply]
  cases f.sel j <;> simp [mul_add]

theorem lin_zero : f.lin 0 = 0 := by
  funext j
  simp only [lin, Pi.zero_apply]
  cases f.sel j <;> simp

theorem lin_inj : Function.Injective f.lin := by
  intro v w h
  funext i
  have := congrFun h (f.piv i)
  rw [f.lin_piv, f.lin_piv] at this
  exact mul_left_cancel₀ (f.piv_scale i) this

/-- The linear part as an additive hom. -/
def linHom : Vec r →+ Vec d where
  toFun := f.lin
  map_zero' := f.lin_zero
  map_add' := f.lin_add

/-- The `AffineReach` embedding. -/
def toEmb : Embedding r d := ⟨f.linHom, f.off, f.lin_inj⟩

theorem point_eq (v : Vec r) : f.toEmb.point v = f.lin v + f.off := rfl

theorem linear_eq (v : Vec r) : f.toEmb.linear v = f.lin v := rfl

/-- Inverse of `point` on its image (read the pivots). -/
def pre (x : Vec d) : Vec r := fun i => (x (f.piv i) - f.off (f.piv i)) / f.scale (f.piv i)

/-- Inverse of the linear part on its image. -/
def preL (x : Vec d) : Vec r := fun i => x (f.piv i) / f.scale (f.piv i)

theorem pre_point (v : Vec r) : f.pre (f.toEmb.point v) = v := by
  funext i
  simp only [pre, point_eq, Pi.add_apply, add_sub_cancel_right, f.lin_piv]
  exact Int.mul_ediv_cancel_left _ (f.piv_scale i)

theorem preL_lin (v : Vec r) : f.preL (f.lin v) = v := by
  funext i
  simp only [preL, f.lin_piv]
  exact Int.mul_ediv_cancel_left _ (f.piv_scale i)

theorem mem_range_iff (x : Vec d) : x ∈ Set.range f.toEmb.point ↔ f.toEmb.point (f.pre x) = x := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [pre_point]
  · intro h
    exact ⟨_, h⟩

theorem mem_lin_range_iff (x : Vec d) : x ∈ Set.range f.lin ↔ f.lin (f.preL x) = x := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [preL_lin]
  · intro h
    exact ⟨_, h⟩

end CEmb

/-- A coordinate rule: two coordinate embeddings of the same rank. -/
structure CRule (d : ℕ) where
  rank : ℕ
  src : CEmb rank d
  dst : CEmb rank d

/-- The `AffineReach` rule. -/
def CRule.toRule {d : ℕ} (c : CRule d) : Rule d := ⟨c.rank, c.src.toEmb, c.dst.toEmb⟩

end BooneDeg
