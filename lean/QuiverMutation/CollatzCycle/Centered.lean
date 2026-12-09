import QuiverMutation.CollatzCycle.ClockGraph

/-!
# Shorter relators by centering the affine graph

The new coordinates are `(m - 3, x - m, h - 1)`. The start is the origin and
we use the point `(3, 3, 0)` in the old goal component. We also choose the origin
of each edge's parameter lattice to keep its two offsets small.
-/

namespace CollatzCycle.Centered

open ClockGraph WordProblem WordProblem.AffineReach

private def shear : Vec 3 ≃+ Vec 3 where
  toFun v := cfg (v 0) (v 1 - v 0) (v 2)
  invFun v := cfg (v 0) (v 1 + v 0) (v 2)
  left_inv v := by ext i; fin_cases i <;> simp [cfg]
  right_inv v := by ext i; fin_cases i <;> simp [cfg]
  map_add' v w := by
    ext i
    fin_cases i
    · rfl
    · simp [cfg, Pi.add_apply]; ring
    · rfl

private def point (v : Vec 3) : Vec 3 := shear (v - ClockGraph.start)

private theorem point_injective : Function.Injective point := fun _ _ h =>
  sub_left_injective (shear.injective h)

private def shiftEmbedding {d : ℕ} (f : Embedding d 3) (param : Vec d) : Embedding d 3 where
  linear := shear.toAddMonoidHom.comp f.linear
  offset := point (f.point param)
  inj := shear.injective.comp f.inj

private theorem shiftEmbedding_point {d : ℕ} (f : Embedding d 3) (param v : Vec d) :
    (shiftEmbedding f param).point v = point (f.point (v + param)) := by
  simp only [shiftEmbedding, Embedding.point, point, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    map_add, map_sub]
  abel

private abbrev ParamRule := Σ r : Rule 3, Vec r.rank

private def shiftRule (s : ParamRule) : Rule 3 :=
  ⟨s.1.rank, shiftEmbedding s.1.src s.2, shiftEmbedding s.1.dst s.2⟩

private def parameters : List ParamRule :=
  [⟨ClockGraph.rules[0], ![0]⟩,
   ⟨ClockGraph.rules[1], ![0]⟩,
   ⟨ClockGraph.rules[2], ![3, 2, 1]⟩,
   ⟨ClockGraph.rules[3], ![3, 1, 1]⟩,
   ⟨ClockGraph.rules[4], ![3, 0]⟩,
   ⟨ClockGraph.rules[5], ![3]⟩]

/-- The six rules in the new coordinates. -/
def rules : List (Rule 3) := parameters.map shiftRule

private theorem parameters_original : parameters.map Sigma.fst = ClockGraph.rules := rfl

private theorem step_iff (v w : Vec 3) : Step ClockGraph.rules v w ↔ Step rules (point v) (point w) := by
  rw [← parameters_original]
  constructor
  · rintro ⟨_, hr, p, rfl, rfl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    refine ⟨shiftRule s, List.mem_map_of_mem hs, p - s.2, ?_, ?_⟩ <;>
      simp only [shiftRule, shiftEmbedding_point, sub_add_cancel]
  · rintro ⟨_, hr, p, hv, hw⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    change Vec s.1.rank at p
    refine ⟨s.1, List.mem_map_of_mem hs, p + s.2, point_injective ?_, point_injective ?_⟩
    · simpa only [shiftRule, shiftEmbedding_point] using hv
    · simpa only [shiftRule, shiftEmbedding_point] using hw

private theorem connected_iff {v w : Vec 3} :
    Connected ClockGraph.rules v w ↔ Connected rules (point v) (point w) := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ ((step_iff x y).mp h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · have pullback : ∀ {a b}, Connected rules a b →
        ∀ x y : Vec 3, point x = a → point y = b → Connected ClockGraph.rules x y := by
      intro a b h
      induction h with
      | rel a b h =>
        rintro x y rfl rfl
        exact Relation.EqvGen.rel _ _ ((step_iff x y).mpr h)
      | refl =>
        intro x y hx hy
        rw [point_injective (hx.trans hy.symm)]
        exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact fun x y hx hy => (ih y x hy hx).symm
      | trans a b c _ _ ih₁ ih₂ =>
        intro x z hx hz
        let y := shear.symm b + ClockGraph.start
        have hy : point y = b := by simp [point, y]
        exact Relation.EqvGen.trans _ _ _ (ih₁ x y hx hy) (ih₂ y z hy hz)
    exact fun h => pullback h v w rfl rfl

private theorem newGoal_iff :
    Connected ClockGraph.rules ClockGraph.start (cfg 3 3 0) ↔
      Connected ClockGraph.rules ClockGraph.start ClockGraph.goal := by
  have h := ClockGraph.reach_goal 3
  exact ⟨fun h' => Relation.EqvGen.trans _ _ _ h' h,
    fun h' => Relation.EqvGen.trans _ _ _ h' h.symm⟩

def goal : Vec 3 := cfg 0 0 (-1)

theorem connected_iff_cycle : Connected rules 0 goal ↔ ShortcutCycle := by
  have h := connected_iff (v := ClockGraph.start) (w := cfg 3 3 0)
  have hs : point ClockGraph.start = 0 := by ext i; fin_cases i <;> decide
  have hg : point (cfg 3 3 0) = goal := by ext i; fin_cases i <;> decide
  rw [hs, hg] at h
  exact h.symm.trans (newGoal_iff.trans ClockGraph.connected_iff_cycle)

/-- The same number of relators with smaller affine offsets. -/
def presentation : List (Word 11) := rels rules goal

/-- The commutator of the marking letter and the label at the origin. -/
def query : Word 11 := queryWord rules.length (0 : Vec 3)

theorem presentation_length : presentation.length = 27 := rfl

theorem query_length : query.length = 4 := rfl

theorem query_trivial_iff : IsTrivial presentation query ↔ NontrivialCollatzCycle :=
  (trivial_iff_connected rules goal 0).trans (connected_iff_cycle.trans shortcutCycle_iff)

end CollatzCycle.Centered
